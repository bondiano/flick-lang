//! Ownership projection of a specialized function. Wasm keeps its concrete data
//! layout and instruction selection; the VM's Perceus pass decides which local
//! reads transfer their token and which reconstructed records can reuse a cell.

mod flow;
mod records;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::{mem, ptr};

use flick_backend_support::perceus::{CandidateShape, insert_fbip_with_hints};
use flick_backend_support::specialize::{SpecExpr, SpecStmt};
use flick_ir::memory::{Block, Exit, Function, Instruction, Local, Operation};

use super::{CodegenError, Result};

type Site = *const SpecExpr;
type Env = BTreeMap<String, Binding>;

#[derive(Clone, Copy)]
struct Binding {
    local: Local,
    movable: bool,
}

#[derive(Default)]
pub(super) struct OwnershipPlan {
    moves: BTreeSet<Site>,
    delayed_record_reads: BTreeSet<Site>,
    reuse: BTreeSet<Site>,
    constructors: BTreeMap<Site, (Site, String)>,
    matched: BTreeMap<Site, u32>,
    unused_params: BTreeSet<String>,
    unused_bindings: BTreeMap<*const SpecStmt, BTreeSet<String>>,
    edge_drops: BTreeMap<Site, Vec<String>>,
    read_loan_params: BTreeSet<String>,
}

impl OwnershipPlan {
    /// Scope the plan to this borrowed expression tree. Distinct occurrences with
    /// the same span and name can have different ownership. Synthesized/cloned
    /// expressions do not match entries in the plan.
    pub fn for_body<'a>(expr: &SpecExpr, names: impl IntoIterator<Item = &'a str>) -> Result<Self> {
        let mut graph = Graph::default();
        let mut env = Env::new();
        for name in names {
            let local = graph.fresh()?;
            graph.parameters.insert(local, name.into());
            env.insert(
                name.into(),
                Binding {
                    local,
                    movable: true,
                },
            );
        }
        let value = graph.expr(expr, &env)?;
        graph.current().result = Some(value);
        graph.plan()
    }

    pub fn enter_match(&mut self, value: &SpecExpr, base: u32) {
        self.matched.insert(ptr::from_ref(value), base);
    }

    pub fn leave_match(&mut self, value: &SpecExpr) {
        self.matched.remove(&ptr::from_ref(value));
    }

    pub fn constructor_source(&self, result: &SpecExpr) -> Option<(u32, &str)> {
        let (source, variant) = self.constructors.get(&ptr::from_ref(result))?;
        Some((*self.matched.get(source)?, variant.as_str()))
    }

    /// Initial owned parameters dropped at entry by the shared pass.
    pub fn unused_param(&self, name: &str) -> bool {
        self.unused_params.contains(name)
    }

    /// The new binding is released immediately after its initializer.
    pub fn unused_binding(&self, statement: &SpecStmt, name: &str) -> bool {
        self.unused_bindings
            .get(&ptr::from_ref(statement))
            .is_some_and(|group| group.contains(name))
    }

    /// These owned locals stop being live on this particular branch edge.
    pub fn drops_on_entry(&self, expr: &SpecExpr) -> &[String] {
        self.edge_drops
            .get(&ptr::from_ref(expr))
            .map_or(&[], Vec::as_slice)
    }

    pub fn read_after_fields(&self, source: &SpecExpr) -> bool {
        self.delayed_record_reads.contains(&ptr::from_ref(source))
    }

    /// The emitter may take and clear an owned local slot at this read.
    pub fn takes(&self, read: &SpecExpr) -> bool {
        self.moves.contains(&ptr::from_ref(read))
    }

    /// Attaches validated cross-module [`flick_ir::OwnershipSummary`] facts
    /// preserved across specialization (`#1678`).
    pub fn apply_summary(
        &mut self,
        param_names: &[Option<&str>],
        summary: Option<&flick_ir::OwnershipSummary>,
    ) {
        let Some(summary) = summary else {
            return;
        };
        for (name, param) in param_names.iter().zip(&summary.params) {
            let Some(name) = name else {
                continue;
            };
            if param.retention == flick_ir::ParamRetention::ReadLoanOnly {
                self.read_loan_params.insert((*name).to_owned());
            }
        }
    }

    /// True when `name` is a checked read-only loan parameter (`#1678`).
    pub fn is_read_loan_param(&self, name: &str) -> bool {
        self.read_loan_params.contains(name)
    }

    /// Perceus selected this input for the rebuilt record. The emitted code
    /// must separately check heap uniqueness, layout and storage provenance.
    pub fn can_reuse(&self, lhs: &SpecExpr) -> bool {
        self.reuse.contains(&ptr::from_ref(lhs))
    }
}

#[derive(Default)]
struct Segment {
    ops: Vec<Instruction>,
    successors: Vec<usize>,
    // Entering reconstruction transfers the original record even when all its fields are replaced.
    inputs: BTreeSet<Local>,
    entry: Option<(Site, BTreeMap<Local, String>)>,
    result: Option<Local>,
}

struct Graph {
    blocks: Vec<Segment>,
    active: usize,
    next_local: Local,
    parameters: BTreeMap<Local, String>,
    bindings: BTreeMap<Local, (*const SpecStmt, String)>,
    // At a named read the source slot transfers a token to the result register.
    reads: BTreeMap<Local, (Local, Site)>,
    // A concrete rebuild can physically reuse its designated left-hand input.
    rebuilds: BTreeMap<Local, (Local, Site)>,
    delayed_record_reads: BTreeSet<Site>,
    tagged: BTreeMap<Local, (Local, Site, Site, String)>,
    hints: BTreeMap<Local, CandidateShape>,
}

impl Default for Graph {
    fn default() -> Self {
        Self {
            blocks: vec![Segment::default()],
            active: 0,
            next_local: 0,
            parameters: BTreeMap::new(),
            bindings: BTreeMap::new(),
            reads: BTreeMap::new(),
            rebuilds: BTreeMap::new(),
            delayed_record_reads: BTreeSet::new(),
            tagged: BTreeMap::new(),
            hints: BTreeMap::new(),
        }
    }
}

impl Graph {
    fn current(&mut self) -> &mut Segment {
        &mut self.blocks[self.active]
    }

    fn fresh(&mut self) -> Result<Local> {
        let local = self.next_local;
        self.next_local = local
            .checked_add(1)
            .ok_or_else(|| CodegenError::program("too many Wasm ownership locals"))?;
        Ok(local)
    }

    fn emit(&mut self, value: Operation) -> Result<Local> {
        let binding = self.fresh()?;
        self.current().ops.push(Instruction::Let { binding, value });
        Ok(binding)
    }

    /// Opaque target operations consume the given owned inputs and return one
    /// token. This is the memory-IR convention of a direct helper call; the
    /// physical instruction sequence remains in the typed Wasm emitter.
    fn consume(&mut self, args: Vec<Local>) -> Result<Local> {
        self.emit(Operation::Call { code: 0, args })
    }

    fn new_block(&mut self) -> usize {
        let next = self.blocks.len();
        self.blocks.push(Segment::default());
        next
    }

    fn connect(&mut self, to: usize) {
        self.current().successors.push(to);
    }

    fn continue_at(&mut self, to: usize) {
        self.connect(to);
        self.active = to;
    }

    fn mark_entry(&mut self, expr: &SpecExpr, env: &Env) {
        let visible = env
            .iter()
            .filter(|(_, slot)| slot.movable)
            .map(|(name, slot)| (slot.local, name.clone()))
            .collect();
        self.current().entry = Some((ptr::from_ref(expr), visible));
    }

    fn plan(mut self) -> Result<OwnershipPlan> {
        let entries = live_entries(&self.blocks);
        let incoming = self.incoming(&entries);
        let mut plan = OwnershipPlan {
            delayed_record_reads: mem::take(&mut self.delayed_record_reads),
            ..OwnershipPlan::default()
        };
        // A join and a loop header are calls to a continuation whose owned
        // parameters are the live-out values. There is only one copy of each
        // block, even with many diamonds or backedges.
        let continuation = self.fresh()?;
        for (index, mut block) in self.blocks.into_iter().enumerate() {
            let returned = if let Some(result) = block.result {
                result
            } else {
                let live_out: BTreeSet<Local> = block
                    .successors
                    .iter()
                    .flat_map(|&successor| &entries[successor])
                    .copied()
                    .collect();
                block.ops.push(Instruction::Let {
                    binding: continuation,
                    value: Operation::Call {
                        code: 0,
                        args: live_out.into_iter().collect(),
                    },
                });
                continuation
            };
            let params: Vec<_> = entries[index].union(&incoming[index]).copied().collect();
            let hints = params
                .iter()
                .filter_map(|p| self.hints.get(p).map(|s| (*p, s.clone())))
                .collect();
            let function = Function {
                params,
                body: Block {
                    instructions: block.ops,
                    exit: Exit::Return(returned),
                },
            };
            let annotated = insert_fbip_with_hints(&function, &hints)
                .map_err(|e| CodegenError::program(format!("Wasm Perceus ownership: {e}")))?;
            // The one selected edge receives the same tokens as its sibling;
            // Perceus immediately drops the ones this successor cannot use.
            for local in annotated.body.instructions.iter().map_while(released) {
                if index == 0
                    && let Some(name) = self.parameters.get(&local)
                {
                    plan.unused_params.insert(name.clone());
                }
                if let Some((site, visible)) = &block.entry
                    && let Some(name) = visible.get(&local)
                {
                    plan.edge_drops.entry(*site).or_default().push(name.clone());
                }
            }
            let mut reuse_sources = BTreeMap::new();
            for (i, instruction) in annotated.body.instructions.iter().enumerate() {
                let Instruction::Let { binding, value } = instruction else {
                    continue;
                };
                if annotated.body.instructions.get(i + 1).and_then(released) == Some(*binding)
                    && let Some((stmt, name)) = self.bindings.get(binding)
                {
                    plan.unused_bindings
                        .entry(*stmt)
                        .or_default()
                        .insert(name.clone());
                }
                if let Some(&(source, site)) = self.reads.get(binding) {
                    // A read transfers exactly one token. Perceus emits its
                    // dup immediately before this instruction if the slot
                    // also needs a token after the read.
                    if i == 0 || annotated.body.instructions[i - 1] != Instruction::Dup(source) {
                        plan.moves.insert(site);
                    }
                }
                match value {
                    Operation::DropReuse(source) => {
                        reuse_sources.insert(*binding, *source);
                    }
                    Operation::Reuse { object, .. } => {
                        if let Some((source, site, matched, variant)) = self.tagged.get(binding)
                            && reuse_sources.get(object) == Some(source)
                        {
                            plan.constructors.insert(*site, (*matched, variant.clone()));
                        }
                    }
                    Operation::ReuseRecord { object, .. } => {
                        if let Some(&(source, site)) = self.rebuilds.get(binding)
                            && reuse_sources.get(object) == Some(&source)
                        {
                            plan.reuse.insert(site);
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(plan)
    }
}

fn released(op: &Instruction) -> Option<Local> {
    match op {
        Instruction::Drop(local)
        | Instruction::Let {
            value: Operation::DropReuse(local),
            ..
        } => Some(*local),
        _ => None,
    }
}

impl Graph {
    fn incoming(&self, entries: &[BTreeSet<Local>]) -> Vec<BTreeSet<Local>> {
        let mut incoming = vec![BTreeSet::new(); self.blocks.len()];
        incoming[0].extend(self.parameters.keys());
        for block in &self.blocks {
            for &to in &block.successors {
                if let Some((_, visible)) = &self.blocks[to].entry {
                    for &other in &block.successors {
                        if other != to {
                            incoming[to].extend(
                                entries[other]
                                    .difference(&entries[to])
                                    .filter(|l| visible.contains_key(l)),
                            );
                        }
                    }
                }
            }
        }
        incoming
    }
}

/// Solve the live parameters of cyclic continuations. Only names used before
/// their local definition propagate to predecessor segments.
fn live_entries(blocks: &[Segment]) -> Vec<BTreeSet<Local>> {
    let mut predecessors = vec![vec![]; blocks.len()];
    let mut entries = vec![BTreeSet::new(); blocks.len()];
    let mut defs = vec![BTreeSet::new(); blocks.len()];
    for (i, block) in blocks.iter().enumerate() {
        entries[i].extend(&block.inputs);
        for &s in &block.successors {
            predecessors[s].push(i);
        }
        for op in &block.ops {
            let Instruction::Let { binding, value } = op else {
                unreachable!("unannotated graph")
            };
            entries[i].extend(
                value
                    .consumed()
                    .into_iter()
                    .chain(value.borrowed())
                    .filter(|l| !defs[i].contains(l)),
            );
            defs[i].insert(*binding);
        }
        if let Some(result) = block.result
            && !defs[i].contains(&result)
        {
            entries[i].insert(result);
        }
    }
    let mut queue: VecDeque<_> = (0..blocks.len()).rev().collect();
    let mut queued = vec![true; blocks.len()];
    while let Some(i) = queue.pop_front() {
        queued[i] = false;
        for &p in &predecessors[i] {
            let len = entries[p].len();
            let inherited: Vec<_> = entries[i].difference(&defs[p]).copied().collect();
            entries[p].extend(inherited);
            if entries[p].len() != len && !queued[p] {
                queue.push_back(p);
                queued[p] = true;
            }
        }
    }
    entries
}
