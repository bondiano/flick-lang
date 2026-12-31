//! Pre-order site indexing, backward liveness, perform-wrapper detection,
//! closure provenance, and structural fingerprinting for suspension analysis.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::iter;

use flick_ir::memory::{
    Block, CodeId, Exit, Function, Instruction, Intrinsic, Local, Operation, Program,
};

use crate::fast_hash::FastSet;

use super::arm::{count_block_instructions, is_cleanup_intrinsic};

/// One instruction entry indexed in pre-order matching `validate_typed_memory_program`.
#[derive(Debug, Clone)]
pub(crate) struct PreorderSite<'a> {
    pub index: usize,
    pub instr: &'a Instruction,
    /// Enclosing `Handle` / `Loop` / `Within` / `FunctionBoundary` sites in this function.
    pub unwind_targets: Vec<usize>,
    /// Whether this instruction sits inside a cleanup scope within this function.
    pub inside_cleanup: bool,
    /// The closures that this instruction runs, by the locals that hold them.
    closures: Vec<(Local, Known<'a>)>,
}

/// The code of a closure with the locals that it captures.
type Known<'a> = (CodeId, &'a [Local]);

impl<'a> PreorderSite<'a> {
    /// The closure that `local` holds here, when it is known.
    pub fn closure(&self, local: Local) -> Option<Known<'a>> {
        self.closures
            .iter()
            .find_map(|&(l, known)| (l == local).then_some(known))
    }

    /// The code that runs here, by its number or as a closure that is known.
    pub fn callees(&self) -> impl Iterator<Item = CodeId> + '_ {
        let direct = match self.instr {
            Instruction::Let {
                value:
                    Operation::Call { code, .. }
                    | Operation::Loop { code, .. }
                    | Operation::Within { code, .. }
                    | Operation::WithOwnerEvidence { code, .. }
                    | Operation::FunctionBoundary { code, .. }
                    | Operation::GenerateStrict { code, .. },
                ..
            } => Some(*code),
            _ => None,
        };
        direct
            .into_iter()
            .chain(self.closures.iter().map(|(_, (code, _))| *code))
    }

    /// The code that a handler here runs outside its own body.
    pub fn clauses(&self, body: Local) -> impl Iterator<Item = CodeId> + '_ {
        (self.closures.iter())
            .filter(move |&&(local, _)| local != body)
            .map(|(_, (code, _))| *code)
    }

    /// Whether every closure that runs here is known.
    pub fn knows(&self, op: &Operation) -> bool {
        run_by(op)
            .iter()
            .all(|&local| self.closure(local).is_some())
    }
}

/// The closures in scope. Two branches give the same number to locals of their
/// own, so a branch takes what it binds with it.
type Scope<'a> = BTreeMap<Local, Known<'a>>;

fn made(op: &Operation) -> Option<Known<'_>> {
    match op {
        Operation::Closure { code, captures } => Some((*code, captures)),
        _ => None,
    }
}

fn rebind<'a>(scope: &mut Scope<'a>, local: Local, known: Option<Known<'a>>) -> Option<Known<'a>> {
    match known {
        Some(known) => scope.insert(local, known),
        None => scope.remove(&local),
    }
}

/// The locals whose closures `op` runs.
fn run_by(op: &Operation) -> Vec<Local> {
    match op {
        Operation::Handle {
            body,
            effects,
            ret,
            errors,
        } => iter::once(*body)
            .chain(
                effects
                    .iter()
                    .flat_map(|e| e.operations.iter().map(|op| op.function)),
            )
            .chain(*ret)
            .chain(*errors)
            .collect(),
        Operation::Apply { function, .. } => vec![*function],
        _ => Vec::new(),
    }
}

/// A unary wrapper closure (`[self, arg]` -> `Perform { effect, op, dicts: [], args: [arg] }`)
/// emitted by Perceus lowering for saturated unary effect operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PerformWrapper {
    pub effect: String,
    pub op: String,
}

pub(crate) fn detect_perform_wrappers(program: &Program) -> BTreeMap<CodeId, PerformWrapper> {
    let mut wrappers = BTreeMap::new();
    for (&code, func) in &program.functions {
        if func.params.len() != 2 {
            continue;
        }
        let (self_p, arg_p) = (func.params[0], func.params[1]);
        let Exit::Return(ret) = func.body.exit else {
            continue;
        };
        let mut perf: Option<(Local, String, String)> = None;
        let mut ok = true;
        for instr in &func.body.instructions {
            match instr {
                Instruction::Drop(l) if *l == self_p => {}
                Instruction::Let {
                    binding,
                    value:
                        Operation::Perform {
                            effect,
                            op,
                            dicts,
                            args,
                        },
                } if dicts.is_empty() && args.as_slice() == [arg_p] && perf.is_none() => {
                    perf = Some((*binding, effect.clone(), op.clone()));
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok
            && let Some((binding, effect, op)) = perf
            && binding == ret
        {
            wrappers.insert(code, PerformWrapper { effect, op });
        }
    }
    wrappers
}

pub(crate) fn collect_preorder_sites(block: &Block) -> Vec<PreorderSite<'_>> {
    let mut out = Vec::new();
    let mut unwind = Vec::new();
    let mut idx = 0usize;
    collect_preorder_rec(
        block,
        &mut idx,
        &mut unwind,
        false,
        &mut Scope::new(),
        &mut out,
    );
    out
}

fn collect_preorder_rec<'a>(
    block: &'a Block,
    idx: &mut usize,
    unwind: &mut Vec<usize>,
    mut inside_cleanup: bool,
    scope: &mut Scope<'a>,
    out: &mut Vec<PreorderSite<'a>>,
) {
    let saved_unwind = unwind.len();
    let mut outer = Vec::new();
    for instr in &block.instructions {
        let cur = *idx;
        *idx += 1;
        let mut closures = Vec::new();
        if let Instruction::Let { binding, value } = instr {
            closures = (run_by(value).into_iter())
                .filter_map(|local| Some((local, *scope.get(&local)?)))
                .collect();
            outer.push((*binding, rebind(scope, *binding, made(value))));
            if matches!(value, Operation::Within { .. })
                || matches!(value, Operation::Intrinsic { kind, .. } if is_cleanup_intrinsic(*kind))
            {
                inside_cleanup = true;
            }
            if matches!(
                value,
                Operation::Handle { .. }
                    | Operation::Loop { .. }
                    | Operation::Within { .. }
                    | Operation::FunctionBoundary { .. }
            ) {
                unwind.push(cur);
            }
        }
        out.push(PreorderSite {
            index: cur,
            instr,
            unwind_targets: unwind.clone(),
            inside_cleanup,
            closures,
        });
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_preorder_rec(then_, idx, unwind, inside_cleanup, scope, out);
        collect_preorder_rec(else_, idx, unwind, inside_cleanup, scope, out);
    }
    unwind.truncate(saved_unwind);
    for (local, known) in outer.into_iter().rev() {
        rebind(scope, local, known);
    }
}

pub(crate) fn compute_preorder_liveness(func: &Function) -> Vec<Vec<Local>> {
    let total = count_block_instructions(&func.body);
    let mut result = vec![Vec::new(); total];
    let mut idx = 0usize;
    let _ = liveness_rec(&func.body, &mut idx, &mut result);
    result
}

fn liveness_rec(block: &Block, idx: &mut usize, out: &mut [Vec<Local>]) -> BTreeSet<Local> {
    let base_idx = *idx;
    *idx += block.instructions.len();
    let mut live: BTreeSet<Local> = match &block.exit {
        Exit::Return(local) => BTreeSet::from([*local]),
        Exit::Branch {
            condition,
            then_,
            else_,
        } => {
            let mut s = liveness_rec(then_, idx, out);
            s.extend(liveness_rec(else_, idx, out));
            s.insert(*condition);
            s
        }
    };
    for (offset, instr) in block.instructions.iter().enumerate().rev() {
        let site_idx = base_idx + offset;
        match instr {
            Instruction::Let { binding, value } => {
                live.remove(binding);
                if is_classified_op(value) {
                    out[site_idx] = live.iter().copied().collect();
                }
                for used in value.consumed() {
                    live.insert(used);
                }
                if let Some(borrowed) = value.borrowed() {
                    live.insert(borrowed);
                }
            }
            Instruction::Dup(l) | Instruction::Drop(l) => {
                live.insert(*l);
            }
        }
    }
    live
}

fn is_classified_op(op: &Operation) -> bool {
    matches!(
        op,
        Operation::Perform { .. }
            | Operation::Apply { .. }
            | Operation::Call { .. }
            | Operation::Loop { .. }
            | Operation::FunctionBoundary { .. }
            | Operation::Within { .. }
            | Operation::WithOwnerEvidence { .. }
            | Operation::GenerateStrict { .. }
            | Operation::Await(_)
            | Operation::Yield(_)
            | Operation::ForeignCall { .. }
            | Operation::Intrinsic {
                kind: Intrinsic::Async(_) | Intrinsic::Host(_) | Intrinsic::HostService(_),
                ..
            }
    )
}

pub(crate) fn function_has_cleanup(block: &Block) -> bool {
    for instr in &block.instructions {
        if let Instruction::Let { value, .. } = instr
            && (matches!(value, Operation::Within { .. })
                || matches!(value, Operation::Intrinsic { kind, .. } if is_cleanup_intrinsic(*kind)))
        {
            return true;
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        return function_has_cleanup(then_) || function_has_cleanup(else_);
    }
    false
}

pub(crate) fn collect_all_direct_callees(program: &Program) -> BTreeMap<CodeId, BTreeSet<CodeId>> {
    let mut map = BTreeMap::new();
    for (&code, func) in &program.functions {
        let mut set = BTreeSet::new();
        for site in collect_preorder_sites(&func.body) {
            set.extend(site.callees());
        }
        map.insert(code, set);
    }
    map
}

struct FnvWriter(u64);

impl Write for FnvWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        for &byte in buf {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(0x0100_0000_01b3);
        }
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub(crate) fn fingerprint_function(func: &Function) -> u64 {
    let mut hasher = FnvWriter(0xcbf2_9ce4_8422_2325);
    let _ = serde_json::to_writer(&mut hasher, func);
    hasher.0
}

/// Adds to `out` the closures in `scope` that leave `block` as a value. Whoever
/// gets one may run it under handlers of its own.
fn collect_passed_on<'a>(block: &'a Block, scope: &mut Scope<'a>, out: &mut BTreeSet<CodeId>) {
    let mut outer = Vec::new();
    for instr in &block.instructions {
        let Instruction::Let { binding, value } = instr else {
            continue;
        };
        let mut run = match value {
            Operation::Apply { function, .. } => Some(*function),
            Operation::Handle { body, .. } => Some(*body),
            // What a function reads of its own closure is a capture.
            Operation::Project { object, .. } => Some(*object),
            _ => None,
        };
        for local in value.consumed().into_iter().chain(value.borrowed()) {
            if run == Some(local) {
                run = None;
            } else if let Some((code, _)) = scope.get(&local) {
                out.insert(*code);
            }
        }
        outer.push((*binding, rebind(scope, *binding, made(value))));
    }
    match &block.exit {
        Exit::Return(local) => out.extend(scope.get(local).map(|(code, _)| *code)),
        Exit::Branch { then_, else_, .. } => {
            collect_passed_on(then_, scope, out);
            collect_passed_on(else_, scope, out);
        }
    }
    for (local, known) in outer.into_iter().rev() {
        rebind(scope, local, known);
    }
}

pub(crate) fn collect_root_codes(
    program: &Program,
    sites_by_fn: &BTreeMap<CodeId, Vec<PreorderSite<'_>>>,
) -> BTreeSet<CodeId> {
    let mut handle_bodies = FastSet::default();
    let mut called_by_other = FastSet::default();
    let mut closures = FastSet::default();
    for (&owner, sites) in sites_by_fn {
        for site in sites {
            if let Instruction::Let { value, .. } = site.instr {
                closures.extend(made(value).map(|(code, _)| code));
            }
            if let Instruction::Let {
                value: Operation::Handle { body, .. },
                ..
            } = site.instr
            {
                handle_bodies.extend(site.closure(*body).map(|(code, _)| code));
            } else {
                called_by_other.extend(site.callees().filter(|&code| code != owner));
            }
        }
    }
    let mut roots: BTreeSet<CodeId> = program.globals.iter().map(|g| g.initializer).collect();
    for (&code, func) in &program.functions {
        // The code of a closure gets that closure as its first parameter.
        let own = (func.params.first()).filter(|_| closures.contains(&code));
        let mut scope: Scope<'_> = own
            .map(|&local| (local, (code, &[][..])))
            .into_iter()
            .collect();
        collect_passed_on(&func.body, &mut scope, &mut roots);
        if !handle_bodies.contains(&code) && !called_by_other.contains(&code) {
            roots.insert(code);
        }
    }
    roots
}
