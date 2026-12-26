//! Pre-order site indexing, backward liveness, perform-wrapper detection,
//! closure provenance, and structural fingerprinting for suspension analysis.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::memory::{Block, CodeId, Exit, Function, Instruction, Local, Operation, Program};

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
}

/// A unary wrapper closure (`[self, arg]` -> `Perform { effect, op, dicts: [], args: [arg] }`)
/// emitted by Perceus lowering for saturated unary effect operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PerformWrapper {
    pub effect: String,
    pub op: String,
}

pub(crate) fn collect_known_closures(block: &Block) -> BTreeMap<Local, (CodeId, Vec<Local>)> {
    let mut out = BTreeMap::new();
    collect_known_closures_rec(block, &mut out);
    out
}

fn collect_known_closures_rec(block: &Block, out: &mut BTreeMap<Local, (CodeId, Vec<Local>)>) {
    for instr in &block.instructions {
        if let Instruction::Let {
            binding,
            value: Operation::Closure { code, captures },
        } = instr
        {
            out.insert(*binding, (*code, captures.clone()));
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_known_closures_rec(then_, out);
        collect_known_closures_rec(else_, out);
    }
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
    collect_preorder_rec(block, &mut idx, &mut unwind, false, &mut out);
    out
}

fn collect_preorder_rec<'a>(
    block: &'a Block,
    idx: &mut usize,
    unwind: &mut Vec<usize>,
    mut inside_cleanup: bool,
    out: &mut Vec<PreorderSite<'a>>,
) {
    let saved_unwind = unwind.len();
    for instr in &block.instructions {
        let cur = *idx;
        *idx += 1;
        if let Instruction::Let { value, .. } = instr {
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
        });
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_preorder_rec(then_, idx, unwind, inside_cleanup, out);
        collect_preorder_rec(else_, idx, unwind, inside_cleanup, out);
    }
    unwind.truncate(saved_unwind);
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
                out[site_idx] = live.iter().copied().collect();
                for used in value.consumed() {
                    live.insert(used);
                }
                if let Some(borrowed) = value.borrowed() {
                    live.insert(borrowed);
                }
            }
            Instruction::Dup(l) | Instruction::Drop(l) => {
                out[site_idx] = live.iter().copied().collect();
                live.insert(*l);
            }
        }
    }
    live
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
        let closures = collect_known_closures(&func.body);
        let mut set = BTreeSet::new();
        collect_callees_block(&func.body, &closures, &mut set);
        map.insert(code, set);
    }
    map
}

fn collect_callees_block(
    block: &Block,
    closures: &BTreeMap<Local, (CodeId, Vec<Local>)>,
    out: &mut BTreeSet<CodeId>,
) {
    for instr in &block.instructions {
        if let Instruction::Let { value, .. } = instr {
            match value {
                Operation::Call { code, .. }
                | Operation::Loop { code, .. }
                | Operation::Within { code, .. }
                | Operation::WithOwnerEvidence { code, .. }
                | Operation::FunctionBoundary { code, .. }
                | Operation::GenerateStrict { code, .. } => {
                    out.insert(*code);
                }
                Operation::Handle { body, effects, .. } => {
                    if let Some(&(c, _)) = closures.get(body) {
                        out.insert(c);
                    }
                    for eff in effects {
                        for op in &eff.operations {
                            if let Some(&(c, _)) = closures.get(&op.function) {
                                out.insert(c);
                            }
                        }
                    }
                }
                Operation::Apply { function, .. } => {
                    if let Some(&(c, _)) = closures.get(function) {
                        out.insert(c);
                    }
                }
                _ => {}
            }
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_callees_block(then_, closures, out);
        collect_callees_block(else_, closures, out);
    }
}

pub(crate) fn fingerprint_function(func: &Function) -> u64 {
    let encoded = serde_json::to_vec(func).unwrap_or_default();
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in encoded {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

pub(crate) fn collect_root_codes(
    program: &Program,
    closures_by_fn: &BTreeMap<CodeId, BTreeMap<Local, (CodeId, Vec<Local>)>>,
) -> BTreeSet<CodeId> {
    let mut handle_bodies = BTreeSet::new();
    for (&code, func) in &program.functions {
        collect_handle_bodies_block(&func.body, &closures_by_fn[&code], &mut handle_bodies);
    }
    let mut roots: BTreeSet<CodeId> = program.globals.iter().map(|g| g.initializer).collect();
    for &code in program.functions.keys() {
        if !handle_bodies.contains(&code)
            && !is_only_called_internally(code, program, closures_by_fn)
        {
            roots.insert(code);
        }
    }
    roots
}

fn collect_handle_bodies_block(
    block: &Block,
    closures: &BTreeMap<Local, (CodeId, Vec<Local>)>,
    out: &mut BTreeSet<CodeId>,
) {
    for instr in &block.instructions {
        if let Instruction::Let {
            value: Operation::Handle { body, .. },
            ..
        } = instr
            && let Some(&(body_code, _)) = closures.get(body)
        {
            out.insert(body_code);
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        collect_handle_bodies_block(then_, closures, out);
        collect_handle_bodies_block(else_, closures, out);
    }
}

fn is_only_called_internally(
    target: CodeId,
    program: &Program,
    closures_by_fn: &BTreeMap<CodeId, BTreeMap<Local, (CodeId, Vec<Local>)>>,
) -> bool {
    program.functions.iter().any(|(&code, func)| {
        code != target && block_references_code(&func.body, &closures_by_fn[&code], target)
    })
}

fn block_references_code(
    block: &Block,
    closures: &BTreeMap<Local, (CodeId, Vec<Local>)>,
    target: CodeId,
) -> bool {
    for instr in &block.instructions {
        let Instruction::Let { value, .. } = instr else {
            continue;
        };
        let hits = match value {
            Operation::Call { code, .. }
            | Operation::Loop { code, .. }
            | Operation::Within { code, .. }
            | Operation::WithOwnerEvidence { code, .. }
            | Operation::FunctionBoundary { code, .. }
            | Operation::GenerateStrict { code, .. } => *code == target,
            Operation::Apply { function, .. } => {
                closures.get(function).is_some_and(|&(c, _)| c == target)
            }
            _ => false,
        };
        if hits {
            return true;
        }
    }
    if let Exit::Branch { then_, else_, .. } = &block.exit {
        return block_references_code(then_, closures, target)
            || block_references_code(else_, closures, target);
    }
    false
}
