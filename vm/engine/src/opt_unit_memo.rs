//! Pure `Unit`-argument `OpClass::Tail` handler arm purity analysis,
//! `PerformUnitMemo` rewriting, and Commit 6 pass entry (`#981` Commit 6, Part B).
//!
//! Soundness is proved in Lean in `formal/Formal/Bytecode/Opt/TryUnitArm.lean`
//! (`Flick.Bytecode.tryUnitArm_sim`, `Flick.Bytecode.tryUnitArm_translate_correct`)
//! and composed in `formal/Formal/Bytecode/Opt/Pipeline.lean`
//! (`Flick.Bytecode.optimizeAll_sim`, `Flick.Bytecode.optimizeAll_translate_correct`).

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::{Intrinsic, MemorySpan};
use flick_core::types::OpClass;

use super::opcode::{CompiledFunction, Instr, PoolNodeKind, PoolVal, Prepared};
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_scalar_pass::match_static_global_closure;
use super::opt_try_fuse::fuse_try_calls;

pub(super) fn optimize_try_unit_arm(prepared: &mut Prepared, session_mode: bool) {
    fuse_try_calls(prepared, session_mode);
    optimize_pure_unit_arms(prepared, session_mode);
}

fn optimize_pure_unit_arms(prepared: &mut Prepared, session_mode: bool) {
    let mut pure_arms: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
    let mut candidate_ops: BTreeSet<usize> = BTreeSet::new();

    for func in &prepared.functions {
        let mut slot_codes: BTreeMap<usize, usize> = BTreeMap::new();
        for instr in &func.instructions {
            match instr {
                Instr::Closure { dst, code, .. } => {
                    slot_codes.insert(*dst, *code);
                }
                Instr::ClosureSpec(op) => {
                    slot_codes.insert(op.dst, op.spec_code);
                }
                Instr::LoadPool { dst, pool_id, .. } => {
                    if let Some(entry) = prepared.dict_pool.get(*pool_id)
                        && let PoolNodeKind::Closure { code, .. } = &entry.kind
                    {
                        slot_codes.insert(*dst, *code);
                    }
                }
                Instr::Handle { operations, .. } => {
                    for op in operations {
                        if op.class == OpClass::Tail
                            && op.dicts == 0
                            && op.arity == 1
                            && let Some(&arm_code) = slot_codes.get(&op.function)
                            && !prepared.scalar_arms.contains_key(&arm_code)
                            && let Some(guards) =
                                check_pure_unit_arm(prepared, arm_code, session_mode)
                        {
                            pure_arms.insert(arm_code, guards);
                            candidate_ops.insert(op.op_id);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    prepared.pure_unit_arms = pure_arms;
    if candidate_ops.is_empty() {
        return;
    }

    let mut unit_shims = BTreeMap::new();
    for (idx, func) in prepared.functions.iter().enumerate() {
        if let Some(op_id) = match_unit_perform_shim(func, &candidate_ops) {
            unit_shims.insert(idx, op_id);
        }
    }

    for func in &mut prepared.functions {
        let fallback_pcs = compute_fallback_pcs(&func.instructions);
        for (pc, instr) in func.instructions.iter_mut().enumerate() {
            if fallback_pcs[pc] {
                continue;
            }
            match instr {
                Instr::Perform {
                    dst,
                    op_id,
                    dicts,
                    args,
                } if dicts.is_empty() && args.len() == 1 && candidate_ops.contains(op_id) => {
                    *instr = Instr::PerformUnitMemo {
                        dst: *dst,
                        op_id: *op_id,
                        unit: args[0],
                    };
                }
                Instr::PerformScalar { dst, op_id, arg } if candidate_ops.contains(op_id) => {
                    *instr = Instr::PerformUnitMemo {
                        dst: *dst,
                        op_id: *op_id,
                        unit: *arg,
                    };
                }
                _ => {}
            }
        }
        if !unit_shims.is_empty() {
            fuse_unit_shim_applies(func, &unit_shims);
        }
    }
}

fn match_unit_perform_shim(
    func: &CompiledFunction,
    candidate_ops: &BTreeSet<usize>,
) -> Option<usize> {
    if func.params.len() != 2 || func.instructions.len() != 3 {
        return None;
    }
    let (self_slot, arg_slot) = (func.params[0], func.params[1]);
    let Instr::Drop { src } = &func.instructions[0] else {
        return None;
    };
    if *src != self_slot {
        return None;
    }
    let (dst, op_id) = match &func.instructions[1] {
        Instr::Perform {
            dst,
            op_id,
            dicts,
            args,
        } if dicts.is_empty() && args.as_slice() == [arg_slot] => (*dst, *op_id),
        Instr::PerformScalar { dst, op_id, arg } if *arg == arg_slot => (*dst, *op_id),
        Instr::PerformUnitMemo { dst, op_id, unit } if *unit == arg_slot => (*dst, *op_id),
        _ => return None,
    };
    if !candidate_ops.contains(&op_id) {
        return None;
    }
    match &func.instructions[2] {
        Instr::Return { value } if *value == dst => Some(op_id),
        _ => None,
    }
}

fn fuse_unit_shim_applies(func: &mut CompiledFunction, shims: &BTreeMap<usize, usize>) {
    let len = func.instructions.len();
    if len < 2 {
        return;
    }
    let jump_targets = collect_jump_targets(&func.instructions);
    let fallback_pcs = compute_fallback_pcs(&func.instructions);
    let mut replacements: Vec<Vec<(Instr, Option<MemorySpan>)>> = func
        .instructions
        .iter()
        .cloned()
        .zip(func.spans.iter().copied())
        .map(|x| vec![x])
        .collect();
    let mut changed = false;
    let mut pc = 0usize;
    while pc + 1 < len {
        if !fallback_pcs[pc]
            && !fallback_pcs[pc + 1]
            && !jump_targets.contains(&(pc + 1))
            && let Instr::Closure {
                dst: fn_slot,
                code,
                captures,
            } = &func.instructions[pc]
            && captures.is_empty()
            && let Some(&op_id) = shims.get(code)
            && let Instr::Apply {
                dst,
                function,
                argument,
            } = &func.instructions[pc + 1]
            && function == fn_slot
            && argument != fn_slot
        {
            replacements[pc].clear();
            replacements[pc + 1] = vec![(
                Instr::PerformUnitMemo {
                    dst: *dst,
                    op_id,
                    unit: *argument,
                },
                func.spans[pc + 1].or(func.spans[pc]),
            )];
            changed = true;
            pc += 2;
            continue;
        }
        pc += 1;
    }
    if changed {
        let (new_instrs, new_spans) = rewrite_with_pc_map(replacements, &[]);
        func.instructions = new_instrs;
        func.spans = new_spans;
    }
}

/// Verifies that `root_code` and every transitively reachable callee / closure
/// execute only deterministic pure instructions (no `Ref*`, `Lazy*`, `Arena*`,
/// `Scope*`, `Layer*`, `AsyncOp`, `Host*`, `Cli`, `NativeFfi`, `Plugin`,
/// `Perform*`, `Handle`, `Try*`, `Raise`, `Die`), collecting all `(global_id,
/// init_code)` guards required to keep global helpers invariant.
fn check_pure_unit_arm(
    prepared: &Prepared,
    root_code: usize,
    session_mode: bool,
) -> Option<Vec<(usize, usize)>> {
    let root_fn = prepared.functions.get(root_code)?;
    if root_fn.params.len() != 2 {
        return None;
    }
    let mut visited = BTreeSet::new();
    let mut worklist = vec![root_code];
    let mut guards = BTreeSet::new();

    while let Some(code) = worklist.pop() {
        if !visited.insert(code) {
            continue;
        }
        let func = prepared.functions.get(code)?;
        for instr in &func.instructions {
            if is_pure_local_instr(instr) {
                continue;
            }
            match instr {
                Instr::Primitive { kind, .. } => {
                    if !is_pure_intrinsic(*kind) {
                        return None;
                    }
                }
                Instr::Call { code: target, .. }
                | Instr::TailCall { code: target, .. }
                | Instr::Loop { code: target, .. }
                | Instr::Closure { code: target, .. } => {
                    worklist.push(*target);
                }
                Instr::CallDirect(op) | Instr::TailCallDirect(op) => {
                    if session_mode && !op.guard_globals.is_empty() {
                        return None;
                    }
                    guards.extend(op.guard_globals.iter().copied());
                    worklist.push(op.code);
                }
                Instr::ClosureSpec(op) => {
                    if !op.hoisted.is_empty() {
                        return None;
                    }
                    guards.extend(op.guard_globals.iter().copied());
                    worklist.push(op.base_code);
                    worklist.push(op.spec_code);
                }
                Instr::GuardInlined { callee, .. } => {
                    if let Some((_, expected_code)) = callee {
                        worklist.push(*expected_code);
                    }
                }
                Instr::Global { global, .. } => {
                    if session_mode {
                        return None;
                    }
                    let (init_code, fn_code) = match_static_global_closure(prepared, *global)?;
                    guards.insert((*global, init_code));
                    worklist.push(fn_code);
                }
                Instr::LoadPool { pool_id, .. } => {
                    collect_pool_pure_deps(prepared, *pool_id, &mut guards, &mut worklist)?;
                }
                _ => return None,
            }
        }
    }
    Some(guards.into_iter().collect())
}

const fn is_pure_local_instr(instr: &Instr) -> bool {
    matches!(
        instr,
        Instr::Literal { .. }
            | Instr::String { .. }
            | Instr::BigInt { .. }
            | Instr::Dup { .. }
            | Instr::Move { .. }
            | Instr::Drop { .. }
            | Instr::DropReuse { .. }
            | Instr::Binary { .. }
            | Instr::Compute { .. }
            | Instr::Not { .. }
            | Instr::Neg { .. }
            | Instr::IntBit { .. }
            | Instr::StringPredicate { .. }
            | Instr::Construct { .. }
            | Instr::Reuse { .. }
            | Instr::Project { .. }
            | Instr::ProjectOwned { .. }
            | Instr::UnpackOwned { .. }
            | Instr::Record { .. }
            | Instr::ReuseRecord { .. }
            | Instr::Field { .. }
            | Instr::FieldSlot { .. }
            | Instr::Update { .. }
            | Instr::BoxAggregate { .. }
            | Instr::UnboxBorrow { .. }
            | Instr::UnboxConsume { .. }
            | Instr::VarMake { .. }
            | Instr::VarGet { .. }
            | Instr::VarSet { .. }
            | Instr::ReadCell { .. }
            | Instr::WriteCell { .. }
            | Instr::UpdateCell { .. }
            | Instr::Match { .. }
            | Instr::MatchFlag { .. }
            | Instr::MatchBranch { .. }
            | Instr::MatchFail
            | Instr::Branch { .. }
            | Instr::CompareBranch { .. }
            | Instr::CompareOrdBranch { .. }
            | Instr::SwitchTag(_)
            | Instr::Jump { .. }
            | Instr::Return { .. }
            | Instr::ReturnUnit
            | Instr::ReturnMulti { .. }
            | Instr::LoopExit { .. }
            | Instr::Apply { .. }
            | Instr::TailApply { .. }
    )
}

fn collect_pool_pure_deps(
    prepared: &Prepared,
    root_id: usize,
    guards: &mut BTreeSet<(usize, usize)>,
    worklist: &mut Vec<usize>,
) -> Option<()> {
    let mut stack = vec![root_id];
    while let Some(id) = stack.pop() {
        let entry = prepared.dict_pool.get(id)?;
        guards.extend(entry.guard_globals.iter().copied());
        let push_val = |v: &PoolVal, wl: &mut Vec<usize>, st: &mut Vec<usize>| match v {
            PoolVal::StaticClosure(c) => wl.push(*c),
            PoolVal::Node(n) => st.push(*n),
            PoolVal::Immediate(_) | PoolVal::String(_) => {}
        };
        match &entry.kind {
            PoolNodeKind::Closure { code, captures } => {
                worklist.push(*code);
                for c in captures {
                    push_val(c, worklist, &mut stack);
                }
            }
            PoolNodeKind::Tagged { fields, dicts, .. } if dicts.is_empty() => {
                for f in fields {
                    push_val(f, worklist, &mut stack);
                }
            }
            PoolNodeKind::Record { fields } => {
                for (_, f) in fields {
                    push_val(f, worklist, &mut stack);
                }
            }
            _ => return None,
        }
    }
    Some(())
}

const fn is_pure_intrinsic(kind: Intrinsic) -> bool {
    match kind {
        Intrinsic::Show
        | Intrinsic::MatchFail
        | Intrinsic::StringStartsWith
        | Intrinsic::StringIncludes
        | Intrinsic::PrimitiveCompare
        | Intrinsic::PrimitiveHash
        | Intrinsic::IntUnsafeDiv
        | Intrinsic::IntUnsafeRem
        | Intrinsic::StringLength
        | Intrinsic::NumberToFloat
        | Intrinsic::FloatMin
        | Intrinsic::FloatMax
        | Intrinsic::ArrayToList
        | Intrinsic::ToBigInt
        | Intrinsic::ListRange
        | Intrinsic::RecordGet
        | Intrinsic::RecordExtend
        | Intrinsic::RecordRemove
        | Intrinsic::RecordProject
        | Intrinsic::RecordMergeDisjoint
        | Intrinsic::RecordOverlay
        | Intrinsic::RecordLabels
        | Intrinsic::SeqOfList
        | Intrinsic::SeqToList
        | Intrinsic::ExitIsSuccess
        | Intrinsic::ExitIsFailure
        | Intrinsic::ExitHasInterrupts
        | Intrinsic::Int(_)
        | Intrinsic::FixedWidth(_)
        | Intrinsic::Float(_)
        | Intrinsic::BigInt(_)
        | Intrinsic::String(_)
        | Intrinsic::List(_)
        | Intrinsic::Record(_)
        | Intrinsic::Bytes(_)
        | Intrinsic::Hash(_)
        | Intrinsic::Json(_)
        | Intrinsic::BigDecimal(_)
        | Intrinsic::RegExp(_)
        | Intrinsic::Duration(_)
        | Intrinsic::Outcome(_)
        | Intrinsic::Gen(_)
        | Intrinsic::Path(_)
        | Intrinsic::Cron(_)
        | Intrinsic::Graph(_) => true,
        Intrinsic::Hamt(op) => op.is_pure_persistent(),
        Intrinsic::PrintLine
        | Intrinsic::LocalArray(_)
        | Intrinsic::Arena(_)
        | Intrinsic::RefMake
        | Intrinsic::RefGet
        | Intrinsic::RefSet
        | Intrinsic::RefModify
        | Intrinsic::RefSame
        | Intrinsic::ScopeRun
        | Intrinsic::ScopeCurrent
        | Intrinsic::ArenaMake
        | Intrinsic::ArenaAlloc
        | Intrinsic::ArenaGet
        | Intrinsic::Try
        | Intrinsic::FromResult
        | Intrinsic::Raise
        | Intrinsic::LayerSucceed
        | Intrinsic::LayerRun
        | Intrinsic::LayerMerge
        | Intrinsic::Host(_)
        | Intrinsic::LazyMake
        | Intrinsic::LazyMakeLocal
        | Intrinsic::LazyForce
        | Intrinsic::ScopeAddFinalizer
        | Intrinsic::ScopeAddFinalizerExit
        | Intrinsic::ScopeAddClose
        | Intrinsic::AcquireRelease
        | Intrinsic::Bracket
        | Intrinsic::Uninterruptible
        | Intrinsic::Debug(_)
        | Intrinsic::Schema(_)
        | Intrinsic::JsonSchema(_)
        | Intrinsic::DateTime(_)
        | Intrinsic::EffectExit
        | Intrinsic::EffectDie
        | Intrinsic::EffectCatchDefect
        | Intrinsic::FailureRethrow
        | Intrinsic::Async(_)
        | Intrinsic::Layer(_)
        | Intrinsic::Crypto(_)
        | Intrinsic::Config(_)
        | Intrinsic::Arbitrary(_)
        | Intrinsic::HostService(_)
        | Intrinsic::Cli(_)
        | Intrinsic::Queue(_)
        | Intrinsic::ListSortBy
        | Intrinsic::ListCallback(_) => false,
    }
}
