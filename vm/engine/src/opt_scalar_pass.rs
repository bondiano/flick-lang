//! Pass driver and zero-capture effect-shim application fusion for scalar
//! integer `OpClass::Tail` handlers (`#981` Commit 5).
//!
//! Soundness of `PerformScalar` dispatch with folded integer captures is proved
//! in Lean in `formal/Formal/Bytecode/Opt/ScalarHandlers.lean`
//! (`Flick.Bytecode.scalarHandlers_sim` and
//! `Flick.Bytecode.scalarHandlers_translate_correct`).

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::BinOp;
use flick_core::ir::memory::{Intrinsic, MemorySpan};
use flick_core::numeric::{Arith, Num};
use flick_core::types::OpClass;

use super::opcode::{CompiledFunction, Immediate, Instr, PoolNodeKind, Prepared, ValueSource};
use super::opt_pc::{collect_jump_targets, compute_fallback_pcs, rewrite_with_pc_map};
use super::opt_scalar_handlers::{
    IntCmpOp, ParamInit, RegTy, ScalarSrc, UnfoldedScalarOp, analyze_scalar_tail,
};

pub(super) fn merge_state(
    entry_states: &mut [Option<Vec<RegTy>>],
    target: usize,
    next: &[RegTy],
) -> bool {
    if let Some(existing) = &entry_states[target] {
        existing.as_slice() == next
    } else {
        entry_states[target] = Some(next.to_vec());
        true
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn step_scalar_closure_instr(
    prepared: &Prepared,
    session_mode: bool,
    instr: &Instr,
    pc: usize,
    len: usize,
    state: &mut [RegTy],
    entry_states: &mut [Option<Vec<RegTy>>],
    guard_globals: &mut BTreeSet<(usize, usize)>,
    vregs: &[u8],
) -> Option<()> {
    match instr {
        Instr::Global { dst, global } => {
            if session_mode {
                return None;
            }
            let (init_code, fn_code) = match_static_global_closure(prepared, *global)?;
            guard_globals.insert((*global, init_code));
            *state.get_mut(*dst)? = RegTy::KnownClosure {
                code: fn_code,
                caps: [0; 4],
                len: 0,
            };
        }
        Instr::Closure {
            dst,
            code,
            captures,
        } if captures.len() <= 4 => {
            let mut caps = [0u8; 4];
            for (i, &c_slot) in captures.iter().enumerate() {
                if *state.get(c_slot)? != RegTy::Int {
                    return None;
                }
                state[c_slot] = RegTy::Uninit;
                caps[i] = vregs[c_slot];
            }
            *state.get_mut(*dst)? = RegTy::KnownClosure {
                code: *code,
                caps,
                len: u8::try_from(captures.len()).ok()?,
            };
        }
        Instr::GuardInlined {
            callee: Some((fn_slot, expected_code)),
            miss_pc,
        } if *miss_pc > pc + 1 => {
            let RegTy::KnownClosure { code, .. } = *state.get(*fn_slot)? else {
                return None;
            };
            if code != *expected_code {
                return None;
            }
        }
        _ => return None,
    }
    if pc + 1 >= len || !merge_state(entry_states, pc + 1, state) {
        return None;
    }
    Some(())
}

pub(super) fn match_static_global_closure(
    prepared: &Prepared,
    global_id: usize,
) -> Option<(usize, usize)> {
    let init_code = *prepared.globals.get(global_id)?;
    let func = prepared.functions.get(init_code)?;
    if !func.params.is_empty() || func.instructions.len() != 2 {
        return None;
    }
    let Instr::Closure {
        dst,
        code,
        captures,
    } = &func.instructions[0]
    else {
        return None;
    };
    if !captures.is_empty() {
        return None;
    }
    match &func.instructions[1] {
        Instr::Return { value } if value == dst => Some((init_code, *code)),
        _ => None,
    }
}

pub(super) fn translate_div_rem_apply(
    prepared: &Prepared,
    dst: usize,
    function: usize,
    argument: usize,
    state: &mut [RegTy],
    vregs: &[u8],
) -> Option<UnfoldedScalarOp> {
    let RegTy::KnownClosure { code, caps, len: 1 } = *state.get(function)? else {
        return None;
    };
    if function == argument || *state.get(argument)? != RegTy::Int {
        return None;
    }
    let is_rem = match_unsafe_div_rem_closure(prepared.functions.get(code)?)?;
    state[function] = RegTy::Uninit;
    state[argument] = RegTy::Uninit;
    *state.get_mut(dst)? = RegTy::Int;
    Some(UnfoldedScalarOp::IntUnsafeDivRem {
        dst: vregs[dst],
        is_rem,
        left: caps[0],
        right: vregs[argument],
    })
}

fn match_unsafe_div_rem_closure(func: &CompiledFunction) -> Option<bool> {
    if func.params.len() != 2 || func.instructions.len() != 3 {
        return None;
    }
    let (self_slot, rhs_slot) = (func.params[0], func.params[1]);
    let Instr::ProjectOwned {
        dst: lhs_slot,
        object,
        field: 0,
    } = &func.instructions[0]
    else {
        return None;
    };
    if *object != self_slot || *lhs_slot == rhs_slot {
        return None;
    }
    let Instr::Primitive {
        dst,
        kind: kind @ (Intrinsic::IntUnsafeDiv | Intrinsic::IntUnsafeRem),
        args,
    } = &func.instructions[1]
    else {
        return None;
    };
    if args.as_slice() != [*lhs_slot, rhs_slot] {
        return None;
    }
    match &func.instructions[2] {
        Instr::Return { value } if value == dst => Some(*kind == Intrinsic::IntUnsafeRem),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "mirrors translate_div_rem_call state slices in the scalar loop pass"
)]
pub(super) fn translate_div_rem_direct(
    prepared: &Prepared,
    session_mode: bool,
    op: &super::opcode::DirectCallOp,
    pc: usize,
    len: usize,
    state: &mut [RegTy],
    entry_states: &mut [Option<Vec<RegTy>>],
    guard_globals: &mut BTreeSet<(usize, usize)>,
    vregs: &[u8],
) -> Option<UnfoldedScalarOp> {
    if op.dsts.len() != 1
        || op.args.len() != 2
        || op.hit_pc <= pc
        || op.hit_pc >= len
        || (session_mode && !op.guard_globals.is_empty())
    {
        return None;
    }
    let (l, r) = (op.args[0], op.args[1]);
    if l == r || *state.get(l)? != RegTy::Int || *state.get(r)? != RegTy::Int {
        return None;
    }
    let is_rem = match_unsafe_div_rem_direct(prepared.functions.get(op.code)?)?;
    state[l] = RegTy::Uninit;
    state[r] = RegTy::Uninit;
    *state.get_mut(op.dsts[0])? = RegTy::Int;
    guard_globals.extend(op.guard_globals.iter().copied());
    if !merge_state(entry_states, op.hit_pc, state) {
        return None;
    }
    Some(UnfoldedScalarOp::IntUnsafeDivRem {
        dst: vregs[op.dsts[0]],
        is_rem,
        left: vregs[l],
        right: vregs[r],
    })
}

fn match_unsafe_div_rem_direct(func: &CompiledFunction) -> Option<bool> {
    if func.params.len() != 2 || func.instructions.len() != 2 {
        return None;
    }
    let (lhs_slot, rhs_slot) = (func.params[0], func.params[1]);
    let Instr::Primitive {
        dst,
        kind: kind @ (Intrinsic::IntUnsafeDiv | Intrinsic::IntUnsafeRem),
        args,
    } = &func.instructions[0]
    else {
        return None;
    };
    if args.as_slice() != [lhs_slot, rhs_slot] {
        return None;
    }
    match &func.instructions[1] {
        Instr::Return { value } if value == dst => Some(*kind == Intrinsic::IntUnsafeRem),
        _ => None,
    }
}

pub(super) const fn map_int_cmp(op: BinOp) -> Option<IntCmpOp> {
    match op {
        BinOp::Eq | BinOp::Same => Some(IntCmpOp::Eq),
        BinOp::NotEq | BinOp::NotSame => Some(IntCmpOp::NotEq),
        BinOp::Lt => Some(IntCmpOp::Lt),
        BinOp::Le => Some(IntCmpOp::Le),
        BinOp::Gt => Some(IntCmpOp::Gt),
        BinOp::Ge => Some(IntCmpOp::Ge),
        _ => None,
    }
}

pub(super) fn check_int_source(
    src: ValueSource,
    state: &mut [RegTy],
    vregs: &[u8],
    consume: bool,
) -> Option<ScalarSrc> {
    match src {
        ValueSource::Slot(s) => {
            if *state.get(s)? != RegTy::Int {
                return None;
            }
            if consume {
                state[s] = RegTy::Uninit;
            }
            Some(ScalarSrc::Reg(*vregs.get(s)?))
        }
        ValueSource::Immediate(Immediate::Int(v)) => Some(ScalarSrc::Const(v)),
        _ => None,
    }
}

pub(super) fn translate_bin_op(
    dst: usize,
    op: BinOp,
    left: ValueSource,
    right: ValueSource,
    state: &mut [RegTy],
    vregs: &[u8],
) -> Option<UnfoldedScalarOp> {
    let dst_u8 = *vregs.get(dst)?;
    match op {
        BinOp::Arith(
            arith @ (Arith::Add | Arith::Sub | Arith::Mul | Arith::Div | Arith::Rem),
            Num::Int,
        ) => {
            let l_src = check_int_source(left, state, vregs, true)?;
            let r_src = check_int_source(right, state, vregs, true)?;
            *state.get_mut(dst)? = RegTy::Int;
            Some(UnfoldedScalarOp::IntArith {
                dst: dst_u8,
                op: arith,
                left: l_src,
                right: r_src,
            })
        }
        BinOp::And | BinOp::Or => {
            let (ValueSource::Slot(l), ValueSource::Slot(r)) = (left, right) else {
                return None;
            };
            if l == r || *state.get(l)? != RegTy::Bool || *state.get(r)? != RegTy::Bool {
                return None;
            }
            state[l] = RegTy::Uninit;
            state[r] = RegTy::Uninit;
            *state.get_mut(dst)? = RegTy::Bool;
            Some(UnfoldedScalarOp::BoolBin {
                dst: dst_u8,
                is_and: op == BinOp::And,
                left: vregs[l],
                right: vregs[r],
            })
        }
        other => {
            let cmp = map_int_cmp(other)?;
            let l_src = check_int_source(left, state, vregs, true)?;
            let r_src = check_int_source(right, state, vregs, true)?;
            *state.get_mut(dst)? = RegTy::Bool;
            Some(UnfoldedScalarOp::IntCmp {
                dst: dst_u8,
                op: cmp,
                left: l_src,
                right: r_src,
            })
        }
    }
}

pub(super) fn match_capture_forwarding_arm(
    func: &CompiledFunction,
    self_slot: usize,
    arg_slot: usize,
) -> Option<(usize, Vec<ParamInit>)> {
    let mut slot_origin: BTreeMap<usize, ParamInit> = BTreeMap::new();
    slot_origin.insert(arg_slot, ParamInit::ArgInt);
    let mut self_alive = true;

    for (pc, instr) in func.instructions.iter().enumerate() {
        match instr {
            Instr::Drop { src } if *src == self_slot && self_alive => {
                self_alive = false;
            }
            Instr::Project { dst, object, field }
                if *object == self_slot && *dst != self_slot && self_alive =>
            {
                slot_origin.insert(*dst, ParamInit::Capture(*field));
            }
            Instr::ProjectOwned { dst, object, field }
                if *object == self_slot && *dst != self_slot && self_alive =>
            {
                self_alive = false;
                slot_origin.insert(*dst, ParamInit::Capture(*field));
            }
            Instr::TailCall { code, args, .. }
                if !self_alive && pc + 2 == func.instructions.len() =>
            {
                if !matches!(func.instructions[pc + 1], Instr::Return { .. }) {
                    return None;
                }
                let mut inits = Vec::with_capacity(args.len());
                for a in args {
                    inits.push(*slot_origin.get(a)?);
                }
                return Some((*code, inits));
            }
            _ => return None,
        }
    }
    None
}

fn match_perform_shim(func: &CompiledFunction, candidate_ops: &BTreeSet<usize>) -> Option<usize> {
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

pub(super) fn optimize_scalar_handlers(prepared: &mut Prepared, session_mode: bool) {
    let mut scalar_arms = BTreeMap::new();
    for func_idx in 0..prepared.functions.len() {
        if let Some(tpl) = analyze_scalar_tail(prepared, func_idx, session_mode) {
            scalar_arms.insert(func_idx, tpl);
        }
    }
    if scalar_arms.is_empty() {
        prepared.scalar_arms.clear();
        return;
    }

    let mut candidate_ops = BTreeSet::new();
    for func in &prepared.functions {
        let mut slot_codes = BTreeMap::new();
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
                            && slot_codes
                                .get(&op.function)
                                .is_some_and(|c| scalar_arms.contains_key(c))
                        {
                            candidate_ops.insert(op.op_id);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    prepared.scalar_arms = scalar_arms;
    if candidate_ops.is_empty() {
        return;
    }

    let mut perform_shims = BTreeMap::new();
    for (idx, func) in prepared.functions.iter().enumerate() {
        if let Some(op_id) = match_perform_shim(func, &candidate_ops) {
            perform_shims.insert(idx, op_id);
        }
    }

    for func in &mut prepared.functions {
        let fallback_pcs = compute_fallback_pcs(&func.instructions);
        for (pc, instr) in func.instructions.iter_mut().enumerate() {
            if fallback_pcs[pc] {
                continue;
            }
            if let Instr::Perform {
                dst,
                op_id,
                dicts,
                args,
            } = instr
                && dicts.is_empty()
                && args.len() == 1
                && candidate_ops.contains(op_id)
            {
                *instr = Instr::PerformScalar {
                    dst: *dst,
                    op_id: *op_id,
                    arg: args[0],
                };
            }
        }

        if !perform_shims.is_empty() {
            fuse_perform_shim_applies(func, &perform_shims);
        }
    }
}

fn fuse_perform_shim_applies(func: &mut CompiledFunction, shims: &BTreeMap<usize, usize>) {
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
                Instr::PerformScalar {
                    dst: *dst,
                    op_id,
                    arg: *argument,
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
