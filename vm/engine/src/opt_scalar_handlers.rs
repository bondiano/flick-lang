//! Straight-line and acyclic scalar integer `OpClass::Tail` handler arm
//! static analysis and `PerformScalar` rewriting (`#981` Commit 5).
//!
//! Soundness of `PerformScalar` dispatch with folded integer captures is proved
//! in Lean in `formal/Formal/Bytecode/Opt/ScalarHandlers.lean`
//! (`Flick.Bytecode.scalarHandlers_sim` and
//! `Flick.Bytecode.scalarHandlers_translate_correct`).

use std::collections::BTreeSet;

use flick_core::ir::Pat;
use flick_core::ir::memory::Intrinsic;
use flick_core::numeric::Num;

pub(crate) use super::machine_scalar_handlers::{
    FoldedScalarArm, IntCmpOp, MAX_SCALAR_SLOTS, ScalarSrc, ScalarTailTemplate, UnfoldedScalarOp,
};
use super::opcode::{CompiledFunction, Immediate, Instr, Prepared, ValueSource};

const MAX_SCALAR_INSTRS: usize = 40;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RegTy {
    Uninit,
    SelfClos,
    MatchPair(u8),
    KnownClosure { code: usize, caps: [u8; 4], len: u8 },
    Int,
    Bool,
}

use super::opt_scalar_pass::{
    check_int_source, map_int_cmp, match_capture_forwarding_arm, merge_state,
    step_scalar_closure_instr, translate_bin_op, translate_div_rem_apply, translate_div_rem_direct,
};

#[derive(Clone, Copy)]
pub(super) enum ParamInit {
    SelfClos,
    ArgInt,
    Capture(usize),
}

pub(crate) fn analyze_scalar_tail(
    prepared: &Prepared,
    func_idx: usize,
    session_mode: bool,
) -> Option<ScalarTailTemplate> {
    let func = prepared.functions.get(func_idx)?;
    if func.params.len() != 2 {
        return None;
    }
    let (self_slot, arg_slot) = (func.params[0], func.params[1]);
    if self_slot == arg_slot || self_slot >= func.slots || arg_slot >= func.slots {
        return None;
    }
    if let Some((body_code, param_inits)) = match_capture_forwarding_arm(func, self_slot, arg_slot)
        && body_code != func_idx
    {
        return analyze_scalar_body(
            prepared,
            prepared.functions.get(body_code)?,
            &param_inits,
            false,
            session_mode,
        )
        .map(|(t, _)| t);
    }
    analyze_scalar_body(
        prepared,
        func,
        &[ParamInit::SelfClos, ParamInit::ArgInt],
        false,
        session_mode,
    )
    .map(|(t, _)| t)
}

#[allow(clippy::too_many_lines)]
pub(super) fn analyze_scalar_body(
    prepared: &Prepared,
    func: &CompiledFunction,
    param_inits: &[ParamInit],
    bail_on_unknown: bool,
    session_mode: bool,
) -> Option<(ScalarTailTemplate, Vec<u8>)> {
    if func.params.len() != param_inits.len()
        || func.slots == 0
        || func.slots > MAX_SCALAR_SLOTS
        || func.instructions.is_empty()
        || func.instructions.len() > MAX_SCALAR_INSTRS
    {
        return None;
    }

    let vregs: Vec<u8> = (0..func.slots)
        .map(|s| u8::try_from(s).ok())
        .collect::<Option<_>>()?;
    let len = func.instructions.len();
    let mut entry_states: Vec<Option<Vec<RegTy>>> = vec![None; len];
    let mut init = vec![RegTy::Uninit; func.slots];

    let mut used_captures = BTreeSet::new();
    let mut guard_globals = BTreeSet::new();
    let mut raw_ops: Vec<Option<UnfoldedScalarOp>> = Vec::new();
    let mut self_slot_opt = None;
    let mut arg_regs = Vec::new();

    for (&p_slot, &p_init) in func.params.iter().zip(param_inits) {
        if p_slot >= func.slots || init[p_slot] != RegTy::Uninit {
            return None;
        }
        match p_init {
            ParamInit::SelfClos => {
                init[p_slot] = RegTy::SelfClos;
                self_slot_opt = Some(p_slot);
            }
            ParamInit::ArgInt => {
                init[p_slot] = RegTy::Int;
                arg_regs.push(vregs[p_slot]);
            }
            ParamInit::Capture(cap_idx) => {
                init[p_slot] = RegTy::Int;
                used_captures.insert(cap_idx);
                raw_ops.push(Some(UnfoldedScalarOp::LoadCapture {
                    dst: vregs[p_slot],
                    cap_idx,
                }));
            }
        }
    }
    let arg_reg = *arg_regs.first()?;
    let prologue_len = u8::try_from(raw_ops.len()).ok()?;
    entry_states[0] = Some(init);

    let mut pc_map = vec![0u8; len + 1];
    let mut emitted_count = prologue_len;
    let mut has_ret_int = false;
    let mut pc = 0usize;

    while pc < len {
        pc_map[pc] = emitted_count;
        let Some(mut state) = entry_states[pc].clone() else {
            raw_ops.push(None);
            pc += 1;
            continue;
        };

        // Recognize Flick's irrefutable binder match prologue:
        // `match m, src, (x | _)` ; `project flag, m.0` ; `branch flag, then_pc, else_pc`
        // where `else_pc` is statically dead because `Pat::Bind`/`Pat::Wild` is total.
        if pc + 2 < len
            && let Instr::Match {
                dst: m_slot,
                object: src_slot,
                pattern,
            } = &func.instructions[pc]
            && matches!(pattern.as_ref(), Pat::Bind(_) | Pat::Wild)
            && let Instr::Project {
                dst: flag_slot,
                object: m_obj,
                field: 0,
            } = &func.instructions[pc + 1]
            && m_obj == m_slot
            && flag_slot != m_slot
            && flag_slot != src_slot
            && let Instr::Branch {
                condition,
                then_pc,
                else_pc,
            } = &func.instructions[pc + 2]
            && condition == flag_slot
            && *then_pc == pc + 3
            && *else_pc > *then_pc
            && *state.get(*src_slot)? == RegTy::Int
        {
            let src_vreg = vregs[*src_slot];
            *state.get_mut(*m_slot)? = RegTy::MatchPair(src_vreg);
            *state.get_mut(*flag_slot)? = RegTy::Uninit;
            if !merge_state(&mut entry_states, *then_pc, &state) {
                return None;
            }
            pc_map[pc + 1] = emitted_count;
            pc_map[pc + 2] = emitted_count;
            raw_ops.extend([None, None, None]);
            pc += 3;
            continue;
        }

        let mut step_ctx = ScalarStepCtx {
            prepared,
            func,
            session_mode,
            self_slot_opt,
            vregs: &vregs,
            entry_states: &mut entry_states,
            used_captures: &mut used_captures,
            guard_globals: &mut guard_globals,
            has_ret_int: &mut has_ret_int,
        };
        let step_res = analyze_scalar_instr(&mut step_ctx, pc, &mut state);
        let op_opt = match step_res {
            Some(ScalarStep::Emit(op)) => Some(op),
            Some(ScalarStep::Skip) => None,
            None if bail_on_unknown => Some(UnfoldedScalarOp::Bail),
            None => return None,
        };

        if op_opt.is_some() {
            emitted_count = emitted_count.checked_add(1)?;
        }
        raw_ops.push(op_opt);
        pc += 1;
    }
    pc_map[len] = emitted_count;

    let mut ops: Vec<UnfoldedScalarOp> = raw_ops.into_iter().flatten().collect();
    if ops.len() <= usize::from(prologue_len) || !has_ret_int {
        return None;
    }
    for op in ops.iter_mut().skip(usize::from(prologue_len)) {
        match op {
            UnfoldedScalarOp::Jump { target } => {
                *target = pc_map[*target as usize];
            }
            UnfoldedScalarOp::Branch {
                then_pc, else_pc, ..
            }
            | UnfoldedScalarOp::CmpBranch {
                then_pc, else_pc, ..
            } => {
                *then_pc = pc_map[*then_pc as usize];
                *else_pc = pc_map[*else_pc as usize];
            }
            _ => {}
        }
    }

    Some((
        ScalarTailTemplate {
            arg_reg,
            used_captures: used_captures.into_iter().collect(),
            guard_globals: guard_globals.into_iter().collect(),
            ops,
        },
        arg_regs,
    ))
}

enum ScalarStep {
    Skip,
    Emit(UnfoldedScalarOp),
}

struct ScalarStepCtx<'a> {
    prepared: &'a Prepared,
    func: &'a CompiledFunction,
    session_mode: bool,
    self_slot_opt: Option<usize>,
    vregs: &'a [u8],
    entry_states: &'a mut [Option<Vec<RegTy>>],
    used_captures: &'a mut BTreeSet<usize>,
    guard_globals: &'a mut BTreeSet<(usize, usize)>,
    has_ret_int: &'a mut bool,
}

#[expect(
    clippy::too_many_lines,
    reason = "single-pass scalar register abstract transfer over Engine opcodes"
)]
fn analyze_scalar_instr(
    ctx: &mut ScalarStepCtx<'_>,
    pc: usize,
    state: &mut [RegTy],
) -> Option<ScalarStep> {
    let len = ctx.func.instructions.len();
    let instr = &ctx.func.instructions[pc];
    let op = match instr {
        Instr::Global { .. } | Instr::Closure { .. } | Instr::GuardInlined { .. } => {
            step_scalar_closure_instr(
                ctx.prepared,
                ctx.session_mode,
                instr,
                pc,
                len,
                state,
                ctx.entry_states,
                ctx.guard_globals,
                ctx.vregs,
            )?;
            None
        }
        Instr::Drop { src } => {
            if *state.get(*src)? == RegTy::Uninit {
                return None;
            }
            state[*src] = RegTy::Uninit;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            None
        }
        Instr::Literal { dst, value } => {
            let (val, ty) = match *value {
                Immediate::Int(n) => (n, RegTy::Int),
                Immediate::Bool(b) => (i32::from(b), RegTy::Bool),
                _ => return None,
            };
            *state.get_mut(*dst)? = ty;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(UnfoldedScalarOp::Const {
                dst: ctx.vregs[*dst],
                val,
            })
        }
        Instr::Project { dst, object, field } | Instr::ProjectOwned { dst, object, field } => {
            match *state.get(*object)? {
                RegTy::SelfClos if Some(*object) == ctx.self_slot_opt && *dst != *object => {
                    if matches!(instr, Instr::ProjectOwned { .. }) {
                        state[*object] = RegTy::Uninit;
                    }
                    *state.get_mut(*dst)? = RegTy::Int;
                    ctx.used_captures.insert(*field);
                    if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                        return None;
                    }
                    Some(UnfoldedScalarOp::LoadCapture {
                        dst: ctx.vregs[*dst],
                        cap_idx: *field,
                    })
                }
                RegTy::MatchPair(src_vreg) if *field == 1 && *dst != *object => {
                    if matches!(instr, Instr::ProjectOwned { .. }) {
                        state[*object] = RegTy::Uninit;
                    }
                    *state.get_mut(*dst)? = RegTy::Int;
                    if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                        return None;
                    }
                    Some(UnfoldedScalarOp::Copy {
                        dst: ctx.vregs[*dst],
                        src: src_vreg,
                    })
                }
                RegTy::KnownClosure {
                    caps, len: cap_len, ..
                } if *field < usize::from(cap_len) && *dst != *object => {
                    if matches!(instr, Instr::ProjectOwned { .. }) {
                        state[*object] = RegTy::Uninit;
                    }
                    *state.get_mut(*dst)? = RegTy::Int;
                    if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                        return None;
                    }
                    Some(UnfoldedScalarOp::Copy {
                        dst: ctx.vregs[*dst],
                        src: caps[*field],
                    })
                }
                _ => return None,
            }
        }
        Instr::Dup { src, dst } => {
            let ty = *state.get(*src)?;
            if !matches!(ty, RegTy::Int | RegTy::Bool) {
                return None;
            }
            *state.get_mut(*dst)? = ty;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(UnfoldedScalarOp::Copy {
                dst: ctx.vregs[*dst],
                src: ctx.vregs[*src],
            })
        }
        Instr::Move { dst, src } => {
            let ty = *state.get(*src)?;
            if !matches!(ty, RegTy::Int | RegTy::Bool) {
                return None;
            }
            state[*src] = RegTy::Uninit;
            *state.get_mut(*dst)? = ty;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(UnfoldedScalarOp::Copy {
                dst: ctx.vregs[*dst],
                src: ctx.vregs[*src],
            })
        }
        Instr::Binary {
            dst,
            op,
            left,
            right,
        } => {
            let uop = translate_bin_op(
                *dst,
                *op,
                ValueSource::Slot(*left),
                ValueSource::Slot(*right),
                state,
                ctx.vregs,
            )?;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(uop)
        }
        Instr::Compute {
            dst,
            op,
            left,
            right,
        } => {
            let uop = translate_bin_op(*dst, *op, *left, *right, state, ctx.vregs)?;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(uop)
        }
        Instr::Neg {
            dst,
            num: Num::Int,
            src,
        } => {
            if *state.get(*src)? != RegTy::Int {
                return None;
            }
            state[*src] = RegTy::Uninit;
            *state.get_mut(*dst)? = RegTy::Int;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(UnfoldedScalarOp::IntNeg {
                dst: ctx.vregs[*dst],
                src: ctx.vregs[*src],
            })
        }
        Instr::Not { dst, src } => {
            if *state.get(*src)? != RegTy::Bool {
                return None;
            }
            state[*src] = RegTy::Uninit;
            *state.get_mut(*dst)? = RegTy::Bool;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(UnfoldedScalarOp::BoolNot {
                dst: ctx.vregs[*dst],
                src: ctx.vregs[*src],
            })
        }
        Instr::Apply {
            dst,
            function,
            argument,
        } => {
            let uop = translate_div_rem_apply(
                ctx.prepared,
                *dst,
                *function,
                *argument,
                state,
                ctx.vregs,
            )?;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(uop)
        }
        Instr::TailApply {
            dst,
            function,
            argument,
        } if pc + 1 < len
            && matches!(ctx.func.instructions[pc + 1], Instr::Return { value } if value == *dst) =>
        {
            let uop = translate_div_rem_apply(
                ctx.prepared,
                *dst,
                *function,
                *argument,
                state,
                ctx.vregs,
            )?;
            if !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(uop)
        }
        Instr::Primitive {
            dst,
            kind: kind @ (Intrinsic::IntUnsafeDiv | Intrinsic::IntUnsafeRem),
            args,
        } if args.len() == 2 && args[0] != args[1] => {
            let (l, r) = (args[0], args[1]);
            if *state.get(l)? != RegTy::Int || *state.get(r)? != RegTy::Int {
                return None;
            }
            state[l] = RegTy::Uninit;
            state[r] = RegTy::Uninit;
            *state.get_mut(*dst)? = RegTy::Int;
            if pc + 1 >= len || !merge_state(ctx.entry_states, pc + 1, state) {
                return None;
            }
            Some(UnfoldedScalarOp::IntUnsafeDivRem {
                dst: ctx.vregs[*dst],
                is_rem: *kind == Intrinsic::IntUnsafeRem,
                left: ctx.vregs[l],
                right: ctx.vregs[r],
            })
        }
        Instr::CallDirect(op) | Instr::TailCallDirect(op) => Some(translate_div_rem_direct(
            ctx.prepared,
            ctx.session_mode,
            op,
            pc,
            len,
            state,
            ctx.entry_states,
            ctx.guard_globals,
            ctx.vregs,
        )?),
        Instr::Jump { target } if *target > pc && *target < len => {
            if !merge_state(ctx.entry_states, *target, state) {
                return None;
            }
            Some(UnfoldedScalarOp::Jump {
                target: u8::try_from(*target).ok()?,
            })
        }
        Instr::Branch {
            condition,
            then_pc,
            else_pc,
        } if *then_pc > pc && *else_pc > pc && *then_pc < len && *else_pc < len => {
            if *state.get(*condition)? != RegTy::Bool {
                return None;
            }
            state[*condition] = RegTy::Uninit;
            if !merge_state(ctx.entry_states, *then_pc, state)
                || !merge_state(ctx.entry_states, *else_pc, state)
            {
                return None;
            }
            Some(UnfoldedScalarOp::Branch {
                cond: ctx.vregs[*condition],
                then_pc: u8::try_from(*then_pc).ok()?,
                else_pc: u8::try_from(*else_pc).ok()?,
            })
        }
        Instr::CompareBranch {
            op,
            left,
            right,
            then_pc,
            else_pc,
        } if *then_pc > pc && *else_pc > pc && *then_pc < len && *else_pc < len => {
            let cmp = map_int_cmp(*op)?;
            let l_src = check_int_source(*left, state, ctx.vregs, true)?;
            let r_src = check_int_source(*right, state, ctx.vregs, true)?;
            if !merge_state(ctx.entry_states, *then_pc, state)
                || !merge_state(ctx.entry_states, *else_pc, state)
            {
                return None;
            }
            Some(UnfoldedScalarOp::CmpBranch {
                op: cmp,
                left: l_src,
                right: r_src,
                then_pc: u8::try_from(*then_pc).ok()?,
                else_pc: u8::try_from(*else_pc).ok()?,
            })
        }
        Instr::Return { value } => {
            if *state.get(*value)? != RegTy::Int {
                return None;
            }
            *ctx.has_ret_int = true;
            Some(UnfoldedScalarOp::RetInt {
                src: ctx.vregs[*value],
            })
        }
        _ => return None,
    };
    Some(op.map_or(ScalarStep::Skip, ScalarStep::Emit))
}
