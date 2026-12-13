//! Runtime execution for fused `try` calls (`Instr::TryCall`) and pure `Unit`
//! `OpClass::Tail` handler arm scalar memoization (`Instr::PerformUnitMemo`)
//! (`#981` Commit 6).
//!
//! Soundness is proved in Lean in `formal/Formal/Bytecode/Opt/TryUnitArm.lean`
//! (`Flick.Bytecode.tryUnitArm_sim`, `Flick.Bytecode.tryUnitArm_translate_correct`)
//! and composed end-to-end in `formal/Formal/Bytecode/Opt/Pipeline.lean`
//! (`Flick.Bytecode.optimizeAll_sim`, `Flick.Bytecode.optimizeAll_translate_correct`).

use flick_core::ir::memory::MemorySpan;
use flick_core::types::OpClass;
#[cfg(feature = "vm-plugins")]
use serde::{Deserialize, Serialize};

use crate::reference::{Data, Error, Heap, Value};

use super::machine::{ColdEnd, End, GlobalState, GuardMode, Machine, RegVal};
use super::machine_handlers::PerformLookup;
use super::machine_scalar_handlers::{
    FoldedScalarOp, MAX_SCALAR_SLOTS, UnfoldedScalarOp, eval_folded_ops,
};

/// Speculative side-effect-free stack-register template for integer callees
/// fused under `try`. Returns `Some((int_result, steps))` on pure integer `Ok`
/// paths and `None` on any `Raise`/`Die`/non-scalar path.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "vm-plugins", derive(Serialize, Deserialize))]
pub(crate) struct ScalarTryTemplate {
    pub(crate) num_captures: usize,
    pub(crate) arg_regs: Vec<u8>,
    pub(crate) guard_globals: Vec<(usize, usize)>,
    pub(crate) ops: Vec<UnfoldedScalarOp>,
}

impl ScalarTryTemplate {
    pub(crate) fn eval(&self, all_args: &[i32]) -> Option<(i32, usize)> {
        if all_args.len() != self.num_captures + self.arg_regs.len() {
            return None;
        }
        let (cap_ints, direct_ints) = all_args.split_at(self.num_captures);
        let mut regs = [0i32; MAX_SCALAR_SLOTS];
        for (&r, &v) in self.arg_regs.iter().zip(direct_ints) {
            regs[r as usize] = v;
        }
        let folded: Vec<FoldedScalarOp> = self
            .ops
            .iter()
            .map(|op| match *op {
                UnfoldedScalarOp::Const { dst, val } => Some(FoldedScalarOp::Const { dst, val }),
                UnfoldedScalarOp::LoadCapture { dst, cap_idx } => Some(FoldedScalarOp::Const {
                    dst,
                    val: *cap_ints.get(cap_idx)?,
                }),
                UnfoldedScalarOp::Copy { dst, src } => Some(FoldedScalarOp::Copy { dst, src }),
                UnfoldedScalarOp::IntArith {
                    dst,
                    op,
                    left,
                    right,
                } => Some(FoldedScalarOp::IntArith {
                    dst,
                    op,
                    left,
                    right,
                }),
                UnfoldedScalarOp::IntCmp {
                    dst,
                    op,
                    left,
                    right,
                } => Some(FoldedScalarOp::IntCmp {
                    dst,
                    op,
                    left,
                    right,
                }),
                UnfoldedScalarOp::IntNeg { dst, src } => Some(FoldedScalarOp::IntNeg { dst, src }),
                UnfoldedScalarOp::IntUnsafeDivRem {
                    dst,
                    is_rem,
                    left,
                    right,
                } => Some(FoldedScalarOp::IntUnsafeDivRem {
                    dst,
                    is_rem,
                    left,
                    right,
                }),
                UnfoldedScalarOp::BoolBin {
                    dst,
                    is_and,
                    left,
                    right,
                } => Some(FoldedScalarOp::BoolBin {
                    dst,
                    is_and,
                    left,
                    right,
                }),
                UnfoldedScalarOp::BoolNot { dst, src } => {
                    Some(FoldedScalarOp::BoolNot { dst, src })
                }
                UnfoldedScalarOp::Jump { target } => Some(FoldedScalarOp::Jump { target }),
                UnfoldedScalarOp::Branch {
                    cond,
                    then_pc,
                    else_pc,
                } => Some(FoldedScalarOp::Branch {
                    cond,
                    then_pc,
                    else_pc,
                }),
                UnfoldedScalarOp::CmpBranch {
                    op,
                    left,
                    right,
                    then_pc,
                    else_pc,
                } => Some(FoldedScalarOp::CmpBranch {
                    op,
                    left,
                    right,
                    then_pc,
                    else_pc,
                }),
                UnfoldedScalarOp::RetInt { src } => Some(FoldedScalarOp::RetInt { src }),
                UnfoldedScalarOp::Bail => Some(FoldedScalarOp::Bail),
            })
            .collect::<Option<_>>()?;
        eval_folded_ops(&folded, &mut regs)
    }
}

/// Per-installation memoization slot for a provably pure `Unit`-argument
/// `OpClass::Tail` handler arm with deeply immutable closure captures.
pub(crate) struct UnitArmMemo {
    pub(crate) cached: Option<Value>,
    pub(crate) guard_globals: Vec<(usize, usize)>,
}

enum MemoState {
    Unavailable,
    Cold,
    Hit(Value),
}

/// Returns true for unboxed Copy scalar values whose reuse requires zero heap
/// refcount operations.
pub(crate) const fn is_copy_scalar_value(v: &Value) -> bool {
    matches!(
        v,
        Value::Unit
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Int8(_)
            | Value::Int16(_)
            | Value::Int64(_)
            | Value::UInt8(_)
            | Value::UInt16(_)
            | Value::UInt32(_)
            | Value::UInt64(_)
            | Value::Float(_)
            | Value::Float32(_)
    )
}

/// Returns true iff `val` contains no mutable cells (`Ref`, `Var`, `Lazy`,
/// `Arena`), closures, tasks, continuations, or foreign handles at any depth.
pub(crate) fn is_deeply_immutable_value(heap: &Heap, val: &Value, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    if is_copy_scalar_value(val) {
        return true;
    }
    match val {
        Value::Aggregate {
            ordinary_fields,
            fields,
            ..
        } => {
            *ordinary_fields == fields.len()
                && fields
                    .iter()
                    .all(|f| is_deeply_immutable_value(heap, f, depth + 1))
        }
        Value::Object(tok) => {
            let Ok(obj) = heap.object(tok.id) else {
                return false;
            };
            match &obj.data {
                Data::String(_)
                | Data::Utf16(_)
                | Data::Bytes(_)
                | Data::JsonNull
                | Data::BigDecimal { .. }
                | Data::BigInt(_)
                | Data::Duration(_)
                | Data::RegExp { .. } => true,
                Data::Tagged {
                    ordinary_fields,
                    fields,
                    ..
                } => {
                    *ordinary_fields == fields.len()
                        && fields
                            .iter()
                            .all(|f| is_deeply_immutable_value(heap, f, depth + 1))
                }
                Data::Record(fields) => fields
                    .iter()
                    .all(|(_, f)| is_deeply_immutable_value(heap, f, depth + 1)),
                Data::BoxedAggregate { value, .. } => {
                    is_deeply_immutable_value(heap, value, depth + 1)
                }
                Data::HamtLeaf { entries, .. } => entries.iter().all(|(k, v)| {
                    is_deeply_immutable_value(heap, k, depth + 1)
                        && is_deeply_immutable_value(heap, v, depth + 1)
                }),
                Data::HamtBranch { children, .. } => children
                    .iter()
                    .all(|c| is_deeply_immutable_value(heap, c, depth + 1)),
                _ => false,
            }
        }
        _ => false,
    }
}

impl Machine<'_, '_> {
    fn guards_hold(&self, guard_globals: &[(usize, usize)]) -> bool {
        guard_globals.iter().all(|&(g_idx, init_code)| {
            self.image.globals.get(g_idx) == Some(&init_code)
                && !matches!(self.globals.get(g_idx), Some(GlobalState::Initializing))
        })
    }

    pub(super) fn init_installed_unit_memo(
        &self,
        class: OpClass,
        dicts: usize,
        arity: usize,
        func: &RegVal,
    ) -> Option<UnitArmMemo> {
        if class != OpClass::Tail
            || dicts != 0
            || arity != 1
            || self.image.pure_unit_arms.is_empty()
        {
            return None;
        }
        match func {
            RegVal::StaticClosure(code) => {
                let guards = self.image.pure_unit_arms.get(code)?;
                Some(UnitArmMemo {
                    cached: None,
                    guard_globals: guards.clone(),
                })
            }
            RegVal::Object(tok) => {
                let obj = self.heap.object(tok.id).ok()?;
                let Data::Closure {
                    execution,
                    code,
                    captures,
                } = &obj.data
                else {
                    return None;
                };
                if *execution != self.execution {
                    return None;
                }
                let fn_idx = *self.image.code_indices.get(code)?;
                let guards = self.image.pure_unit_arms.get(&fn_idx)?;
                if !captures
                    .iter()
                    .all(|c| is_deeply_immutable_value(self.heap, c, 0))
                {
                    return None;
                }
                Some(UnitArmMemo {
                    cached: None,
                    guard_globals: guards.clone(),
                })
            }
            _ => None,
        }
    }

    pub(super) fn exec_perform_unit_memo(
        &mut self,
        dst: usize,
        op_id: usize,
        unit_slot: usize,
        perform_span: Option<MemorySpan>,
    ) -> Result<(), Error> {
        if self.guard_mode == GuardMode::ForceFail || self.attn.has_debug() {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[unit_slot], perform_span);
        }
        if !matches!(self.peek_reg(unit_slot), Ok(RegVal::Unit)) {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[unit_slot], perform_span);
        }
        let PerformLookup::Handler(hit) = self.lookup_perform(op_id)? else {
            self.record_guard_fallback();
            return self.exec_perform(dst, op_id, &[], &[unit_slot], perform_span);
        };

        let state = {
            let op = &self.activations[&hit.activation_id].operations[hit.op_index];
            match &op.unit_memo {
                Some(memo) if self.guards_hold(&memo.guard_globals) => match &memo.cached {
                    Some(v) => MemoState::Hit(v.representation()),
                    None => MemoState::Cold,
                },
                _ => MemoState::Unavailable,
            }
        };

        match state {
            MemoState::Unavailable => {
                self.record_guard_fallback();
                self.exec_perform(dst, op_id, &[], &[unit_slot], perform_span)
            }
            MemoState::Cold => {
                // First `Unit` call in this handler installation: run the arm
                // normally and populate `unit_memo.cached` when `InvocationEnd::Tail`
                // delivers its scalar result.
                self.exec_perform(dst, op_id, &[], &[unit_slot], perform_span)
            }
            MemoState::Hit(val) => {
                let transfer_frames = self.frames.len() - hit.frame_index;
                let needed_fuel = u64::try_from(transfer_frames).unwrap_or(u64::MAX);
                if self.sandbox.fuel_limited && self.fuel < needed_fuel {
                    return self.exec_perform(dst, op_id, &[], &[unit_slot], perform_span);
                }
                self.transfer_fuel(transfer_frames)?;
                let _ = self.take_reg(unit_slot)?;
                self.store_value(dst, val)
            }
        }
    }

    pub(super) fn record_tail_unit_memo(
        &mut self,
        memo_slot: Option<(usize, usize)>,
        val: &RegVal,
    ) {
        let Some((act_id, op_idx)) = memo_slot else {
            return;
        };
        let Ok(v) = val.value_rep() else {
            return;
        };
        if !is_copy_scalar_value(&v) {
            return;
        }
        if let Some(act) = self.activations.get_mut(&act_id)
            && let Some(op) = act.operations.get_mut(op_idx)
            && let Some(memo) = &mut op.unit_memo
            && memo.cached.is_none()
        {
            memo.cached = Some(v);
        }
    }

    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "fused TryCall fast paths share guard and operand staging"
    )]
    pub(super) fn exec_try_call(
        &mut self,
        dst: usize,
        callee_code: usize,
        callee_captures: Option<usize>,
        guard_globals: &[(usize, usize)],
        args: &[usize],
        sel_code: usize,
        sel_captures: &[usize],
        hit_pc: usize,
    ) -> Result<(), Error> {
        let mut guards_ok = self.guard_mode == GuardMode::Normal
            && !self.attn.has_debug()
            && self.sandbox.max_stack_depth.is_none()
            && self.guards_hold(guard_globals);

        if guards_ok {
            for &slot in args.iter().chain(sel_captures.iter()) {
                match self.peek_reg(slot) {
                    Ok(reg) if reg.needs_admit() => {
                        if reg
                            .value_rep()
                            .and_then(|v| self.heap.admit_not_reuse_token(&v))
                            .is_err()
                        {
                            guards_ok = false;
                            break;
                        }
                    }
                    Ok(_) => {}
                    Err(_) => {
                        guards_ok = false;
                        break;
                    }
                }
            }
        }

        if !guards_ok {
            self.record_guard_fallback();
            return Ok(());
        }

        // Fast path 1: speculative register evaluation for supported integer `try` callees.
        if args.len() <= 8
            && let Some(tpl) = self.image.scalar_try_callees.get(&callee_code)
            && tpl.num_captures + tpl.arg_regs.len() == args.len()
            && self.guards_hold(&tpl.guard_globals)
        {
            let mut int_args = [0i32; 8];
            let mut all_ints = true;
            for (i, &slot) in args.iter().enumerate() {
                if let Ok(RegVal::Int(v)) = self.peek_reg(slot) {
                    int_args[i] = *v;
                } else {
                    all_ints = false;
                    break;
                }
            }
            if all_ints
                && let Some((res_int, steps)) = tpl.eval(&int_args[..args.len()])
                && (!self.sandbox.fuel_limited
                    || self.fuel >= u64::try_from(steps.saturating_add(1)).unwrap_or(u64::MAX))
            {
                self.charge_fuel(steps.saturating_add(1))?;
                for &slot in args {
                    let _ = self.take_reg(slot)?;
                }
                for &cap_slot in sel_captures {
                    let reg = self.take_reg(cap_slot)?;
                    self.drop_reg(reg)?;
                }
                self.store_reg(dst, RegVal::Int(res_int))?;
                self.frame_mut().pc = hit_pc;
                return Ok(());
            }
        }

        // Fast path 2: invoke `callee_code` directly under `End::Try`, eliding
        // the intermediate `body` `Data::Closure` allocation and wrapper frame.
        let call_vals = match callee_captures {
            None => {
                let mut vals = Vec::with_capacity(args.len());
                for &slot in args {
                    vals.push(self.take_reg(slot)?);
                }
                vals
            }
            Some(0) => {
                let mut vals = Vec::with_capacity(1 + args.len());
                vals.push(RegVal::StaticClosure(callee_code));
                for &slot in args {
                    vals.push(self.take_reg(slot)?);
                }
                vals
            }
            Some(k) => {
                let mut cap_vals = Vec::with_capacity(k);
                for &slot in &args[..k] {
                    let reg = self.take_reg(slot)?;
                    cap_vals.push(self.materialize_reg(reg));
                }
                let clos = self.heap.allocate(Data::Closure {
                    execution: self.execution,
                    code: self.image.ir_codes[callee_code],
                    captures: cap_vals,
                });
                let mut vals = Vec::with_capacity(1 + args.len() - k);
                vals.push(RegVal::from_value(clos));
                for &slot in &args[k..] {
                    vals.push(self.take_reg(slot)?);
                }
                vals
            }
        };

        let selector = if sel_captures.is_empty() {
            RegVal::StaticClosure(sel_code)
        } else {
            let mut caps = Vec::with_capacity(sel_captures.len());
            for &cap_slot in sel_captures {
                let reg = self.take_reg(cap_slot)?;
                caps.push(self.materialize_reg(reg));
            }
            RegVal::from_value(self.heap.allocate(Data::Closure {
                execution: self.execution,
                code: self.image.ir_codes[sel_code],
                captures: caps,
            }))
        };

        self.frame_mut().pc = hit_pc;
        self.push_call(
            callee_code,
            call_vals,
            End::cold(ColdEnd::Try { selector, dst }),
        )
    }
}
