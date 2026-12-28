//! Single-level flat instruction dispatch for the Engine.
//!
//! Replaces the previous four-stage `step_at -> step_instr -> step_data_instr
//! -> step_control` cascade with a single flat `match` over hot/medium opcodes
//! and a single `#[cold] #[inline(never)]` fallback ([`Machine::step_cold`]).

use flick_core::ir::memory::{DebugIntrinsic, Intrinsic};
use flick_core::numeric::Num;

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatVal, UNKNOWN_TABLE_IDX, intern_field};

use super::flat_scalar::immediate_float;
use super::machine::{End, Machine};
use super::opcode::{Instr, ValueSource};

impl Machine<'_, '_> {
    /// Executes one straight-line batchable instruction using the caller's
    /// cached frame register `base`.
    ///
    /// Callers must only pass instructions satisfying
    /// [`super::block_table::is_straight_line_batchable`].
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    #[expect(
        clippy::too_many_lines,
        reason = "flat straight-line batch dispatch over hot Engine opcodes"
    )]
    pub(super) fn exec_batch_instr(
        &mut self,
        base: usize,
        code: usize,
        pc: usize,
        instr: &Instr,
    ) -> Result<(), Error> {
        match instr {
            Instr::Literal { dst, value } => {
                let v = value.to_flat_val(self.heap);
                self.store_raw_at(base, *dst, v);
            }
            Instr::Move { dst, src } => {
                let reg = self.take_reg_at(base, *src)?;
                self.store_reg_at(base, *dst, reg)?;
            }
            Instr::Dup { src, dst } => {
                let dup = self.dup_slot_at(base, *src)?;
                self.store_raw_at(base, *dst, dup);
            }
            Instr::Drop { src } => {
                let reg = self.take_reg_at(base, *src)?;
                self.drop_reg(reg)?;
            }
            Instr::Binary {
                dst,
                op,
                left,
                right,
            } => {
                let reg = self.eval_compute_reg_at(
                    base,
                    *op,
                    ValueSource::Slot(*left),
                    ValueSource::Slot(*right),
                )?;
                self.store_reg_at(base, *dst, reg)?;
            }
            Instr::Compute {
                dst,
                op,
                left,
                right,
            } => {
                let reg = self.eval_compute_reg_at(base, *op, *left, *right)?;
                self.store_reg_at(base, *dst, reg)?;
            }
            Instr::IntBit {
                dst,
                op,
                left,
                right,
            } => {
                let reg = self.eval_int_bit_at(base, *op, *left, *right)?;
                self.store_reg_at(base, *dst, reg)?;
            }
            Instr::Not { dst, src } => {
                let reg = self.take_reg_at(base, *src)?;
                let Some(b) = reg.as_bool() else {
                    self.scratch.push(reg);
                    return Err(Error::ExpectedBoolean);
                };
                self.store_raw_at(base, *dst, FlatVal::from_bool(!b));
            }
            Instr::Neg { dst, num, src } => {
                let reg = self.take_reg_at(base, *src)?;
                if *num == Num::Int
                    && let Some(v) = reg.as_int()
                {
                    self.store_raw_at(base, *dst, FlatVal::from_int(v.wrapping_neg()));
                } else if *num == Num::Float
                    && let Some(v) = reg.as_unboxed_float()
                    && let Some(out) = immediate_float(-v)
                {
                    self.store_raw_at(base, *dst, out);
                } else {
                    self.exec_neg_slow(*dst, *num, reg)?;
                }
            }
            Instr::Construct {
                dst,
                tag,
                fields,
                dicts,
                rep,
                layout,
            } => {
                self.exec_construct(*dst, *tag, fields, dicts, *rep, layout.as_deref(), code, pc)?;
            }
            Instr::DropReuse { dst, object } => {
                let candidate = self.take_value_at(base, *object)?;
                let token = self.heap.drop_reuse(candidate)?;
                self.store_raw_at(base, *dst, token);
            }
            Instr::Reuse {
                dst,
                object,
                tag,
                fields,
                dicts,
                layout,
            } => {
                self.exec_reuse(*dst, *object, *tag, fields, dicts, layout.as_deref())?;
            }
            Instr::Project { dst, object, field } => {
                let receiver = self.peek_value_rep_at(base, *object)?;
                let val = self.heap.project(receiver, *field)?;
                self.store_reg_at(base, *dst, val)?;
            }
            Instr::ProjectOwned { dst, object, field } => {
                self.stage_slots(&[*object])?;
                let val = self.heap.project(self.scratch[0], *field)?;
                self.finish_primitive(*dst, val)?;
            }
            Instr::Record { dst, fields, rep } => self.exec_record(*dst, fields, *rep, code, pc)?,
            Instr::Field {
                site,
                dst,
                object,
                field,
            } => {
                let receiver = self.peek_value_rep_at(base, *object)?;
                let fid = self
                    .flat_tables()
                    .field_sites
                    .get(*site)
                    .copied()
                    .unwrap_or_else(|| intern_field(field));
                // the cache of a place takes memory at its first read
                let confirmed = self.image.functions[code].reserve.is_some();
                let site = (!confirmed).then_some(*site);
                let val = self.read_record_field(receiver, fid, field, site)?;
                self.store_reg_at(base, *dst, val)?;
            }
            Instr::FieldSlot {
                dst,
                object,
                field,
                slot,
            } => {
                let aux = self.flat_tables().fn_aux[code][pc] as usize;
                let fid = self.flat_tables().field_slots[aux];
                let value = self.read_record_slot(*object, fid, field, *slot)?;
                self.store_reg_at(base, *dst, value)?;
            }
            Instr::Closure {
                dst,
                code,
                captures,
            } => {
                if captures.is_empty() {
                    let code_idx = u32::try_from(*code).expect("closure code index fits in u32");
                    self.store_raw_at(
                        base,
                        *dst,
                        FlatVal::static_closure(code_idx, UNKNOWN_TABLE_IDX),
                    );
                } else {
                    self.exec_base_closure(*dst, *code, captures)?;
                }
            }
            Instr::ReadCell { dst, var } => self.exec_read_cell_at(base, *dst, *var)?,
            Instr::WriteCell { var, value } => self.exec_write_cell_at(base, *var, *value)?,
            Instr::UpdateCell { var, op, right } => {
                self.exec_update_cell_at(base, *var, *op, *right)?;
            }
            other => self.step_cold(code, pc, other)?,
        }
        Ok(())
    }

    /// Executes any single Engine instruction at `(code, pc)` via a single
    /// flat dispatch over hot/medium opcodes, delegating rare opcodes to
    /// [`Self::step_cold`].
    #[expect(
        clippy::too_many_lines,
        reason = "single flat dispatch over hot and medium Engine opcodes"
    )]
    pub(super) fn step_at(&mut self, code: usize, pc: usize, instr: &Instr) -> Result<(), Error> {
        let base = self.frame().base;
        match instr {
            Instr::Literal { .. }
            | Instr::Move { .. }
            | Instr::Dup { .. }
            | Instr::Drop { .. }
            | Instr::Binary { .. }
            | Instr::Compute { .. }
            | Instr::Not { .. }
            | Instr::Neg { .. }
            | Instr::IntBit { .. }
            | Instr::Construct { .. }
            | Instr::DropReuse { .. }
            | Instr::Reuse { .. }
            | Instr::Project { .. }
            | Instr::ProjectOwned { .. }
            | Instr::Record { .. }
            | Instr::Field { .. }
            | Instr::FieldSlot { .. }
            | Instr::Closure { .. }
            | Instr::ReadCell { .. }
            | Instr::WriteCell { .. }
            | Instr::UpdateCell { .. } => return self.exec_batch_instr(base, code, pc, instr),
            Instr::Jump { target } => {
                self.frame_mut().pc = *target;
            }
            Instr::Branch {
                condition,
                then_pc,
                else_pc,
            } => {
                let reg = self.take_reg_at(base, *condition)?;
                let Some(cond) = reg.as_bool() else {
                    self.scratch.push(reg);
                    return Err(Error::ExpectedBoolean);
                };
                self.frame_mut().pc = if cond { *then_pc } else { *else_pc };
            }
            Instr::CompareBranch {
                op,
                left,
                right,
                then_pc,
                else_pc,
            } => {
                let reg = self.eval_compute_reg_at(base, *op, *left, *right)?;
                let Some(cond) = reg.as_bool() else {
                    self.scratch.push(reg);
                    return Err(Error::ExpectedBoolean);
                };
                self.frame_mut().pc = if cond { *then_pc } else { *else_pc };
            }
            Instr::ListGetBranch { .. }
            | Instr::StringCharCodeAtBranch { .. }
            | Instr::SeqNextBranch { .. }
            | Instr::HamtGetBranch { .. } => {
                self.frame_mut().pc = self.exec_fused_branch(base, instr)?;
            }
            Instr::CompareOrdBranch {
                left,
                right,
                lt_pc,
                eq_pc,
                gt_pc,
            } => {
                let next_pc =
                    self.exec_compare_ord_branch(base, *left, *right, *lt_pc, *eq_pc, *gt_pc)?;
                self.frame_mut().pc = next_pc;
            }
            Instr::GuardInlined { callee, miss_pc } => {
                self.exec_guard_inlined(*callee, *miss_pc);
            }
            Instr::Call {
                dst,
                code: callee,
                args,
            } => self.call_registers(*callee, args, *dst, false)?,
            Instr::TailCall {
                dst,
                code: callee,
                args,
            } => self.call_registers(*callee, args, *dst, true)?,
            Instr::CallDirect(op) => self.exec_call_direct(op)?,
            Instr::TailCallDirect(op) => self.exec_tail_call_direct(op)?,
            Instr::ReturnMulti { values } => self.exec_return_multi(values)?,
            Instr::Apply {
                dst,
                function,
                argument,
            } => {
                if let Some(inst) = self.instrumentation.as_deref_mut() {
                    inst.metrics.indirect_applies += 1;
                }
                let callee = self.take_reg_at(base, *function)?;
                let arg = self.take_reg_at(base, *argument)?;
                self.apply_reg(callee, arg, End::Store(*dst), false)?;
            }
            Instr::TailApply {
                dst,
                function,
                argument,
            } => {
                if let Some(inst) = self.instrumentation.as_deref_mut() {
                    inst.metrics.indirect_applies += 1;
                }
                let callee = self.take_reg_at(base, *function)?;
                let arg = self.take_reg_at(base, *argument)?;
                self.apply_reg(callee, arg, End::Store(*dst), true)?;
            }
            Instr::Return { value } => {
                let reg = self.take_reg_at(base, *value)?;
                self.return_reg(reg)?;
            }
            Instr::ReturnUnit => self.return_reg(FlatVal::UNIT)?,
            Instr::Global { dst, global } => self.load_global(*global, *dst)?,
            Instr::MatchFlag {
                dst,
                object,
                pattern,
            } => {
                let matched = self.eval_match_flag(*object, pattern, code, pc)?;
                self.store_raw_at(base, *dst, FlatVal::from_bool(matched));
            }
            Instr::MatchBranch {
                object,
                pattern,
                then_pc,
                else_pc,
            } => {
                let matched = self.eval_match_flag(*object, pattern, code, pc)?;
                self.frame_mut().pc = if matched { *then_pc } else { *else_pc };
            }
            Instr::SwitchTag(op) => {
                let next_pc = self.exec_switch_tag_at(base, code, pc, op)?;
                self.frame_mut().pc = next_pc;
            }
            Instr::UnpackOwned {
                object,
                reuse_dst,
                dsts,
                hit_pc,
            } => {
                let next_pc =
                    self.exec_unpack_owned_at(base, pc, *object, *reuse_dst, dsts, *hit_pc)?;
                self.frame_mut().pc = next_pc;
            }
            Instr::LoadPool {
                dst,
                pool_id,
                hit_pc,
            } => self.exec_load_pool(*dst, *pool_id, *hit_pc)?,
            Instr::ClosureSpec(op) => self.exec_closure_spec(
                op.dst,
                op.base_code,
                op.spec_code,
                &op.captures,
                &op.guard_globals,
                &op.kept_captures,
                &op.hoisted,
                op.hit_pc,
            )?,
            Instr::Method {
                dst,
                dictionary,
                field,
            } => self.exec_method(*dst, *dictionary, *field)?,
            Instr::Primitive {
                dst,
                kind: Intrinsic::Debug(DebugIntrinsic::Echo),
                args,
            } => self.exec_echo(*dst, args)?,
            Instr::Primitive { dst, kind, args } => self.exec_primitive(*dst, *kind, args)?,
            Instr::Loop {
                dst,
                id,
                code: loop_code,
                args,
            } => self.enter_loop(*dst, *id, *loop_code, args)?,
            Instr::LoopExit { id, value } => self.exit_loop(*id, *value)?,
            Instr::PerformScalar { dst, op_id, arg } => {
                let span = self.image.span(code, pc);
                self.exec_perform_scalar(*dst, *op_id, *arg, span)?;
            }
            Instr::PerformUnitMemo { dst, op_id, unit } => {
                let span = self.image.span(code, pc);
                self.exec_perform_unit_memo(*dst, *op_id, *unit, span)?;
            }
            Instr::Await { dst, task } => {
                let task_reg = self.take_reg_at(base, *task)?;
                self.await_task_reg(task_reg, End::Store(*dst))?;
            }
            other => self.step_cold(code, pc, other)?,
        }
        Ok(())
    }
}
