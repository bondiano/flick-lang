//! Single-level flat instruction dispatch for the Engine.
//!
//! Replaces the previous four-stage `step_at -> step_instr -> step_data_instr
//! -> step_control` cascade with a single flat `match` over hot/medium opcodes
//! and a single `#[cold] #[inline(never)]` fallback ([`Machine::step_cold`]).

use flick_core::ir::memory::{DebugIntrinsic, Intrinsic};
use flick_core::numeric::Num;

use crate::reference::{Error, Value};

use super::machine::{End, Machine, RegVal};
use super::opcode::{Instr, ValueSource};

impl Machine<'_, '_> {
    /// Executes one straight-line batchable instruction using the caller's
    /// cached frame register `base`.
    ///
    /// Callers must only pass instructions satisfying
    /// [`super::block_table::is_straight_line_batchable`].
    #[inline]
    #[expect(
        clippy::too_many_lines,
        reason = "flat straight-line batch dispatch over hot Engine opcodes"
    )]
    pub(super) fn exec_batch_instr(&mut self, base: usize, instr: &Instr) -> Result<(), Error> {
        match instr {
            Instr::Literal { dst, value } => {
                self.store_raw_at(base, *dst, RegVal::Value(value.to_value()));
            }
            Instr::Move { dst, src } => {
                let reg = self.take_reg_at(base, *src)?;
                self.store_reg_at(base, *dst, reg)?;
            }
            Instr::Dup { src, dst } => {
                let reg = self.peek_reg_at(base, *src)?;
                let dup = match reg {
                    RegVal::StaticClosure(code) => RegVal::StaticClosure(*code),
                    RegVal::Value(val) => match val {
                        Value::Object(_) | Value::Aggregate { .. } | Value::ReuseNull => {
                            let rep = val.representation();
                            RegVal::Value(self.heap.dup(&rep)?)
                        }
                        scalar => RegVal::Value(scalar.representation()),
                    },
                };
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
                let val = self.eval_compute_at(
                    base,
                    *op,
                    ValueSource::Slot(*left),
                    ValueSource::Slot(*right),
                )?;
                self.store_reg_at(base, *dst, RegVal::Value(val))?;
            }
            Instr::Compute {
                dst,
                op,
                left,
                right,
            } => {
                let val = self.eval_compute_at(base, *op, *left, *right)?;
                self.store_reg_at(base, *dst, RegVal::Value(val))?;
            }
            Instr::Not { dst, src } => {
                let val = self.take_value_at(base, *src)?;
                let Value::Bool(b) = val else {
                    self.scratch.push(val);
                    return Err(Error::ExpectedBoolean);
                };
                self.store_raw_at(base, *dst, RegVal::Value(Value::Bool(!b)));
            }
            Instr::Neg { dst, num, src } => {
                let val = self.take_value_at(base, *src)?;
                match (*num, &val) {
                    (Num::Int, Value::Int(v)) => {
                        self.store_raw_at(base, *dst, RegVal::Value(Value::Int(v.wrapping_neg())));
                    }
                    (Num::Float, Value::Float(v)) => {
                        self.store_raw_at(base, *dst, RegVal::Value(Value::Float(-v)));
                    }
                    _ => self.exec_neg_slow(*dst, *num, val)?,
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
                self.exec_construct(*dst, *tag, fields, dicts, *rep, layout.as_deref())?;
            }
            Instr::DropReuse { dst, object } => {
                let candidate = self.take_value_at(base, *object)?;
                let token = self.heap.drop_reuse(candidate)?;
                self.store_raw_at(base, *dst, RegVal::Value(token));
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
                let receiver = self.peek_value_at(base, *object)?.representation();
                let val = self.heap.project(&receiver, *field)?;
                self.store_reg_at(base, *dst, RegVal::Value(val))?;
            }
            Instr::ProjectOwned { dst, object, field } => {
                self.stage_slots(&[*object])?;
                let val = self.heap.project(&self.scratch[0], *field)?;
                self.finish_primitive(*dst, val)?;
            }
            Instr::Record { dst, fields } => self.exec_record(*dst, fields)?,
            Instr::Field {
                site,
                dst,
                object,
                field,
            } => {
                let receiver = self.peek_value_at(base, *object)?.representation();
                let val = self.read_record_field(&receiver, field, Some(*site))?;
                self.store_reg_at(base, *dst, RegVal::Value(val))?;
            }
            Instr::FieldSlot {
                dst,
                object,
                field,
                slot,
            } => {
                let value = self.read_record_slot(*object, field, *slot)?;
                self.store_reg_at(base, *dst, RegVal::Value(value))?;
            }
            Instr::Closure {
                dst,
                code,
                captures,
            } => {
                if captures.is_empty() {
                    self.store_raw_at(base, *dst, RegVal::StaticClosure(*code));
                } else {
                    self.exec_base_closure(*dst, *code, captures)?;
                }
            }
            Instr::ReadCell { dst, var } => self.exec_read_cell_at(base, *dst, *var)?,
            Instr::WriteCell { var, value } => self.exec_write_cell_at(base, *var, *value)?,
            Instr::UpdateCell { var, op, right } => {
                self.exec_update_cell_at(base, *var, *op, *right)?;
            }
            other => self.step_cold(0, 0, other)?,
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
            Instr::Literal { dst, value } => {
                self.store_raw_at(base, *dst, RegVal::Value(value.to_value()));
            }
            Instr::Move { dst, src } => {
                let reg = self.take_reg_at(base, *src)?;
                self.store_reg_at(base, *dst, reg)?;
            }
            Instr::Dup { src, dst } => {
                let reg = self.peek_reg_at(base, *src)?;
                let dup = match reg {
                    RegVal::StaticClosure(fn_code) => RegVal::StaticClosure(*fn_code),
                    RegVal::Value(val) => match val {
                        Value::Object(_) | Value::Aggregate { .. } | Value::ReuseNull => {
                            let rep = val.representation();
                            RegVal::Value(self.heap.dup(&rep)?)
                        }
                        scalar => RegVal::Value(scalar.representation()),
                    },
                };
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
                let val = self.eval_compute_at(
                    base,
                    *op,
                    ValueSource::Slot(*left),
                    ValueSource::Slot(*right),
                )?;
                self.store_reg_at(base, *dst, RegVal::Value(val))?;
            }
            Instr::Compute {
                dst,
                op,
                left,
                right,
            } => {
                let val = self.eval_compute_at(base, *op, *left, *right)?;
                self.store_reg_at(base, *dst, RegVal::Value(val))?;
            }
            Instr::Not { dst, src } => {
                let val = self.take_value_at(base, *src)?;
                let Value::Bool(b) = val else {
                    self.scratch.push(val);
                    return Err(Error::ExpectedBoolean);
                };
                self.store_raw_at(base, *dst, RegVal::Value(Value::Bool(!b)));
            }
            Instr::Neg { dst, num, src } => {
                let val = self.take_value_at(base, *src)?;
                match (*num, &val) {
                    (Num::Int, Value::Int(v)) => {
                        self.store_raw_at(base, *dst, RegVal::Value(Value::Int(v.wrapping_neg())));
                    }
                    (Num::Float, Value::Float(v)) => {
                        self.store_raw_at(base, *dst, RegVal::Value(Value::Float(-v)));
                    }
                    _ => self.exec_neg_slow(*dst, *num, val)?,
                }
            }
            Instr::Jump { target } => {
                self.frame_mut().pc = *target;
            }
            Instr::Branch {
                condition,
                then_pc,
                else_pc,
            } => {
                let val = self.take_value_at(base, *condition)?;
                let Value::Bool(cond) = val else {
                    self.scratch.push(val);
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
                let val = self.eval_compute_at(base, *op, *left, *right)?;
                let Value::Bool(cond) = val else {
                    self.scratch.push(val);
                    return Err(Error::ExpectedBoolean);
                };
                self.frame_mut().pc = if cond { *then_pc } else { *else_pc };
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
            Instr::Apply {
                dst,
                function,
                argument,
            } => {
                let callee = self.take_reg_at(base, *function)?;
                let arg = self.take_reg_at(base, *argument)?;
                self.apply_reg(callee, arg, End::Store(*dst), false)?;
            }
            Instr::TailApply {
                dst,
                function,
                argument,
            } => {
                let callee = self.take_reg_at(base, *function)?;
                let arg = self.take_reg_at(base, *argument)?;
                self.apply_reg(callee, arg, End::Store(*dst), true)?;
            }
            Instr::Return { value } => {
                let reg = self.take_reg_at(base, *value)?;
                self.return_reg(reg)?;
            }
            Instr::ReturnUnit => self.return_reg(RegVal::Value(Value::Unit))?,
            Instr::Global { dst, global } => self.load_global(*global, *dst)?,
            Instr::Construct {
                dst,
                tag,
                fields,
                dicts,
                rep,
                layout,
            } => {
                self.exec_construct(*dst, *tag, fields, dicts, *rep, layout.as_deref())?;
            }
            Instr::DropReuse { dst, object } => {
                let candidate = self.take_value_at(base, *object)?;
                let token = self.heap.drop_reuse(candidate)?;
                self.store_raw_at(base, *dst, RegVal::Value(token));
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
                let receiver = self.peek_value_at(base, *object)?.representation();
                let val = self.heap.project(&receiver, *field)?;
                self.store_reg_at(base, *dst, RegVal::Value(val))?;
            }
            Instr::ProjectOwned { dst, object, field } => {
                self.stage_slots(&[*object])?;
                let val = self.heap.project(&self.scratch[0], *field)?;
                self.finish_primitive(*dst, val)?;
            }
            Instr::Record { dst, fields } => self.exec_record(*dst, fields)?,
            Instr::Field {
                site,
                dst,
                object,
                field,
            } => {
                let receiver = self.peek_value_at(base, *object)?.representation();
                let val = self.read_record_field(&receiver, field, Some(*site))?;
                self.store_reg_at(base, *dst, RegVal::Value(val))?;
            }
            Instr::FieldSlot {
                dst,
                object,
                field,
                slot,
            } => {
                let value = self.read_record_slot(*object, field, *slot)?;
                self.store_reg_at(base, *dst, RegVal::Value(value))?;
            }
            Instr::Closure {
                dst,
                code: fn_code,
                captures,
            } => {
                if captures.is_empty() {
                    self.store_raw_at(base, *dst, RegVal::StaticClosure(*fn_code));
                } else {
                    self.exec_base_closure(*dst, *fn_code, captures)?;
                }
            }
            Instr::ReadCell { dst, var } => self.exec_read_cell_at(base, *dst, *var)?,
            Instr::WriteCell { var, value } => self.exec_write_cell_at(base, *var, *value)?,
            Instr::UpdateCell { var, op, right } => {
                self.exec_update_cell_at(base, *var, *op, *right)?;
            }
            Instr::MatchFlag {
                dst,
                object,
                pattern,
            } => {
                let matched = self.eval_match_flag(*object, pattern)?;
                self.store_raw_at(base, *dst, RegVal::Value(Value::Bool(matched)));
            }
            Instr::MatchBranch {
                object,
                pattern,
                then_pc,
                else_pc,
            } => {
                let matched = self.eval_match_flag(*object, pattern)?;
                self.frame_mut().pc = if matched { *then_pc } else { *else_pc };
            }
            Instr::UnpackOwned {
                object,
                reuse_dst,
                dsts,
                hit_pc,
            } => self.exec_unpack_owned(*object, *reuse_dst, dsts, *hit_pc)?,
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
