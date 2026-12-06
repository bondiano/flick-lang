//! Data, record, pattern, closure, dictionary, and mutable cell instruction
//! execution for tier 1, split from `machine_ops.rs` to stay well within 20 KB.

use std::collections::BTreeSet;
use std::mem;

use crate::stdlib::{self, FuelCounter};
use crate::tier0::{Data, Error, Value, VarHandle, patterns};

use super::machine::{Machine, RegVal};
use super::opcode::Instr;

impl Machine<'_, '_> {
    #[allow(clippy::too_many_lines)]
    pub(super) fn step_data_instr(&mut self, instr: &Instr) -> Option<Result<(), Error>> {
        let res = match instr {
            Instr::Construct {
                dst,
                tag,
                fields,
                dicts,
                rep,
                layout,
            } => (|| {
                self.stage_slots(fields)?;
                self.stage_slots(dicts)?;
                let mut fields_owned = mem::take(&mut self.scratch);
                let dicts_owned = fields_owned.split_off(fields.len());
                let val = self.heap.construct_with_rep_and_layout(
                    &self.image.tags[*tag],
                    fields_owned,
                    dicts_owned,
                    *rep,
                    layout.clone(),
                )?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::DropReuse { dst, object } => (|| {
                self.stage_slots(&[*object])?;
                let candidate = self.scratch.pop().expect("drop_reuse candidate");
                let token = self.heap.drop_reuse(candidate)?;
                self.store_raw(*dst, RegVal::Value(token));
                Ok(())
            })(),
            Instr::Reuse {
                dst,
                object,
                tag,
                fields,
                dicts,
                layout,
            } => (|| {
                self.stage_slots(&[*object])?;
                self.stage_slots(fields)?;
                self.stage_slots(dicts)?;
                let candidate = self.scratch.remove(0);
                let mut fields_owned = mem::take(&mut self.scratch);
                let dicts_owned = fields_owned.split_off(fields.len());
                let val = self.heap.reuse_with_dicts_and_layout(
                    candidate,
                    &self.image.tags[*tag],
                    fields_owned,
                    dicts_owned,
                    layout.clone(),
                )?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::ReuseRecord {
                dst,
                object,
                fields,
            } => (|| {
                self.stage_slots(&[*object])?;
                for (_, slot) in fields {
                    let val = self.take_value(*slot)?;
                    self.scratch.push(val);
                }
                let candidate = self.scratch.remove(0);
                let fields_owned = fields
                    .iter()
                    .map(|(name, _)| name.clone())
                    .zip(mem::take(&mut self.scratch))
                    .collect();
                let val = self.heap.reuse_record(candidate, fields_owned)?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::BoxAggregate { dst, value, layout } => (|| {
                self.stage_slots(&[*value])?;
                let agg = self.scratch.pop().expect("aggregate");
                let boxed = self.heap.box_aggregate(agg, layout.clone())?;
                self.store_reg(*dst, RegVal::Value(boxed))
            })(),
            Instr::UnboxBorrow { dst, object } => (|| {
                let receiver = self.peek_value(*object)?.representation();
                let val = self.heap.unbox_borrow(&receiver)?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::UnboxConsume { dst, object } => (|| {
                self.stage_slots(&[*object])?;
                let boxed = self.scratch.pop().expect("boxed aggregate");
                let val = self.heap.unbox_consume(boxed)?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::Project { dst, object, field } => (|| {
                let receiver = self.peek_value(*object)?.representation();
                let val = self.heap.project(&receiver, *field)?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::ProjectOwned { dst, object, field } => (|| {
                self.stage_slots(&[*object])?;
                let val = self.heap.project(&self.scratch[0], *field)?;
                self.finish_primitive(*dst, val)
            })(),
            Instr::Record { dst, fields } => (|| {
                let mut labels = BTreeSet::new();
                for (name, _) in fields {
                    if !labels.insert(name) {
                        return Err(Error::DuplicateField(name.clone()));
                    }
                }
                for (_, slot) in fields {
                    let val = self.take_value(*slot)?;
                    self.scratch.push(val);
                }
                let fields_owned = fields
                    .iter()
                    .map(|(name, _)| name.clone())
                    .zip(mem::take(&mut self.scratch))
                    .collect();
                let val = self.heap.record(fields_owned)?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::Field {
                site,
                dst,
                object,
                field,
            } => (|| {
                let receiver = self.peek_value(*object)?.representation();
                let val = self.read_record_field(&receiver, field, Some(*site))?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::FieldSlot {
                dst,
                object,
                field,
                slot,
            } => (|| {
                let value = self.read_record_slot(*object, field, *slot)?;
                self.store_reg(*dst, RegVal::Value(value))
            })(),
            Instr::Update {
                dst,
                object,
                labels,
                values,
            } => (|| {
                self.stage_slots(&[*object])?;
                self.stage_slots(values)?;
                let val =
                    patterns::update_labels(self.heap, &mut self.scratch, labels, &mut self.fuel)?;
                self.finish_primitive(*dst, val)
            })(),
            Instr::Match {
                dst,
                object,
                pattern,
            } => (|| {
                let receiver = self.peek_value(*object)?.representation();
                let val = patterns::execute(
                    self.heap,
                    &receiver,
                    pattern,
                    &mut self.fuel,
                    &mut self.scratch,
                )?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::MatchFlag {
                dst,
                object,
                pattern,
            } => (|| {
                let matched = self.eval_match_flag(*object, pattern)?;
                self.store_raw(*dst, RegVal::Value(Value::Bool(matched)));
                Ok(())
            })(),
            Instr::MatchBranch {
                object,
                pattern,
                then_pc,
                else_pc,
            } => (|| {
                let matched = self.eval_match_flag(*object, pattern)?;
                self.frame_mut().pc = if matched { *then_pc } else { *else_pc };
                Ok(())
            })(),
            Instr::Closure {
                dst,
                code,
                captures,
            } => self.exec_base_closure(*dst, *code, captures),
            Instr::ClosureSpec {
                dst,
                base_code,
                spec_code,
                captures,
                guard_globals,
                kept_captures,
                hoisted,
                hit_pc,
            } => self.exec_closure_spec(
                *dst,
                *base_code,
                *spec_code,
                captures,
                guard_globals,
                kept_captures,
                hoisted,
                *hit_pc,
            ),
            Instr::Task {
                dst,
                code,
                captures,
            } => self.exec_task(*dst, *code, captures),
            Instr::Dictionary { dst, entries } => self.exec_dictionary(*dst, entries),
            Instr::Method {
                dst,
                dictionary,
                field,
            } => self.exec_method(*dst, *dictionary, *field),
            Instr::Structure {
                dst,
                object,
                expected,
            } => self.exec_structure(*dst, *object, *expected),
            Instr::LoadPool {
                dst,
                pool_id,
                hit_pc,
            } => self.exec_load_pool(*dst, *pool_id, *hit_pc),
            Instr::Move { dst, src } => (|| {
                let reg = self.take_reg(*src)?;
                self.store_reg(*dst, reg)
            })(),
            Instr::UnpackOwned {
                object,
                reuse_dst,
                dsts,
                hit_pc,
            } => self.exec_unpack_owned(*object, *reuse_dst, dsts, *hit_pc),
            Instr::VarMake { dst, src } => (|| {
                self.stage_slots(&[*src])?;
                let contents = self.scratch.pop().expect("var init");
                let root = self.heap.allocate(Data::Var {
                    execution: self.execution,
                    contents: Some(contents),
                });
                let id = root.object_id().expect("var object id");
                self.frame_mut().vars.push(root);
                self.store_raw(
                    *dst,
                    RegVal::Value(Value::Var(VarHandle {
                        id,
                        execution: self.execution,
                    })),
                );
                Ok(())
            })(),
            Instr::VarGet { dst, var } => (|| {
                self.stage_slots(&[*var])?;
                let Value::Var(handle) = &self.scratch[0] else {
                    return Err(Error::ExpectedVar);
                };
                let current = self
                    .heap
                    .var_contents(self.execution, handle)?
                    .representation();
                let val = self.heap.dup(&current)?;
                self.finish_primitive(*dst, val)
            })(),
            Instr::VarSet { dst, var, value } => (|| {
                self.stage_slots(&[*var, *value])?;
                let handle = Self::expect_var(&self.scratch[0])?;
                let replacement = self.scratch.pop().expect("var replacement");
                let old = mem::replace(
                    self.heap.var_contents_mut(self.execution, &handle)?,
                    replacement,
                );
                self.scratch.push(old);
                self.finish_primitive(*dst, Value::Unit)
            })(),
            Instr::ReadCell { dst, var } => (|| {
                let handle = Self::expect_var(self.peek_value(*var)?)?;
                let current = self
                    .heap
                    .var_contents(self.execution, &handle)?
                    .representation();
                let val = self.heap.dup(&current)?;
                self.store_reg(*dst, RegVal::Value(val))
            })(),
            Instr::WriteCell { var, value } => (|| {
                self.stage_slots(&[*var, *value])?;
                let handle = Self::expect_var(&self.scratch[0])?;
                let replacement = self.scratch.pop().expect("cell replacement");
                let old = mem::replace(
                    self.heap.var_contents_mut(self.execution, &handle)?,
                    replacement,
                );
                self.scratch.push(old);
                self.release_operands()
            })(),
            Instr::UpdateCell { var, op, right } => (|| {
                let handle = Self::expect_var(self.peek_value(*var)?)?;
                let left_rep = self
                    .heap
                    .var_contents(self.execution, &handle)?
                    .representation();
                let left_val = self.heap.dup(&left_rep)?;
                self.scratch.push(left_val);
                let right_val = self.read_source(*right)?;
                self.scratch.push(right_val);
                let _ = self.take_reg(*var)?;
                let result = stdlib::eval_binary(
                    self.heap,
                    *op,
                    &self.scratch[0],
                    &self.scratch[1],
                    &mut FuelCounter(&mut self.fuel),
                )?;
                let old =
                    mem::replace(self.heap.var_contents_mut(self.execution, &handle)?, result);
                self.scratch.push(old);
                self.release_operands()
            })(),
            _ => return None,
        };
        Some(res)
    }
}
