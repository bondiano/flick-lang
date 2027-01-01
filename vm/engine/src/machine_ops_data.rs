//! Data, cell, and primitive instruction execution helpers for the Engine.

use std::cmp::Ordering;
use std::mem;
use std::sync::Arc;

use flick_core::ir::BinOp;
use flick_core::ir::memory::{CellLayout, Intrinsic, ValueRep};
use flick_core::numeric::{Num, int_arith};

use flick_vm_core::Error;
use flick_vm_core::flat::c_struct::CLayout;
use flick_vm_core::flat::{
    FlatVal, OBJ_VAR_CELL, TAG_ORDERING_EQ, TAG_ORDERING_GT, TAG_ORDERING_LT, intern_tag,
    word0_kind, word1_aux_id,
};
use flick_vm_core::record_shapes::RecordShapeConfig;
use flick_vm_stdlib::{self as stdlib, FuelCounter};

use super::flat_cold_boundary::flat_eval_cold_to_val;
use super::machine::{End, Machine};
use super::opcode::{Instr, ValueSource};

impl Machine<'_, '_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "hot constructor execution receiving decoded opcode fields and site (code, pc)"
    )]
    pub(super) fn exec_construct(
        &mut self,
        dst: usize,
        tag: usize,
        fields: &[usize],
        dicts: &[usize],
        rep: ValueRep,
        layout: Option<&CellLayout>,
        code: usize,
        pc: usize,
    ) -> Result<(), Error> {
        self.stage_slots(fields)?;
        self.stage_slots(dicts)?;
        if let Some(layout) = self.c_layout(rep) {
            let values = mem::take(&mut self.scratch);
            let val = self.heap.construct_c_struct(&layout, values)?;
            return self.store_value(dst, val);
        }
        let tag_id = self
            .flat_tables()
            .tag_ids
            .get(tag)
            .copied()
            .unwrap_or_else(|| intern_tag(&self.image.tags[tag]));
        if dicts.is_empty()
            && layout.is_none()
            && let Some(val) = self.try_alloc_scratch_construct(code, pc, tag_id, fields.len())
        {
            return self.store_value(dst, val);
        }
        // the failure path releases the staged values
        let val = self.heap.construct_with_rep_and_layout(
            tag_id,
            &self.scratch,
            fields.len(),
            rep,
            layout,
        )?;
        self.scratch.clear();
        self.store_value(dst, val)
    }

    pub(super) fn exec_reuse(
        &mut self,
        dst: usize,
        object: usize,
        tag: usize,
        fields: &[usize],
        dicts: &[usize],
        layout: Option<&CellLayout>,
    ) -> Result<(), Error> {
        self.stage_slots(&[object])?;
        self.stage_slots(fields)?;
        self.stage_slots(dicts)?;
        let candidate = self.scratch.remove(0);
        let tag_id = self
            .flat_tables()
            .tag_ids
            .get(tag)
            .copied()
            .unwrap_or_else(|| intern_tag(&self.image.tags[tag]));
        let val = self.heap.reuse_with_dicts_and_layout(
            candidate,
            tag_id,
            &mut self.scratch,
            fields.len(),
            layout,
        )?;
        self.store_value(dst, val)
    }

    /// The layout of a C struct rep.
    pub(super) fn c_layout(&self, rep: ValueRep) -> Option<Arc<CLayout>> {
        self.flat_tables()
            .c_layouts
            .get(rep.c_struct()? as usize)
            .cloned()
    }

    pub(super) fn exec_record(
        &mut self,
        dst: usize,
        fields: &[(String, usize)],
        rep: ValueRep,
        code: usize,
        pc: usize,
    ) -> Result<(), Error> {
        if let Some(layout) = self.c_layout(rep) {
            // validation keeps the fields in the layout's canonical order
            let slots: Vec<usize> = fields.iter().map(|&(_, slot)| slot).collect();
            self.stage_slots(&slots)?;
            let values = mem::take(&mut self.scratch);
            let val = self.heap.construct_c_struct(&layout, values)?;
            return self.store_value(dst, val);
        }
        let aux = self.flat_tables().fn_aux[code][pc] as usize;
        if let Some(dup_name) = &self.flat_tables().records[aux].duplicate {
            return Err(Error::DuplicateField(dup_name.clone()));
        }
        for (_, slot) in fields {
            let val = self.take_value(*slot)?;
            self.scratch.push(val);
        }
        let spec = &self.flat_tables().records[aux];
        let raw_shape = spec.raw_shape;
        let shape = spec.shape;
        let len = fields.len();
        let val = if self.heap.record_shape_config() == RecordShapeConfig::Named {
            if len <= 16 {
                let mut raw_buf = [FlatVal::UNINIT; 16];
                raw_buf[..len].copy_from_slice(&self.scratch[..len]);
                self.scratch.clear();
                self.alloc_record_or_scratch(code, pc, raw_shape, &raw_buf[..len])
            } else {
                let vals = mem::take(&mut self.scratch);
                self.alloc_record_or_scratch(code, pc, raw_shape, &vals)
            }
        } else if len <= 16 {
            let mut buf = [FlatVal::UNINIT; 16];
            for (dst_slot, &src_idx) in spec.canon_perm.iter().enumerate() {
                buf[dst_slot] = self.scratch[src_idx];
            }
            self.scratch.clear();
            self.alloc_record_or_scratch(code, pc, shape, &buf[..len])
        } else {
            let sorted: Vec<FlatVal> = spec
                .canon_perm
                .iter()
                .map(|&idx| self.scratch[idx])
                .collect();
            self.scratch.clear();
            self.alloc_record_or_scratch(code, pc, shape, &sorted)
        };
        self.store_value(dst, val)
    }

    #[inline]
    pub(super) fn exec_read_cell_at(
        &mut self,
        base: usize,
        dst: usize,
        var: usize,
    ) -> Result<(), Error> {
        let handle = self.peek_var_at(base, var)?;
        let val = self.heap.var_get(handle, self.execution)?;
        self.store_reg_at(base, dst, val)
    }

    #[inline]
    pub(super) fn exec_write_cell_at(
        &mut self,
        base: usize,
        var: usize,
        value: usize,
    ) -> Result<(), Error> {
        let var_val = self.take_value_at(base, var)?;
        let replacement = match self.take_value_at(base, value) {
            Ok(val) => val,
            Err(err) => {
                self.scratch.push(var_val);
                return Err(err);
            }
        };
        if let Err(err) = self.heap.var_set(var_val, self.execution, replacement) {
            self.scratch.push(var_val);
            return Err(err);
        }
        self.heap.drop_val(var_val)
    }

    #[inline]
    pub(super) fn exec_update_cell_at(
        &mut self,
        base: usize,
        var: usize,
        op: BinOp,
        right: ValueSource,
    ) -> Result<(), Error> {
        let handle = self.peek_var_at(base, var)?;
        if let BinOp::Arith(arith, Num::Int) = op
            && let Ok(ptr) = self.heap.check_ptr(handle)
            && word0_kind(self.heap.word0(ptr)) == OBJ_VAR_CELL
            && word1_aux_id(self.heap.word1(ptr)) as usize == self.execution
            && let Some(a) = self.heap.slot(ptr, 0).as_int()
        {
            let right_val = self.read_source_at(base, right)?;
            if let Some(b) = right_val.as_int() {
                let var_owned = self.take_reg_at(base, var)?;
                self.heap.var_set(
                    var_owned,
                    self.execution,
                    FlatVal::from_int(int_arith(arith, a, b)),
                )?;
                return self.heap.drop_val(var_owned);
            }
            return self.exec_update_cell_slow(
                base,
                var,
                handle,
                op,
                FlatVal::from_int(a),
                right_val,
            );
        }
        if op == BinOp::ListConcat {
            let right_val = self.read_source_at(base, right)?;
            let var_owned = match self.take_reg_at(base, var) {
                Ok(v) => v,
                Err(err) => {
                    self.scratch.push(right_val);
                    return Err(err);
                }
            };
            let left_val = match self.heap.var_take_for_update(var_owned, self.execution) {
                Ok(v) => v,
                Err(err) => {
                    self.scratch.push(right_val);
                    self.scratch.push(var_owned);
                    return Err(err);
                }
            };
            let result = match self.heap.list_concat_owned(left_val, right_val) {
                Ok(r) => r,
                Err(err) => {
                    self.scratch.push(var_owned);
                    return Err(err);
                }
            };
            if let Err(err) = self.heap.var_set(var_owned, self.execution, result) {
                self.scratch.push(var_owned);
                return Err(err);
            }
            return self.heap.drop_val(var_owned);
        }
        let left_val = self.heap.var_get(handle, self.execution)?;
        let right_val = match self.read_source_at(base, right) {
            Ok(val) => val,
            Err(err) => {
                self.scratch.push(left_val);
                return Err(err);
            }
        };
        self.exec_update_cell_slow(base, var, handle, op, left_val, right_val)
    }

    #[inline(never)]
    fn exec_update_cell_slow(
        &mut self,
        base: usize,
        var: usize,
        handle: FlatVal,
        op: BinOp,
        left_val: FlatVal,
        right_val: FlatVal,
    ) -> Result<(), Error> {
        self.scratch.push(left_val);
        self.scratch.push(right_val);
        let var_owned = self.take_reg_at(base, var)?;
        self.scratch.push(var_owned);
        let fuel = &mut self.fuel;
        let result = if op == BinOp::ListConcat {
            self.heap.list_concat_owned(left_val, right_val)?
        } else {
            flat_eval_cold_to_val(self.heap, &self.scratch[..2], |cold, args| {
                stdlib::eval_binary(cold, op, &args[0], &args[1], &mut FuelCounter(fuel))
            })?
        };
        self.heap.var_set(handle, self.execution, result)?;
        self.release_operands()
    }

    #[inline(never)]
    pub(super) fn exec_neg_slow(
        &mut self,
        dst: usize,
        num: Num,
        val: FlatVal,
    ) -> Result<(), Error> {
        self.scratch.push(val);
        let fuel = &mut self.fuel;
        let res = flat_eval_cold_to_val(self.heap, &self.scratch[..1], |cold, args| {
            stdlib::eval_neg(cold, num, &args[0], &mut FuelCounter(fuel))
        })?;
        self.finish_primitive(dst, res)
    }

    #[inline]
    pub(super) fn exec_primitive(
        &mut self,
        dst: usize,
        kind: Intrinsic,
        args: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(args)?;
        let fuel = &mut self.fuel;
        let res = match kind {
            Intrinsic::Hamt(hamt_op) => {
                super::flat_hamt::eval_hamt_flat(self.heap, hamt_op, &self.scratch, fuel)?
            }
            Intrinsic::Queue(queue_op) => {
                super::flat_queue::eval_queue_flat(self.heap, queue_op, &self.scratch, fuel)?
            }
            _ => {
                let bytes = match kind {
                    Intrinsic::Bytes(op) => {
                        super::flat_scalar::try_eval_bytes_flat(self.heap, op, &self.scratch, fuel)
                    }
                    _ => None,
                };
                if let Some(res) = bytes
                    .or_else(|| {
                        super::flat_list::try_eval_list_flat(self.heap, kind, &self.scratch, fuel)
                    })
                    .or_else(|| {
                        super::flat_string::try_eval_string_flat(
                            self.heap,
                            kind,
                            &self.scratch,
                            fuel,
                        )
                    })
                {
                    res?
                } else {
                    flat_eval_cold_to_val(self.heap, &self.scratch, |cold, cold_args| {
                        stdlib::eval_primitive(cold, kind, cold_args, &mut FuelCounter(fuel))
                    })?
                }
            }
        };
        self.finish_primitive(dst, res)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    pub(super) fn exec_list_get_branch(
        &mut self,
        base: usize,
        dst: Option<usize>,
        index: usize,
        list: usize,
        some_pc: usize,
        none_pc: usize,
    ) -> Result<usize, Error> {
        let idx_val = self.take_reg_at(base, index)?;
        let list_val = match self.take_reg_at(base, list) {
            Ok(val) => val,
            Err(err) => {
                self.scratch.push(idx_val);
                return Err(err);
            }
        };
        let found =
            match super::flat_list::list_get_elem(self.heap, idx_val, list_val, dst.is_some()) {
                Ok(found) => found,
                Err(err) => {
                    self.scratch.push(idx_val);
                    self.scratch.push(list_val);
                    return Err(err);
                }
            };
        let kept = match &mut self.frames.last_mut().expect("running frame").end {
            End::ListCb { state, .. } => state.keep_list_capture(self.heap, list_val),
            _ => false,
        };
        if !kept && let Err(err) = self.heap.drop_val(list_val) {
            if let Some(val) = found
                && dst.is_some()
            {
                self.scratch.push(val);
            }
            return Err(err);
        }
        match (found, dst) {
            (Some(val), Some(d)) => {
                self.store_reg_at(base, d, val)?;
                Ok(some_pc)
            }
            (Some(_), None) => Ok(some_pc),
            (None, _) => Ok(none_pc),
        }
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    #[cfg_attr(target_arch = "wasm32", inline(never))]
    #[expect(
        clippy::too_many_arguments,
        reason = "hot fused string-read branch takes decoded opcode fields directly"
    )]
    pub(super) fn exec_string_char_code_at_branch(
        &mut self,
        base: usize,
        kind: super::opcode::StringReadKind,
        dst: Option<usize>,
        index: usize,
        string: usize,
        some_pc: usize,
        none_pc: usize,
    ) -> Result<usize, Error> {
        let idx_val = self.take_reg_at(base, index)?;
        let str_val = match self.take_reg_at(base, string) {
            Ok(val) => val,
            Err(err) => {
                self.scratch.push(idx_val);
                return Err(err);
            }
        };
        let found = match super::flat_string::string_read_raw(
            self.heap,
            kind,
            dst.is_some(),
            idx_val,
            str_val,
        ) {
            Ok(found) => found,
            Err(err) => {
                self.scratch.push(idx_val);
                self.scratch.push(str_val);
                return Err(err);
            }
        };
        self.heap.drop_val(str_val)?;
        match (found, dst) {
            (Some(raw), Some(d)) => {
                let val = match kind {
                    super::opcode::StringReadKind::CharCodeAt
                    | super::opcode::StringReadKind::CodePointAt => FlatVal::from_int(raw),
                    super::opcode::StringReadKind::CharAt | super::opcode::StringReadKind::At => {
                        let unit = u16::try_from(raw).expect("UTF-16 code unit fits u16");
                        self.heap.alloc_utf16_unit(unit)?
                    }
                };
                self.store_reg_at(base, d, val)?;
                Ok(some_pc)
            }
            (Some(_), None) => Ok(some_pc),
            (None, _) => Ok(none_pc),
        }
    }

    pub(super) fn exec_fused_branch(&mut self, base: usize, instr: &Instr) -> Result<usize, Error> {
        match instr {
            Instr::ListGetBranch {
                dst,
                index,
                list,
                some_pc,
                none_pc,
            } => self.exec_list_get_branch(base, *dst, *index, *list, *some_pc, *none_pc),
            Instr::StringCharCodeAtBranch {
                kind,
                dst,
                index,
                string,
                some_pc,
                none_pc,
            } => self.exec_string_char_code_at_branch(
                base, *kind, *dst, *index, *string, *some_pc, *none_pc,
            ),
            Instr::SeqNextBranch {
                dst,
                iterator,
                some_pc,
                none_pc,
                fallback_pc,
            } => self.exec_seq_next_branch(base, *dst, *iterator, *some_pc, *none_pc, *fallback_pc),
            Instr::HamtGetBranch {
                dst,
                key,
                map,
                some_pc,
                none_pc,
                fallback_pc,
            } => self.exec_hamt_get_branch(
                base,
                *dst,
                *key,
                *map,
                *some_pc,
                *none_pc,
                *fallback_pc,
                None,
            ),
            _ => unreachable!("non-fused branch instruction"),
        }
    }

    #[cfg_attr(target_arch = "wasm32", inline(never))]
    pub(super) fn exec_compare_ord_branch(
        &mut self,
        base: usize,
        left: usize,
        right: usize,
        lt_pc: usize,
        eq_pc: usize,
        gt_pc: usize,
    ) -> Result<usize, Error> {
        let a = self.take_reg_at(base, left)?;
        let b = match self.take_reg_at(base, right) {
            Ok(v) => v,
            Err(err) => {
                self.scratch.push(a);
                return Err(err);
            }
        };
        if let (Some(x), Some(y)) = (a.as_int(), b.as_int()) {
            self.fuel = self.fuel.checked_sub(1).ok_or(Error::OutOfFuel)?;
            return Ok(match x.cmp(&y) {
                Ordering::Less => lt_pc,
                Ordering::Equal => eq_pc,
                Ordering::Greater => gt_pc,
            });
        }
        if let (Ok(sa), Ok(sb)) = (self.heap.string_slice(a), self.heap.string_slice(b)) {
            let cost = 1u64.saturating_add((sa.len().saturating_add(sb.len())) as u64);
            let ord = if sa.is_ascii() && sb.is_ascii() {
                sa.as_bytes().cmp(sb.as_bytes())
            } else {
                sa.encode_utf16().cmp(sb.encode_utf16())
            };
            let _ = self.heap.drop_val(a);
            let _ = self.heap.drop_val(b);
            self.fuel = self.fuel.checked_sub(cost).ok_or(Error::OutOfFuel)?;
            return Ok(match ord {
                Ordering::Less => lt_pc,
                Ordering::Equal => eq_pc,
                Ordering::Greater => gt_pc,
            });
        }
        let fuel = &mut self.fuel;
        let args = [a, b];
        let res = flat_eval_cold_to_val(self.heap, &args, |cold, cold_args| {
            stdlib::eval_primitive(
                cold,
                Intrinsic::PrimitiveCompare,
                cold_args,
                &mut FuelCounter(fuel),
            )
        });
        let _ = self.heap.drop_val(a);
        let _ = self.heap.drop_val(b);
        let ord_val = res?;
        let tag = self.heap.tagged_info(ord_val).map(|(t, _, _)| t);
        let _ = self.heap.drop_val(ord_val);
        let tag = tag?;
        if tag == TAG_ORDERING_LT {
            Ok(lt_pc)
        } else if tag == TAG_ORDERING_EQ {
            Ok(eq_pc)
        } else if tag == TAG_ORDERING_GT {
            Ok(gt_pc)
        } else {
            Err(Error::PatternKind("Prelude.Ordering"))
        }
    }
}

#[cfg(test)]
#[path = "machine_c_struct_tests.rs"]
mod c_struct_tests;
