//! Data, cell, and primitive instruction execution helpers for the Engine.

use std::collections::BTreeSet;
use std::mem;

use flick_core::ir::BinOp;
use flick_core::ir::memory::{CellLayout, Intrinsic, ValueRep};
use flick_core::numeric::{Num, int_arith};

use flick_vm_core::{Error, Value, VarHandle};
use flick_vm_stdlib::{self as stdlib, FuelCounter};

use super::machine::{Machine, RegVal};
use super::opcode::ValueSource;

impl Machine<'_, '_> {
    pub(super) fn exec_construct(
        &mut self,
        dst: usize,
        tag: usize,
        fields: &[usize],
        dicts: &[usize],
        rep: ValueRep,
        layout: Option<&CellLayout>,
    ) -> Result<(), Error> {
        self.stage_slots(fields)?;
        self.stage_slots(dicts)?;
        let mut fields_owned = mem::take(&mut self.scratch);
        let dicts_owned = fields_owned.split_off(fields.len());
        let val = self.heap.construct_with_rep_and_layout(
            &self.image.tags[tag],
            fields_owned,
            dicts_owned,
            rep,
            layout.cloned(),
        )?;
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
        let mut fields_owned = mem::take(&mut self.scratch);
        let dicts_owned = fields_owned.split_off(fields.len());
        let val = self.heap.reuse_with_dicts_and_layout(
            candidate,
            &self.image.tags[tag],
            fields_owned,
            dicts_owned,
            layout.cloned(),
        )?;
        self.store_value(dst, val)
    }

    pub(super) fn exec_record(
        &mut self,
        dst: usize,
        fields: &[(String, usize)],
    ) -> Result<(), Error> {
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
        let current = self.heap.var_contents(self.execution, &handle)?;
        let val = if matches!(
            current,
            Value::Object(_) | Value::Aggregate { .. } | Value::ReuseNull
        ) {
            let rep = current.representation();
            self.heap.dup(&rep)?
        } else {
            current.representation()
        };
        self.store_reg_at(base, dst, RegVal::from_value(val))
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
                if matches!(var_val, Value::Object(_) | Value::Aggregate { .. }) {
                    self.scratch.push(var_val);
                }
                return Err(err);
            }
        };
        let handle = match Self::expect_var(&var_val) {
            Ok(h) => h,
            Err(err) => {
                self.scratch.push(var_val);
                self.scratch.push(replacement);
                return Err(err);
            }
        };
        let old = match self.heap.var_contents_mut(self.execution, &handle) {
            Ok(slot) => mem::replace(slot, replacement),
            Err(err) => {
                self.scratch.push(replacement);
                return Err(err);
            }
        };
        self.heap.drop_value(old)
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
            && let Value::Int(a) = *self.heap.var_contents(self.execution, &handle)?
        {
            let right_val = self.read_source_at(base, right)?;
            if let Value::Int(b) = right_val {
                let _ = self.take_reg_at(base, var)?;
                *self.heap.var_contents_mut(self.execution, &handle)? =
                    Value::Int(int_arith(arith, a, b));
                return Ok(());
            }
            return self.exec_update_cell_slow(base, var, &handle, op, Value::Int(a), right_val);
        }
        if op == BinOp::ListConcat {
            let right_val = self.read_source_at(base, right)?;
            if let Err(err) = self.take_reg_at(base, var) {
                self.scratch.push(right_val);
                return Err(err);
            }
            let slot = match self.heap.var_contents_mut(self.execution, &handle) {
                Ok(slot) => slot,
                Err(err) => {
                    self.scratch.push(right_val);
                    return Err(err);
                }
            };
            let left_val = mem::replace(slot, Value::Unit);
            let result = stdlib::eval_list_concat_owned(
                self.heap,
                left_val,
                right_val,
                &mut FuelCounter(&mut self.fuel),
            )?;
            *self.heap.var_contents_mut(self.execution, &handle)? = result;
            return Ok(());
        }
        let left_rep = self
            .heap
            .var_contents(self.execution, &handle)?
            .representation();
        let left_val = self.heap.dup(&left_rep)?;
        let right_val = match self.read_source_at(base, right) {
            Ok(val) => val,
            Err(err) => {
                self.scratch.push(left_val);
                return Err(err);
            }
        };
        self.exec_update_cell_slow(base, var, &handle, op, left_val, right_val)
    }

    #[inline(never)]
    fn exec_update_cell_slow(
        &mut self,
        base: usize,
        var: usize,
        handle: &VarHandle,
        op: BinOp,
        left_val: Value,
        right_val: Value,
    ) -> Result<(), Error> {
        self.scratch.push(left_val);
        self.scratch.push(right_val);
        let _ = self.take_reg_at(base, var)?;
        let result = stdlib::eval_binary(
            self.heap,
            op,
            &self.scratch[0],
            &self.scratch[1],
            &mut FuelCounter(&mut self.fuel),
        )?;
        let old = mem::replace(self.heap.var_contents_mut(self.execution, handle)?, result);
        self.scratch.push(old);
        self.release_operands()
    }

    #[inline(never)]
    pub(super) fn exec_neg_slow(&mut self, dst: usize, num: Num, val: Value) -> Result<(), Error> {
        self.scratch.push(val);
        let res = stdlib::eval_neg(
            self.heap,
            num,
            &self.scratch[0],
            &mut FuelCounter(&mut self.fuel),
        )?;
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
        let res = stdlib::eval_primitive(
            self.heap,
            kind,
            &self.scratch,
            &mut FuelCounter(&mut self.fuel),
        )?;
        self.finish_primitive(dst, res)
    }
}
