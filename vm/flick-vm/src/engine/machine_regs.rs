//! Hot register-file accessors, operand staging, and fast scalar binary
//! evaluation for the Engine.

use flick_core::ir::BinOp;
use flick_core::numeric::{Num, int_arith};

use crate::reference::{Error, Value, VarHandle};
use crate::stdlib::{self, FuelCounter};

use super::machine::{Frame, Machine, RegVal};
use super::opcode::ValueSource;

impl Machine<'_, '_> {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot register accessor inlined into the batched Engine loop"
        )
    )]
    pub(super) fn take_reg_at(&mut self, base: usize, slot: usize) -> Result<RegVal, Error> {
        self.registers[base + slot]
            .take()
            .ok_or(Error::NoToken(u32::try_from(slot).unwrap_or(u32::MAX)))
    }

    #[inline]
    pub(super) fn take_reg(&mut self, slot: usize) -> Result<RegVal, Error> {
        let base = self.frame().base;
        self.take_reg_at(base, slot)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot register accessor inlined into the batched Engine loop"
        )
    )]
    pub(super) fn take_value_at(&mut self, base: usize, slot: usize) -> Result<Value, Error> {
        let reg = self.take_reg_at(base, slot)?;
        Ok(self.materialize_reg(reg))
    }

    #[inline]
    pub(super) fn take_value(&mut self, slot: usize) -> Result<Value, Error> {
        let base = self.frame().base;
        self.take_value_at(base, slot)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot register accessor inlined into the batched Engine loop"
        )
    )]
    pub(super) fn peek_reg_at(&self, base: usize, slot: usize) -> Result<&RegVal, Error> {
        self.registers[base + slot]
            .as_ref()
            .ok_or(Error::NoToken(u32::try_from(slot).unwrap_or(u32::MAX)))
    }

    #[inline]
    pub(super) fn peek_reg(&self, slot: usize) -> Result<&RegVal, Error> {
        self.peek_reg_at(self.frame().base, slot)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot register accessor inlined into the batched Engine loop"
        )
    )]
    pub(super) fn peek_value_at(&self, base: usize, slot: usize) -> Result<&Value, Error> {
        match self.peek_reg_at(base, slot)? {
            RegVal::Value(val) => Ok(val),
            RegVal::StaticClosure(_) => Err(Error::ExpectedObject),
        }
    }

    #[inline]
    pub(super) fn peek_value(&self, slot: usize) -> Result<&Value, Error> {
        self.peek_value_at(self.frame().base, slot)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot register accessor inlined into the batched Engine loop"
        )
    )]
    pub(super) fn store_reg_at(
        &mut self,
        base: usize,
        slot: usize,
        reg: RegVal,
    ) -> Result<(), Error> {
        match reg {
            RegVal::Value(val)
                if matches!(
                    val,
                    Value::Object(_) | Value::Aggregate { .. } | Value::ReuseNull
                ) =>
            {
                self.store_reg_heap_at(base, slot, val)
            }
            other => {
                self.store_raw_at(base, slot, other);
                Ok(())
            }
        }
    }

    #[inline(never)]
    fn store_reg_heap_at(&mut self, base: usize, slot: usize, val: Value) -> Result<(), Error> {
        self.scratch.push(val);
        self.heap
            .admit_ordinary(self.scratch.last().expect("ordinary result"))?;
        let val = self.scratch.pop().expect("admitted result");
        self.store_raw_at(base, slot, RegVal::Value(val));
        Ok(())
    }

    #[inline]
    pub(super) fn store_reg(&mut self, slot: usize, reg: RegVal) -> Result<(), Error> {
        let base = self.frame().base;
        self.store_reg_at(base, slot, reg)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot register accessor inlined into the batched Engine loop"
        )
    )]
    pub(super) fn store_raw_at(&mut self, base: usize, slot: usize, reg: RegVal) {
        let index = base + slot;
        debug_assert!(
            self.registers[index].is_none(),
            "store to occupied register {slot}"
        );
        self.registers[index] = Some(reg);
    }

    #[inline]
    pub(super) fn store_raw(&mut self, slot: usize, reg: RegVal) {
        let base = self.frame().base;
        self.store_raw_at(base, slot, reg);
    }

    #[inline]
    pub(super) fn frame(&self) -> &Frame {
        self.frames.last().expect("running frame")
    }

    #[inline]
    pub(super) fn frame_mut(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("running frame")
    }

    #[inline]
    pub(super) fn release_operands(&mut self) -> Result<(), Error> {
        if self.scratch.is_empty() {
            return Ok(());
        }
        self.heap.drop_values_in_place(&mut self.scratch)
    }

    pub(super) fn stage_slots(&mut self, slots: &[usize]) -> Result<(), Error> {
        for &slot in slots {
            let val = self.take_value(slot)?;
            self.scratch.push(val);
        }
        Ok(())
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    pub(super) fn eval_compute_at(
        &mut self,
        base: usize,
        op: BinOp,
        left: ValueSource,
        right: ValueSource,
    ) -> Result<Value, Error> {
        let left_val = self.read_source_at(base, left)?;
        let right_val = match self.read_source_at(base, right) {
            Ok(v) => v,
            Err(err) => {
                if matches!(left_val, Value::Object(_) | Value::Aggregate { .. }) {
                    self.scratch.push(left_val);
                }
                return Err(err);
            }
        };
        match (&left_val, &right_val) {
            (Value::Int(a), Value::Int(b)) => match op {
                BinOp::Arith(arith, Num::Int) => return Ok(Value::Int(int_arith(arith, *a, *b))),
                BinOp::Eq | BinOp::Same => return Ok(Value::Bool(a == b)),
                BinOp::NotEq | BinOp::NotSame => return Ok(Value::Bool(a != b)),
                BinOp::Lt => return Ok(Value::Bool(a < b)),
                BinOp::Le => return Ok(Value::Bool(a <= b)),
                BinOp::Gt => return Ok(Value::Bool(a > b)),
                BinOp::Ge => return Ok(Value::Bool(a >= b)),
                _ => {}
            },
            (Value::Bool(a), Value::Bool(b)) => match op {
                BinOp::And => return Ok(Value::Bool(*a && *b)),
                BinOp::Or => return Ok(Value::Bool(*a || *b)),
                BinOp::Eq | BinOp::Same => return Ok(Value::Bool(a == b)),
                BinOp::NotEq | BinOp::NotSame => return Ok(Value::Bool(a != b)),
                _ => {}
            },
            _ => {}
        }
        self.eval_compute_slow(op, left_val, right_val)
    }

    #[inline(never)]
    fn eval_compute_slow(
        &mut self,
        op: BinOp,
        left_val: Value,
        right_val: Value,
    ) -> Result<Value, Error> {
        self.scratch.push(left_val);
        self.scratch.push(right_val);
        let res = stdlib::eval_binary_slice(
            self.heap,
            op,
            &self.scratch,
            &mut FuelCounter(&mut self.fuel),
        )?;
        self.pending = Some(RegVal::Value(res));
        self.release_operands()?;
        let Some(RegVal::Value(val)) = self.pending.take() else {
            unreachable!("staged compute result");
        };
        Ok(val)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot operand reader inlined into the batched Engine loop"
        )
    )]
    pub(super) fn read_source_at(
        &mut self,
        base: usize,
        source: ValueSource,
    ) -> Result<Value, Error> {
        match source {
            ValueSource::Slot(slot) => self.take_value_at(base, slot),
            ValueSource::Immediate(imm) => Ok(imm.to_value()),
            ValueSource::Cell(slot) => self.read_cell_source_at(base, slot),
        }
    }

    #[inline]
    fn read_cell_source_at(&mut self, base: usize, slot: usize) -> Result<Value, Error> {
        let handle = Self::expect_var(self.peek_value_at(base, slot)?)?;
        let current = self
            .heap
            .var_contents(self.execution, &handle)?
            .representation();
        self.heap.dup(&current)
    }

    #[inline]
    pub(super) fn expect_var(value: &Value) -> Result<VarHandle, Error> {
        let Value::Var(handle) = value else {
            return Err(Error::ExpectedVar);
        };
        Ok(VarHandle {
            id: handle.id,
            execution: handle.execution,
        })
    }

    #[inline]
    pub(super) fn finish_primitive(&mut self, dst: usize, result: Value) -> Result<(), Error> {
        self.pending = Some(RegVal::Value(result));
        self.release_operands()?;
        let reg = self.pending.take().expect("staged primitive result");
        self.store_reg(dst, reg)
    }
}
