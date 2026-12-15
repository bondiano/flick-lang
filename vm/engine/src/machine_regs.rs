//! Hot register-file accessors, operand staging, and fast scalar binary
//! evaluation for the Engine.

use std::mem;

use flick_core::ir::BinOp;
use flick_core::numeric::{Num, int_arith};

use flick_vm_core::{Error, Value, VarHandle};
use flick_vm_stdlib::{self as stdlib, FuelCounter};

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
        let reg = mem::replace(&mut self.registers[base + slot], RegVal::Empty);
        if reg.is_empty() {
            Err(Error::NoToken(u32::try_from(slot).unwrap_or(u32::MAX)))
        } else {
            Ok(reg)
        }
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
        let reg = &self.registers[base + slot];
        if reg.is_empty() {
            Err(Error::NoToken(u32::try_from(slot).unwrap_or(u32::MAX)))
        } else {
            Ok(reg)
        }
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
    pub(super) fn peek_value_rep_at(&self, base: usize, slot: usize) -> Result<Value, Error> {
        self.peek_reg_at(base, slot)?.value_rep()
    }

    #[inline]
    pub(super) fn peek_value_rep(&self, slot: usize) -> Result<Value, Error> {
        self.peek_value_rep_at(self.frame().base, slot)
    }

    #[inline]
    pub(super) fn peek_var_at(&self, base: usize, slot: usize) -> Result<VarHandle, Error> {
        self.peek_reg_at(base, slot)?.as_var()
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
            RegVal::Object(tok) => {
                if let Err(err) = self.heap.admit_ordinary_object(tok.id()) {
                    self.scratch.push(Value::Object(tok));
                    return Err(err);
                }
                self.store_raw_at(base, slot, RegVal::Object(tok));
                Ok(())
            }
            RegVal::ReuseNull | RegVal::Other(_) if reg.needs_admit() => {
                self.store_reg_heap_at(base, slot, reg)
            }
            other => {
                self.store_raw_at(base, slot, other);
                Ok(())
            }
        }
    }

    #[inline(never)]
    fn store_reg_heap_at(&mut self, base: usize, slot: usize, reg: RegVal) -> Result<(), Error> {
        let val = reg.into_non_closure_value();
        self.scratch.push(val);
        self.heap
            .admit_ordinary(self.scratch.last().expect("ordinary result"))?;
        let val = self.scratch.pop().expect("admitted result");
        self.store_raw_at(base, slot, RegVal::from_value(val));
        Ok(())
    }

    #[inline]
    pub(super) fn store_reg(&mut self, slot: usize, reg: RegVal) -> Result<(), Error> {
        let base = self.frame().base;
        self.store_reg_at(base, slot, reg)
    }

    #[inline]
    pub(super) fn store_value(&mut self, slot: usize, val: Value) -> Result<(), Error> {
        self.store_reg(slot, RegVal::from_value(val))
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
            self.registers[index].is_empty(),
            "store to occupied register {slot}"
        );
        self.registers[index] = reg;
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
    pub(super) fn eval_compute_reg_at(
        &mut self,
        base: usize,
        op: BinOp,
        left: ValueSource,
        right: ValueSource,
    ) -> Result<RegVal, Error> {
        let left_reg = self.read_source_reg_at(base, left)?;
        let right_reg = match self.read_source_reg_at(base, right) {
            Ok(v) => v,
            Err(err) => {
                if left_reg.needs_heap_drop() {
                    self.scratch.push(left_reg.into_non_closure_value());
                }
                return Err(err);
            }
        };
        match (&left_reg, &right_reg) {
            (RegVal::Int(a), RegVal::Int(b)) => match op {
                BinOp::Arith(arith, Num::Int) => return Ok(RegVal::Int(int_arith(arith, *a, *b))),
                BinOp::Eq | BinOp::Same => return Ok(RegVal::Bool(a == b)),
                BinOp::NotEq | BinOp::NotSame => return Ok(RegVal::Bool(a != b)),
                BinOp::Lt => return Ok(RegVal::Bool(a < b)),
                BinOp::Le => return Ok(RegVal::Bool(a <= b)),
                BinOp::Gt => return Ok(RegVal::Bool(a > b)),
                BinOp::Ge => return Ok(RegVal::Bool(a >= b)),
                _ => {}
            },
            (RegVal::Bool(a), RegVal::Bool(b)) => match op {
                BinOp::And => return Ok(RegVal::Bool(*a && *b)),
                BinOp::Or => return Ok(RegVal::Bool(*a || *b)),
                BinOp::Eq | BinOp::Same => return Ok(RegVal::Bool(a == b)),
                BinOp::NotEq | BinOp::NotSame => return Ok(RegVal::Bool(a != b)),
                _ => {}
            },
            _ => {}
        }
        let left_val = self.materialize_reg(left_reg);
        let right_val = self.materialize_reg(right_reg);
        self.eval_compute_slow(op, left_val, right_val)
            .map(RegVal::from_value)
    }

    #[inline(never)]
    fn eval_compute_slow(
        &mut self,
        op: BinOp,
        left_val: Value,
        right_val: Value,
    ) -> Result<Value, Error> {
        if op == BinOp::ListConcat {
            return stdlib::eval_list_concat_owned(
                self.heap,
                left_val,
                right_val,
                &mut FuelCounter(&mut self.fuel),
            );
        }
        self.scratch.push(left_val);
        self.scratch.push(right_val);
        let res = stdlib::eval_binary_slice(
            self.heap,
            op,
            &self.scratch,
            &mut FuelCounter(&mut self.fuel),
        )?;
        self.pending = Some(RegVal::from_value(res));
        self.release_operands()?;
        let reg = self.pending.take().expect("staged compute result");
        Ok(reg.into_non_closure_value())
    }

    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "hot operand reader inlined into the batched Engine loop"
    )]
    pub(super) fn read_source_reg_at(
        &mut self,
        base: usize,
        source: ValueSource,
    ) -> Result<RegVal, Error> {
        match source {
            ValueSource::Slot(slot) => self.take_reg_at(base, slot),
            ValueSource::Immediate(imm) => Ok(RegVal::from_immediate(imm)),
            ValueSource::Cell(slot) => self.read_cell_source_at(base, slot).map(RegVal::from_value),
        }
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
        let reg = self.read_source_reg_at(base, source)?;
        Ok(self.materialize_reg(reg))
    }

    #[inline]
    fn read_cell_source_at(&mut self, base: usize, slot: usize) -> Result<Value, Error> {
        let handle = self.peek_var_at(base, slot)?;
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
        Ok(VarHandle::from_raw(handle.id(), handle.execution()))
    }

    #[inline]
    pub(super) fn finish_primitive(&mut self, dst: usize, result: Value) -> Result<(), Error> {
        self.pending = Some(RegVal::from_value(result));
        self.release_operands()?;
        let reg = self.pending.take().expect("staged primitive result");
        self.store_reg(dst, reg)
    }
}
