//! Hot register-file accessors, operand staging, and fast scalar binary
//! evaluation for the Engine.

use std::mem;

use flick_core::ir::BinOp;
use flick_core::numeric::{Num, int_arith};

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatVal, OBJ_VAR_CELL, word0_kind};
use flick_vm_stdlib::{self as stdlib, FuelCounter};

use super::flat_cold_boundary::flat_eval_cold_to_val;
use super::flat_scalar::eval_scalar_binary;
use super::machine::Machine;
use super::opcode::{BitOp, Immediate, ValueSource};

impl Machine<'_, '_> {
    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot register accessor inlined into the batched Engine loop"
        )
    )]
    pub(super) fn take_reg_at(&mut self, base: usize, slot: usize) -> Result<FlatVal, Error> {
        let reg = mem::replace(&mut self.registers[base + slot], FlatVal::UNINIT);
        if reg.is_uninit() {
            Err(Error::NoToken(u32::try_from(slot).unwrap_or(u32::MAX)))
        } else {
            Ok(reg)
        }
    }

    #[inline]
    pub(super) fn take_reg(&mut self, slot: usize) -> Result<FlatVal, Error> {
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
    pub(super) fn take_value_at(&mut self, base: usize, slot: usize) -> Result<FlatVal, Error> {
        self.take_reg_at(base, slot)
    }

    #[inline]
    pub(super) fn take_value(&mut self, slot: usize) -> Result<FlatVal, Error> {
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
    pub(super) fn peek_reg_at(&self, base: usize, slot: usize) -> Result<FlatVal, Error> {
        let reg = self.registers[base + slot];
        if reg.is_uninit() {
            Err(Error::NoToken(u32::try_from(slot).unwrap_or(u32::MAX)))
        } else {
            Ok(reg)
        }
    }

    #[inline]
    pub(super) fn peek_reg(&self, slot: usize) -> Result<FlatVal, Error> {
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
    pub(super) fn peek_value_rep_at(&self, base: usize, slot: usize) -> Result<FlatVal, Error> {
        self.peek_reg_at(base, slot)
    }

    #[inline]
    pub(super) fn peek_value_rep(&self, slot: usize) -> Result<FlatVal, Error> {
        self.peek_value_rep_at(self.frame().base, slot)
    }

    #[inline]
    pub(super) fn peek_var_at(&self, base: usize, slot: usize) -> Result<FlatVal, Error> {
        let reg = self.peek_reg_at(base, slot)?;
        let ptr = self.heap.check_ptr(reg).map_err(|_| Error::ExpectedVar)?;
        if word0_kind(self.heap.word0(ptr)) != OBJ_VAR_CELL {
            return Err(Error::ExpectedVar);
        }
        Ok(reg)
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
        reg: FlatVal,
    ) -> Result<(), Error> {
        if reg.is_ptr()
            && let Err(err) = self.heap.admit_ordinary(reg)
        {
            self.scratch.push(reg);
            return Err(err);
        }
        self.store_raw_at(base, slot, reg);
        Ok(())
    }

    #[inline]
    pub(super) fn store_reg(&mut self, slot: usize, reg: FlatVal) -> Result<(), Error> {
        let base = self.frame().base;
        self.store_reg_at(base, slot, reg)
    }

    #[inline]
    pub(super) fn store_value(&mut self, slot: usize, val: FlatVal) -> Result<(), Error> {
        self.store_reg(slot, val)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot register accessor inlined into the batched Engine loop"
        )
    )]
    pub(super) fn store_raw_at(&mut self, base: usize, slot: usize, reg: FlatVal) {
        let index = base + slot;
        debug_assert!(
            self.registers[index].is_uninit(),
            "store to occupied register {slot}"
        );
        self.registers[index] = reg;
    }

    #[inline]
    pub(super) fn store_raw(&mut self, slot: usize, reg: FlatVal) {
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
        self.heap.drop_batch(&mut self.scratch)
    }

    /// Releases what the registers from `base` on still hold, last first, and
    /// the registers themselves.
    pub(super) fn release_registers(&mut self, base: usize) -> Result<(), Error> {
        let mut released = Ok(());
        for reg in self.registers.drain(base..).rev() {
            if released.is_ok() {
                released = self.heap.drop_val(reg);
            }
        }
        released
    }

    pub(super) fn stage_slots(&mut self, slots: &[usize]) -> Result<(), Error> {
        for &slot in slots {
            let val = self.take_value(slot)?;
            self.scratch.push(val);
        }
        Ok(())
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    #[expect(
        clippy::float_cmp,
        reason = "Flick structural/IEEE Same/Eq float comparisons"
    )]
    pub(super) fn eval_compute_reg_at(
        &mut self,
        base: usize,
        op: BinOp,
        left: ValueSource,
        right: ValueSource,
    ) -> Result<FlatVal, Error> {
        let left_reg = self.read_source_reg_at(base, left)?;
        let right_reg = match self.read_source_reg_at(base, right) {
            Ok(v) => v,
            Err(err) => {
                if left_reg.is_ptr() {
                    self.scratch.push(left_reg);
                }
                return Err(err);
            }
        };
        if let (Some(a), Some(b)) = (left_reg.as_int(), right_reg.as_int()) {
            match op {
                BinOp::Arith(arith, Num::Int) => {
                    return Ok(FlatVal::from_int(int_arith(arith, a, b)));
                }
                BinOp::Eq | BinOp::Same => return Ok(FlatVal::from_bool(a == b)),
                BinOp::NotEq | BinOp::NotSame => return Ok(FlatVal::from_bool(a != b)),
                BinOp::Lt => return Ok(FlatVal::from_bool(a < b)),
                BinOp::Le => return Ok(FlatVal::from_bool(a <= b)),
                BinOp::Gt => return Ok(FlatVal::from_bool(a > b)),
                BinOp::Ge => return Ok(FlatVal::from_bool(a >= b)),
                _ => {}
            }
        } else if let (Some(a), Some(b)) = (left_reg.as_bool(), right_reg.as_bool()) {
            match op {
                BinOp::And => return Ok(FlatVal::from_bool(a && b)),
                BinOp::Or => return Ok(FlatVal::from_bool(a || b)),
                BinOp::Eq | BinOp::Same => return Ok(FlatVal::from_bool(a == b)),
                BinOp::NotEq | BinOp::NotSame => return Ok(FlatVal::from_bool(a != b)),
                _ => {}
            }
        } else if let (Some(a), Some(b)) =
            (left_reg.as_unboxed_float(), right_reg.as_unboxed_float())
        {
            match op {
                BinOp::Eq => return Ok(FlatVal::from_bool(a == b || (a.is_nan() && b.is_nan()))),
                BinOp::NotEq => {
                    return Ok(FlatVal::from_bool(!(a == b || (a.is_nan() && b.is_nan()))));
                }
                BinOp::Same => return Ok(FlatVal::from_bool(a == b)),
                BinOp::NotSame => return Ok(FlatVal::from_bool(a != b)),
                BinOp::Lt => return Ok(FlatVal::from_bool(a < b)),
                BinOp::Le => return Ok(FlatVal::from_bool(a <= b)),
                BinOp::Gt => return Ok(FlatVal::from_bool(a > b)),
                BinOp::Ge => return Ok(FlatVal::from_bool(a >= b)),
                _ => {}
            }
        }
        if op == BinOp::ListConcat {
            return self.heap.list_concat_owned(left_reg, right_reg);
        }
        if let Some(value) = eval_scalar_binary(self.heap, op, left_reg, right_reg) {
            self.heap.drop_val(left_reg)?;
            self.heap.drop_val(right_reg)?;
            return Ok(value);
        }
        self.eval_compute_slow(op, left_reg, right_reg)
    }

    #[inline(never)]
    fn eval_compute_slow(
        &mut self,
        op: BinOp,
        left_val: FlatVal,
        right_val: FlatVal,
    ) -> Result<FlatVal, Error> {
        let fuel = &mut self.fuel;
        let args = [left_val, right_val];
        let res = flat_eval_cold_to_val(self.heap, &args, |cold, cold_args| {
            stdlib::eval_binary_slice(cold, op, cold_args, &mut FuelCounter(fuel))
        });
        let _ = self.heap.drop_val(left_val);
        let _ = self.heap.drop_val(right_val);
        res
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
    ) -> Result<FlatVal, Error> {
        match source {
            ValueSource::Slot(slot) => self.take_reg_at(base, slot),
            ValueSource::Immediate(imm) => Ok(imm.to_flat_val(self.heap)),
            ValueSource::Cell(slot) => self.read_cell_source_at(base, slot),
        }
    }

    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "hot operand reader inlined into the batched Engine loop"
    )]
    pub(super) fn read_source_at(
        &mut self,
        base: usize,
        source: ValueSource,
    ) -> Result<FlatVal, Error> {
        self.read_source_reg_at(base, source)
    }

    #[inline]
    fn read_cell_source_at(&mut self, base: usize, slot: usize) -> Result<FlatVal, Error> {
        let handle = self.peek_var_at(base, slot)?;
        self.heap.var_get(handle, self.execution)
    }

    #[inline]
    pub(super) fn eval_int_bit_at(
        &mut self,
        base: usize,
        op: BitOp,
        left: ValueSource,
        right: Option<ValueSource>,
    ) -> Result<FlatVal, Error> {
        if !op.is_int64() {
            let a = self.read_i32_bit_source_at(base, left)?;
            let out = match op {
                BitOp::BitNot => !a,
                BitOp::BitAnd => a & self.read_i32_bit_opt_at(base, right)?,
                BitOp::BitOr => a | self.read_i32_bit_opt_at(base, right)?,
                BitOp::BitXor => a ^ self.read_i32_bit_opt_at(base, right)?,
                BitOp::ShiftLeft => {
                    a.wrapping_shl(self.read_i32_bit_opt_at(base, right)?.cast_unsigned())
                }
                BitOp::ShiftRight => {
                    a.wrapping_shr(self.read_i32_bit_opt_at(base, right)?.cast_unsigned())
                }
                BitOp::ShiftRightUnsigned => a
                    .cast_unsigned()
                    .wrapping_shr(self.read_i32_bit_opt_at(base, right)?.cast_unsigned())
                    .cast_signed(),
                BitOp::Int64BitAnd
                | BitOp::Int64BitOr
                | BitOp::Int64BitXor
                | BitOp::Int64BitNot
                | BitOp::Int64ShiftLeft
                | BitOp::Int64ShiftRight
                | BitOp::Int64ShiftRightUnsigned => unreachable!("checked !op.is_int64()"),
            };
            return Ok(FlatVal::from_int(out));
        }

        let a = self.read_i64_bit_source_at(base, left)?;
        let out = match op {
            BitOp::Int64BitNot => !a,
            BitOp::Int64BitAnd => a & self.read_i64_bit_opt_at(base, right)?,
            BitOp::Int64BitOr => a | self.read_i64_bit_opt_at(base, right)?,
            BitOp::Int64BitXor => a ^ self.read_i64_bit_opt_at(base, right)?,
            BitOp::Int64ShiftLeft => {
                a.wrapping_shl(self.read_i32_bit_opt_at(base, right)?.cast_unsigned())
            }
            BitOp::Int64ShiftRight => {
                a.wrapping_shr(self.read_i32_bit_opt_at(base, right)?.cast_unsigned())
            }
            BitOp::Int64ShiftRightUnsigned => a
                .cast_unsigned()
                .wrapping_shr(self.read_i32_bit_opt_at(base, right)?.cast_unsigned())
                .cast_signed(),
            BitOp::BitAnd
            | BitOp::BitOr
            | BitOp::BitXor
            | BitOp::BitNot
            | BitOp::ShiftLeft
            | BitOp::ShiftRight
            | BitOp::ShiftRightUnsigned => unreachable!("checked op.is_int64()"),
        };
        Ok(self.heap.from_int64(out))
    }

    #[inline]
    fn read_i32_bit_opt_at(
        &mut self,
        base: usize,
        source: Option<ValueSource>,
    ) -> Result<i32, Error> {
        let src = source.ok_or(Error::UnsupportedOperation("missing bitop operand"))?;
        self.read_i32_bit_source_at(base, src)
    }

    #[inline]
    fn read_i64_bit_opt_at(
        &mut self,
        base: usize,
        source: Option<ValueSource>,
    ) -> Result<i64, Error> {
        let src = source.ok_or(Error::UnsupportedOperation("missing bitop operand"))?;
        self.read_i64_bit_source_at(base, src)
    }

    #[inline]
    fn read_i32_bit_source_at(&mut self, base: usize, source: ValueSource) -> Result<i32, Error> {
        match source {
            ValueSource::Immediate(Immediate::Int(n)) => Ok(n),
            ValueSource::Immediate(_) => Err(Error::ExpectedInt),
            ValueSource::Slot(_) | ValueSource::Cell(_) => {
                let reg = self.read_source_reg_at(base, source)?;
                if let Some(n) = reg.as_int() {
                    Ok(n)
                } else {
                    if reg.is_ptr() {
                        self.heap.drop_val(reg)?;
                    }
                    Err(Error::ExpectedInt)
                }
            }
        }
    }

    #[inline]
    fn read_i64_bit_source_at(&mut self, base: usize, source: ValueSource) -> Result<i64, Error> {
        match source {
            ValueSource::Immediate(Immediate::Int64(n)) => Ok(n),
            ValueSource::Immediate(_) => Err(Error::ExpectedInt),
            ValueSource::Slot(_) | ValueSource::Cell(_) => {
                let reg = self.read_source_reg_at(base, source)?;
                let res = self.heap.as_int64(reg);
                if reg.is_ptr() {
                    self.heap.drop_val(reg)?;
                }
                res
            }
        }
    }

    #[inline]
    pub(super) fn finish_primitive(&mut self, dst: usize, result: FlatVal) -> Result<(), Error> {
        self.pending = Some(result);
        self.release_operands()?;
        let reg = self.pending.take().expect("staged primitive result");
        self.store_reg(dst, reg)
    }
}

use super::machine_state::Frame;
