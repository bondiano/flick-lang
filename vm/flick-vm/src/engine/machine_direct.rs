//! Runtime execution for direct multi-argument calls (`Instr::CallDirect`,
//! `Instr::TailCallDirect`) and scalarized multi-register returns
//! (`Instr::ReturnMulti`, `End::StoreMulti`) (`#1819`).

use std::mem;

use crate::reference::Error;

use super::machine::{End, Frame, GlobalState, GuardMode, Machine, RegVal};
use super::machine_fast_loop::{BudgetSync, FastExit};
use super::machine_sandbox::SavedHeapLimit;
use super::opcode::{DirectCallOp, MAX_TAIL_ARGS};

/// Maximum register count on the stack fast path for [`Instr::ReturnMulti`].
pub(super) const MAX_FAST_MULTI_RET: usize = 4;

impl Machine<'_, '_> {
    /// Returns `true` when every `(global_idx, init_code)` guard still matches
    /// the active image and is not mid-initialization.
    #[inline]
    pub(super) fn direct_guards_hold(&self, guard_globals: &[(usize, usize)]) -> bool {
        guard_globals.iter().all(|&(g_idx, init_code)| {
            self.image.globals.get(g_idx) == Some(&init_code)
                && !matches!(self.globals.get(g_idx), Some(GlobalState::Initializing))
        })
    }

    #[inline]
    fn can_take_direct_call(&self, op: &DirectCallOp) -> bool {
        self.guard_mode == GuardMode::Normal
            && !self.attn.has_debug()
            && self.sandbox.max_stack_depth.is_none()
            && self.heap.byte_limit().is_none()
            && !matches!(self.sandbox.saved_heap_limit, SavedHeapLimit::Restore(_))
            && (op.dsts.len() == 1 || self.frame().recovery_id().is_none())
            && self.direct_guards_hold(&op.guard_globals)
    }

    fn direct_end(&self, dsts: &[usize]) -> End {
        if dsts.len() == 1 {
            let dst = dsts[0];
            match self.frame().recovery_id() {
                Some(id) => End::RecoveryHelper { id, dst },
                None => End::Store(dst),
            }
        } else {
            End::store_multi(dsts)
        }
    }

    #[inline]
    fn can_tail_direct_after_args(&self, op: &DirectCallOp) -> bool {
        let frame = self.frame();
        if frame.has_tail_blockers() {
            return false;
        }
        let end_ok = if op.dsts.len() == 1 {
            Self::is_tail_safe_end(&frame.end)
        } else {
            matches!(&frame.end, End::StoreMulti { len, .. } if usize::from(*len) == op.dsts.len())
        };
        if !end_ok {
            return false;
        }
        let occupied = self.registers[frame.base..]
            .iter()
            .filter(|slot| slot.is_occupied())
            .count();
        occupied == op.args.len()
    }

    pub(super) fn exec_call_direct(&mut self, op: &DirectCallOp) -> Result<(), Error> {
        if !self.can_take_direct_call(op)
            || op.args.iter().any(|&slot| self.peek_reg(slot).is_err())
        {
            self.record_guard_fallback();
            return Ok(());
        }
        let mut vals = Vec::with_capacity(op.args.len());
        for &slot in &op.args {
            vals.push(self.take_reg(slot)?);
        }
        let end = self.direct_end(&op.dsts);
        self.frame_mut().pc = op.hit_pc;
        self.push_call(op.code, vals, end)
    }

    pub(super) fn exec_tail_call_direct(&mut self, op: &DirectCallOp) -> Result<(), Error> {
        if !self.can_take_direct_call(op)
            || op.args.iter().any(|&slot| self.peek_reg(slot).is_err())
        {
            self.record_guard_fallback();
            return Ok(());
        }
        if op.args.len() <= MAX_TAIL_ARGS && self.can_tail_direct_after_args(op) {
            let mut values = [const { RegVal::Empty }; MAX_TAIL_ARGS];
            for (&src, slot) in op.args.iter().zip(&mut values) {
                *slot = self.take_reg(src)?;
            }
            return self.reuse_frame(op.code, values);
        }
        let mut vals = Vec::with_capacity(op.args.len());
        for &slot in &op.args {
            vals.push(self.take_reg(slot)?);
        }
        let end = self.direct_end(&op.dsts);
        self.frame_mut().pc = op.hit_pc;
        self.push_call(op.code, vals, end)
    }

    pub(super) fn exec_return_multi(&mut self, values: &[usize]) -> Result<(), Error> {
        let mut regs = Vec::with_capacity(values.len());
        for &slot in values {
            match self.take_reg(slot) {
                Ok(reg) => regs.push(reg),
                Err(error) => {
                    for r in regs {
                        Self::reg_into_roots(r, &mut self.scratch);
                    }
                    return Err(error);
                }
            }
        }
        for reg in &regs {
            if reg.needs_admit() {
                let admit = reg
                    .value_rep()
                    .and_then(|rep| self.heap.admit_ordinary(&rep));
                if let Err(error) = admit {
                    for r in regs {
                        Self::reg_into_roots(r, &mut self.scratch);
                    }
                    return Err(error);
                }
            }
        }

        let mut frame = self.frames.pop().expect("returning frame");
        let base = frame.base;
        let has_heap = self.registers[base..].iter().any(RegVal::needs_heap_drop);
        if has_heap {
            let mut leftover = Vec::new();
            for r in self.registers.drain(base..) {
                Self::reg_into_roots(r, &mut leftover);
            }
            if let Err(error) = self.heap.drop_values(leftover) {
                for r in regs {
                    Self::reg_into_roots(r, &mut self.scratch);
                }
                return Err(error);
            }
        } else {
            self.registers.truncate(base);
        }
        let gen_frames = self.release_frame_resources(&mut frame)?;
        self.restore_evidence();

        let deliver = match frame.end {
            End::StoreMulti { dsts, len } if usize::from(len) == regs.len() => {
                let mut outcome = Ok(());
                for (&dst, reg) in dsts[..usize::from(len)].iter().zip(regs) {
                    if outcome.is_ok() {
                        outcome = self.store_reg(dst as usize, reg);
                    } else {
                        Self::reg_into_roots(reg, &mut self.scratch);
                    }
                }
                outcome
            }
            _ => {
                for r in regs {
                    Self::reg_into_roots(r, &mut self.scratch);
                }
                Err(Error::UnsupportedOperation("multi-return arity mismatch"))
            }
        };
        self.queue_discard_frames(gen_frames);
        deliver
    }

    /// Fast-loop helper for [`Instr::Call`] when no attention flags are active.
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    pub(super) fn try_fast_call(
        &mut self,
        base: usize,
        next_pc: usize,
        dst: usize,
        callee: usize,
        args: &[usize],
    ) -> Option<usize> {
        if args.len() > MAX_TAIL_ARGS
            || self.has_native_region_for(callee)
            || self.sandbox.max_stack_depth.is_some()
            || self.frame().recovery_id().is_some()
        {
            return None;
        }
        let callee_fn = &self.image.functions[callee];
        if args.len() != callee_fn.params.len() {
            return None;
        }
        let vals = self.take_fast_args(base, args)?;
        self.frames.last_mut().expect("running frame").pc = next_pc;
        let new_base = self.registers.len();
        self.registers
            .resize_with(new_base + callee_fn.slots, || RegVal::Empty);
        for (&param_slot, val) in callee_fn.params.iter().zip(vals) {
            self.registers[new_base + param_slot] = val;
        }
        self.frames.push(Frame::new(
            callee,
            new_base,
            self.current_evidence,
            End::Store(dst),
        ));
        Some(new_base)
    }

    /// Fast-loop helper for [`Instr::TailCall`] reusing the current frame in place.
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    pub(super) fn try_fast_tail_call(
        &mut self,
        base: usize,
        callee: usize,
        args: &[usize],
    ) -> bool {
        if args.len() > MAX_TAIL_ARGS
            || self.has_native_region_for(callee)
            || !self.can_tail_call_after_args(args)
        {
            return false;
        }
        let callee_fn = &self.image.functions[callee];
        if args.len() != callee_fn.params.len() {
            return false;
        }
        let Some(vals) = self.take_fast_args(base, args) else {
            return false;
        };
        let target_len = base + callee_fn.slots;
        if self.registers.len() != target_len {
            self.registers.resize_with(target_len, || RegVal::Empty);
        }
        for (&param_slot, val) in callee_fn.params.iter().zip(vals) {
            self.registers[base + param_slot] = val;
        }
        let frame = self.frames.last_mut().expect("running frame");
        frame.code = callee;
        frame.evidence = self.current_evidence;
        true
    }

    /// Fast-loop helper for [`Instr::CallDirect`] when no attention flags are active.
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    pub(super) fn try_fast_call_direct(&mut self, base: usize, op: &DirectCallOp) -> Option<usize> {
        if self.guard_mode != GuardMode::Normal
            || op.args.len() > MAX_TAIL_ARGS
            || self.has_native_region_for(op.code)
            || self.sandbox.max_stack_depth.is_some()
            || self.frame().recovery_id().is_some()
            || !self.direct_guards_hold(&op.guard_globals)
        {
            return None;
        }
        let callee_fn = &self.image.functions[op.code];
        if op.args.len() != callee_fn.params.len() {
            return None;
        }
        let vals = self.take_fast_args(base, &op.args)?;
        self.frames.last_mut().expect("running frame").pc = op.hit_pc;
        let new_base = self.registers.len();
        self.registers
            .resize_with(new_base + callee_fn.slots, || RegVal::Empty);
        for (&param_slot, val) in callee_fn.params.iter().zip(vals) {
            self.registers[new_base + param_slot] = val;
        }
        let end = if op.dsts.len() == 1 {
            End::Store(op.dsts[0])
        } else {
            End::store_multi(&op.dsts)
        };
        self.frames
            .push(Frame::new(op.code, new_base, self.current_evidence, end));
        Some(new_base)
    }

    /// Fast-loop helper for [`Instr::TailCallDirect`] reusing the current frame in place.
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    pub(super) fn try_fast_tail_call_direct(&mut self, base: usize, op: &DirectCallOp) -> bool {
        if self.guard_mode != GuardMode::Normal
            || op.args.len() > MAX_TAIL_ARGS
            || self.has_native_region_for(op.code)
            || !self.can_tail_direct_after_args(op)
            || !self.direct_guards_hold(&op.guard_globals)
        {
            return false;
        }
        let callee_fn = &self.image.functions[op.code];
        if op.args.len() != callee_fn.params.len() {
            return false;
        }
        let Some(vals) = self.take_fast_args(base, &op.args) else {
            return false;
        };
        let target_len = base + callee_fn.slots;
        if self.registers.len() != target_len {
            self.registers.resize_with(target_len, || RegVal::Empty);
        }
        for (&param_slot, val) in callee_fn.params.iter().zip(vals) {
            self.registers[base + param_slot] = val;
        }
        let frame = self.frames.last_mut().expect("running frame");
        frame.code = op.code;
        frame.evidence = self.current_evidence;
        true
    }

    /// Returns `true` when the active frame can complete `ReturnMulti` on the fast path.
    #[inline]
    pub(super) fn can_fast_multi_return(&self, arity: usize) -> bool {
        let frame = self.frames.last().expect("running frame");
        arity <= MAX_FAST_MULTI_RET
            && !frame.has_resources()
            && matches!(&frame.end, End::StoreMulti { len, .. } if usize::from(*len) == arity)
    }

    /// Completes [`Instr::ReturnMulti`] directly inside `run_fast_batch`.
    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    pub(super) fn finish_fast_multi_return(
        &mut self,
        values: &[usize],
        code: usize,
        pc: usize,
        base: usize,
        sync: &mut BudgetSync,
    ) -> Option<FastExit> {
        let mut regs = [const { RegVal::Empty }; MAX_FAST_MULTI_RET];
        for (idx, &slot) in values.iter().enumerate() {
            let reg = mem::replace(&mut self.registers[base + slot], RegVal::Empty);
            if reg.is_empty() {
                for prev in (0..idx).rev() {
                    self.registers[base + values[prev]] =
                        mem::replace(&mut regs[prev], RegVal::Empty);
                }
                self.flush_budget(sync);
                self.frames.last_mut().expect("running frame").pc = pc + 1;
                return Some(FastExit::StepError {
                    code,
                    pc,
                    error: Error::NoToken(u32::try_from(slot).unwrap_or(u32::MAX)),
                });
            }
            regs[idx] = reg;
        }
        for reg in regs.iter().take(values.len()) {
            let admit = match reg {
                RegVal::Object(tok) => self.heap.admit_ordinary_object(tok.id),
                RegVal::ReuseNull | RegVal::Other(_) if reg.needs_admit() => reg
                    .value_rep()
                    .and_then(|rep| self.heap.admit_ordinary(&rep)),
                _ => Ok(()),
            };
            if let Err(error) = admit {
                for r in regs.iter_mut().take(values.len()) {
                    Self::reg_into_roots(mem::replace(r, RegVal::Empty), &mut self.scratch);
                }
                self.flush_budget(sync);
                self.frames.last_mut().expect("running frame").pc = pc + 1;
                return Some(FastExit::StepError { code, pc, error });
            }
        }
        let popped = self.frames.pop().expect("returning frame");
        if self.registers[base..].iter().any(RegVal::needs_heap_drop) {
            let mut leftover = Vec::new();
            for r in self.registers.drain(base..) {
                Self::reg_into_roots(r, &mut leftover);
            }
            if let Err(error) = self.heap.drop_values(leftover) {
                for r in regs.iter_mut().take(values.len()) {
                    Self::reg_into_roots(mem::replace(r, RegVal::Empty), &mut self.scratch);
                }
                self.flush_budget(sync);
                return Some(FastExit::StepError { code, pc, error });
            }
        } else {
            self.registers.truncate(base);
        }
        self.restore_evidence();
        let End::StoreMulti { dsts, len } = popped.end else {
            unreachable!("can_fast_multi_return checked End::StoreMulti");
        };
        let caller_base = self.frames.last().expect("caller frame").base;
        for (&dst, reg) in dsts[..usize::from(len)]
            .iter()
            .zip(regs.iter_mut().take(values.len()))
        {
            let incoming = mem::replace(reg, RegVal::Empty);
            let old = mem::replace(&mut self.registers[caller_base + dst as usize], incoming);
            if old.needs_heap_drop()
                && let Err(error) = self.drop_reg(old)
            {
                self.flush_budget(sync);
                return Some(FastExit::StepError { code, pc, error });
            }
        }
        None
    }
}
