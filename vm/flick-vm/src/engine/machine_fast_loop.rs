//! Batched fast inner dispatch loop shared by `run_loop`, `run_slice`, and
//! `run_steps` when no attention flags are active.
//!
//! Caches the active frame's `code`, `pc`, `base`, instruction slice, and
//! precomputed basic-block lengths in local variables alongside a single
//! unified step `budget = min(fuel, quantum, slice_remaining, max_steps)`.
//! Straight-line blocks (`block_len[pc] > 1`) pay fuel/quantum once per block
//! and refund `(end_pc - (pc + 1))` on mid-block errors so observable fuel,
//! quantum, span, and leak-free cleanup contracts remain bit-for-bit exact.

use std::mem;

use flick_core::ir::BinOp;
use flick_core::numeric::Num;

use crate::reference::Error;

use super::block_table::is_straight_line_batchable;
use super::machine::{End, GuardMode, Machine, RegVal, SliceBudget};
use super::opcode::{Instr, MAX_TAIL_ARGS};

/// Exit reason returned by [`Machine::run_fast_batch`] to its outer slow loop.
pub(super) enum FastExit {
    /// Budget exhausted, attention bit set, frames emptied, or slice yielded.
    Continue,
    /// Instruction at `(code, pc)` failed with `error`. `frame.pc` is already
    /// set to `pc + 1`, and fuel, quantum, slice budget, and dispatch counters
    /// have already been flushed for all executed steps including `(code, pc)`.
    StepError {
        code: usize,
        pc: usize,
        error: Error,
    },
}

pub(super) struct BudgetSync {
    budget: u64,
    synced: u64,
    remaining_max: u64,
    total_steps: u64,
    count_native: bool,
}

impl Machine<'_, '_> {
    #[inline]
    #[cfg_attr(
        not(feature = "wasm-region-emit"),
        expect(
            clippy::unused_self,
            reason = "consults native region table when wasm-region-emit is enabled"
        )
    )]
    pub(super) fn has_native_region_for(&self, code: usize) -> bool {
        #[cfg(feature = "wasm-region-emit")]
        {
            self.has_native_region(code)
        }
        #[cfg(not(feature = "wasm-region-emit"))]
        {
            let _ = code;
            false
        }
    }

    #[inline]
    fn fast_batch_budget(&self, remaining_max: u64) -> u64 {
        let slice_rem = match self.slice_budget {
            SliceBudget::Unbounded => u64::MAX,
            SliceBudget::Active {
                remaining,
                yielded: false,
            } => remaining,
            SliceBudget::Active { yielded: true, .. } => 0,
        };
        self.fuel
            .min(u64::from(self.quantum))
            .min(remaining_max)
            .min(slice_rem)
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot budget sync inlined into the batched Engine loop"
        )
    )]
    pub(super) fn flush_budget(&mut self, sync: &mut BudgetSync) {
        let delta = sync.synced - sync.budget;
        if delta > 0 {
            self.fuel -= delta;
            let q_delta = u32::try_from(delta).expect("fast batch delta fits in quantum");
            self.quantum -= q_delta;
            if let SliceBudget::Active { remaining, .. } = &mut self.slice_budget {
                *remaining = remaining.saturating_sub(delta);
            }
            if sync.count_native
                && let Some(t2) = self.native.as_mut()
            {
                t2.counters.instructions_dispatched += delta;
            }
            sync.total_steps += delta;
            sync.remaining_max -= delta;
            sync.synced = sync.budget;
        }
    }

    #[cold]
    #[inline(never)]
    fn abort_fast_step(
        &mut self,
        sync: &mut BudgetSync,
        code: usize,
        pc: usize,
        error: Error,
    ) -> (u64, FastExit) {
        self.flush_budget(sync);
        self.frames.last_mut().expect("running frame").pc = pc + 1;
        (sync.total_steps, FastExit::StepError { code, pc, error })
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline(always))]
    #[cfg_attr(
        not(target_arch = "wasm32"),
        expect(
            clippy::inline_always,
            reason = "hot call argument copy inlined into the batched Engine loop"
        )
    )]
    pub(super) fn take_fast_args(
        &mut self,
        base: usize,
        args: &[usize],
    ) -> Option<[RegVal; MAX_TAIL_ARGS]> {
        let mut vals = [const { RegVal::Empty }; MAX_TAIL_ARGS];
        for (idx, &src) in args.iter().enumerate() {
            let v = mem::replace(&mut self.registers[base + src], RegVal::Empty);
            if v.is_occupied() {
                vals[idx] = v;
            } else {
                for prev in (0..idx).rev() {
                    self.registers[base + args[prev]] =
                        mem::replace(&mut vals[prev], RegVal::Empty);
                }
                return None;
            }
        }
        Some(vals)
    }

    #[inline]
    fn can_fast_store_return(&self) -> bool {
        let frame = self.frames.last().expect("running frame");
        !frame.has_resources() && matches!(frame.end, End::Store(_))
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    fn finish_fast_store_return(
        &mut self,
        reg: RegVal,
        code: usize,
        pc: usize,
        base: usize,
        sync: &mut BudgetSync,
    ) -> Option<FastExit> {
        let admit_err = match &reg {
            RegVal::Object(tok) => self.heap.admit_ordinary_object(tok.id),
            RegVal::ReuseNull | RegVal::Other(_) if reg.needs_admit() => reg
                .value_rep()
                .and_then(|rep| self.heap.admit_ordinary(&rep)),
            _ => Ok(()),
        };
        if let Err(error) = admit_err {
            self.pending = Some(reg);
            self.flush_budget(sync);
            self.frames.last_mut().expect("running frame").pc = pc + 1;
            return Some(FastExit::StepError { code, pc, error });
        }
        let has_heap_leftover = self.registers[base..].iter().any(RegVal::needs_heap_drop);
        if has_heap_leftover {
            return self.finish_fast_store_return_leftover(reg, code, pc, base, sync);
        }
        self.registers.truncate(base);
        let popped = self.frames.pop().expect("returning frame");
        let End::Store(dst) = popped.end else {
            unreachable!("verified End::Store");
        };
        let caller = self.frames.last().expect("caller frame");
        let caller_base = caller.base;
        self.current_evidence = caller.evidence;
        self.store_raw_at(caller_base, dst, reg);
        None
    }

    #[cold]
    #[inline(never)]
    fn finish_fast_store_return_leftover(
        &mut self,
        reg: RegVal,
        code: usize,
        pc: usize,
        base: usize,
        sync: &mut BudgetSync,
    ) -> Option<FastExit> {
        self.pending = Some(reg);
        let popped = self.frames.pop().expect("returning frame");
        let mut leftover = Vec::new();
        for r in self.registers.drain(base..) {
            Self::reg_into_roots(r, &mut leftover);
        }
        if let Err(error) = self.heap.drop_values(leftover) {
            self.flush_budget(sync);
            return Some(FastExit::StepError { code, pc, error });
        }
        let reg = self.pending.take().expect("staged return value");
        let End::Store(dst) = popped.end else {
            unreachable!("verified End::Store");
        };
        let caller = self.frames.last().expect("caller frame");
        let caller_base = caller.base;
        self.current_evidence = caller.evidence;
        self.store_raw_at(caller_base, dst, reg);
        None
    }

    /// Runs straight-line blocks and fast control transfers while
    /// `(self.attn.mask() & attn_mask) == 0`, returning `(steps_taken, exit)`.
    #[expect(
        clippy::too_many_lines,
        reason = "cached-frame batched inner interpreter loop"
    )]
    pub(super) fn run_fast_batch(
        &mut self,
        max_steps: u64,
        attn_mask: u32,
        count_native: bool,
    ) -> (u64, FastExit) {
        debug_assert_eq!(self.attn.mask() & attn_mask, 0);
        debug_assert!(!self.frames.is_empty());

        let image = self.image;
        let initial_budget = self.fast_batch_budget(max_steps);
        if initial_budget == 0 {
            return (0, FastExit::Continue);
        }
        let mut sync = BudgetSync {
            budget: initial_budget,
            synced: initial_budget,
            remaining_max: max_steps,
            total_steps: 0,
            count_native,
        };

        let top = self.frames.last().expect("running frame");
        let mut code = top.code;
        let mut pc = top.pc;
        let mut base = top.base;
        let mut instrs = image.functions[code].instructions.as_slice();
        let mut block_lens: &[u16] = &image.functions[code].block_len;

        loop {
            if sync.budget == 0 {
                self.flush_budget(&mut sync);
                self.frames.last_mut().expect("running frame").pc = pc;
                return (sync.total_steps, FastExit::Continue);
            }

            let blen = u64::from(block_lens[pc]);
            if blen > 1 {
                let run = blen.min(sync.budget);
                sync.budget -= run;
                let run_len = usize::try_from(run).expect("block length fits in usize");
                let end_pc = pc + run_len;
                while pc < end_pc {
                    if let Err(error) = self.exec_batch_instr(base, &instrs[pc]) {
                        sync.budget += (end_pc - (pc + 1)) as u64;
                        return self.abort_fast_step(&mut sync, code, pc, error);
                    }
                    pc += 1;
                }
                continue;
            }

            sync.budget -= 1;
            let instr = &instrs[pc];
            match instr {
                Instr::Jump { target } => {
                    pc = *target;
                    continue;
                }
                Instr::Branch {
                    condition,
                    then_pc,
                    else_pc,
                } => match self.take_reg_at(base, *condition) {
                    Ok(RegVal::Bool(cond)) => {
                        pc = if cond { *then_pc } else { *else_pc };
                        continue;
                    }
                    Ok(other) => {
                        let val = self.materialize_reg(other);
                        self.scratch.push(val);
                        return self.abort_fast_step(&mut sync, code, pc, Error::ExpectedBoolean);
                    }
                    Err(error) => return self.abort_fast_step(&mut sync, code, pc, error),
                },
                Instr::CompareBranch {
                    op,
                    left,
                    right,
                    then_pc,
                    else_pc,
                } if !matches!(op, BinOp::Arith(_, Num::BigInt)) => {
                    match self.eval_compute_reg_at(base, *op, *left, *right) {
                        Ok(RegVal::Bool(cond)) => {
                            pc = if cond { *then_pc } else { *else_pc };
                            continue;
                        }
                        Ok(other) => {
                            let val = self.materialize_reg(other);
                            self.scratch.push(val);
                            return self.abort_fast_step(
                                &mut sync,
                                code,
                                pc,
                                Error::ExpectedBoolean,
                            );
                        }
                        Err(error) => return self.abort_fast_step(&mut sync, code, pc, error),
                    }
                }
                Instr::GuardInlined { callee, miss_pc } => {
                    let mut ok = self.guard_mode == GuardMode::Normal
                        && self.sandbox.max_stack_depth.is_none();
                    if ok && let Some((fn_slot, expected_code)) = *callee {
                        ok = self.guard_callee_matches_at(base, fn_slot, expected_code);
                    }
                    if ok {
                        pc += 1;
                    } else {
                        self.record_guard_fallback();
                        pc = *miss_pc;
                    }
                    continue;
                }
                Instr::Call {
                    dst,
                    code: callee,
                    args,
                } => {
                    if let Some(new_base) = self.try_fast_call(base, pc + 1, *dst, *callee, args) {
                        code = *callee;
                        pc = 0;
                        base = new_base;
                        instrs = image.functions[code].instructions.as_slice();
                        block_lens = &image.functions[code].block_len;
                        continue;
                    }
                }
                Instr::TailCall {
                    code: callee, args, ..
                } => {
                    if self.try_fast_tail_call(base, *callee, args) {
                        if *callee != code {
                            code = *callee;
                            instrs = image.functions[code].instructions.as_slice();
                            block_lens = &image.functions[code].block_len;
                        }
                        pc = 0;
                        continue;
                    }
                }
                Instr::CallDirect(op) => {
                    if let Some(new_base) = self.try_fast_call_direct(base, op) {
                        code = op.code;
                        pc = 0;
                        base = new_base;
                        instrs = image.functions[code].instructions.as_slice();
                        block_lens = &image.functions[code].block_len;
                        continue;
                    }
                }
                Instr::TailCallDirect(op) => {
                    if self.try_fast_tail_call_direct(base, op) {
                        if op.code != code {
                            code = op.code;
                            instrs = image.functions[code].instructions.as_slice();
                            block_lens = &image.functions[code].block_len;
                        }
                        pc = 0;
                        continue;
                    }
                }
                Instr::ReturnMulti { values } if self.can_fast_multi_return(values.len()) => {
                    if let Some(exit) =
                        self.finish_fast_multi_return(values, code, pc, base, &mut sync)
                    {
                        return (sync.total_steps, exit);
                    }
                    let caller = self.frames.last().expect("caller frame");
                    code = caller.code;
                    pc = caller.pc;
                    base = caller.base;
                    instrs = image.functions[code].instructions.as_slice();
                    block_lens = &image.functions[code].block_len;
                    continue;
                }
                Instr::Return { value } if self.can_fast_store_return() => {
                    let reg = match self.take_reg_at(base, *value) {
                        Ok(reg) => reg,
                        Err(error) => return self.abort_fast_step(&mut sync, code, pc, error),
                    };
                    if let Some(exit) =
                        self.finish_fast_store_return(reg, code, pc, base, &mut sync)
                    {
                        return (sync.total_steps, exit);
                    }
                    let caller = self.frames.last().expect("caller frame");
                    code = caller.code;
                    pc = caller.pc;
                    base = caller.base;
                    instrs = image.functions[code].instructions.as_slice();
                    block_lens = &image.functions[code].block_len;
                    continue;
                }
                Instr::ReturnUnit if self.can_fast_store_return() => {
                    if let Some(exit) =
                        self.finish_fast_store_return(RegVal::Unit, code, pc, base, &mut sync)
                    {
                        return (sync.total_steps, exit);
                    }
                    let caller = self.frames.last().expect("caller frame");
                    code = caller.code;
                    pc = caller.pc;
                    base = caller.base;
                    instrs = image.functions[code].instructions.as_slice();
                    block_lens = &image.functions[code].block_len;
                    continue;
                }
                other if is_straight_line_batchable(other) => {
                    if let Err(error) = self.exec_batch_instr(base, other) {
                        return self.abort_fast_step(&mut sync, code, pc, error);
                    }
                    pc += 1;
                    continue;
                }
                _ => {}
            }

            // General non-batchable instruction: flush accumulated budget and
            // frame PC, dispatch via single flat `step_at`, then reload.
            self.flush_budget(&mut sync);
            self.frames.last_mut().expect("running frame").pc = pc + 1;
            if let Err(error) = self.step_at(code, pc, instr) {
                return (sync.total_steps, FastExit::StepError { code, pc, error });
            }
            if (self.attn.mask() & attn_mask) != 0 || self.frames.is_empty() {
                return (sync.total_steps, FastExit::Continue);
            }
            let next_budget = self.fast_batch_budget(sync.remaining_max);
            sync.budget = next_budget;
            sync.synced = next_budget;
            if next_budget == 0 {
                return (sync.total_steps, FastExit::Continue);
            }
            let top = self.frames.last().expect("running frame");
            code = top.code;
            pc = top.pc;
            base = top.base;
            instrs = image.functions[code].instructions.as_slice();
            block_lens = &image.functions[code].block_len;
        }
    }
}
