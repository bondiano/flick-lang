//! Main bytecode execution loop, attention-gated fast dispatch, and async root
//! cleanup for the Engine.

use std::mem;
use std::sync::atomic::Ordering;

use flick_vm_core::Error;
use flick_vm_core::causes::StepFailure;
use flick_vm_core::flat::{FlatCause, FlatVal};
use flick_vm_core::sandbox::LimitKind;
use flick_vm_kernel::SandboxAbort;
use flick_vm_kernel::value::{KernelLanguageExit, KernelValue};

use super::machine::{
    End, FiberContext, FiberOutcome, Frame, LayerBuildTarget, Machine, MainStage,
    PendingProvideResult, RegVal,
};
use super::machine_attention::{ATTN_MASK_RUN_LOOP, ATTN_SANDBOX_LIMITS};
use super::machine_fast_loop::{BudgetSync, FastExit};
use super::opcode::MAX_TAIL_ARGS;

impl Machine<'_, '_> {
    pub(super) fn run(&mut self) -> Result<KernelLanguageExit<FlatVal, FlatCause>, Error> {
        self.run_loop::<false>()
    }

    pub(super) fn run_instrumented(
        &mut self,
    ) -> Result<KernelLanguageExit<FlatVal, FlatCause>, Error> {
        self.run_loop::<true>()
    }

    #[cold]
    #[inline(never)]
    pub(super) fn classify_step_error(
        &mut self,
        code: usize,
        pc: usize,
        error: Error,
    ) -> Result<(), Error> {
        match StepFailure::classify(error) {
            StepFailure::Language(spec) => {
                let span = self
                    .image
                    .span(code, pc)
                    .or_else(|| self.last_defect_span.take());
                self.last_defect_span = None;
                self.raise_defect(spec.with_span(span))
            }
            StepFailure::Evaluator(err) => Err(err),
        }
    }

    #[inline]
    pub(super) fn rem_fuel_in_batch(&self, sync: &BudgetSync) -> u64 {
        self.fuel - (sync.synced - sync.budget)
    }

    #[inline]
    pub(super) fn consume_fast_fuel(&mut self, sync: &mut BudgetSync, amount: u64) -> bool {
        let delta = sync.synced - sync.budget;
        let rem = self.fuel - delta;
        if rem < amount {
            return false;
        }
        self.fuel -= amount;
        let after = rem - amount;
        if sync.budget > after {
            let trim = sync.budget - after;
            sync.synced -= trim;
            sync.budget -= trim;
        }
        true
    }

    #[inline]
    pub(super) fn admit_fast_return(&self, reg: FlatVal) -> Result<(), Error> {
        if reg.is_ptr() || reg.is_reuse_null() {
            self.heap.admit_ordinary(reg)
        } else {
            Ok(())
        }
    }

    #[cold]
    #[inline(never)]
    pub(super) fn abort_fast_step(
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
        let mut vals = [const { FlatVal::UNINIT }; MAX_TAIL_ARGS];
        for (idx, &src) in args.iter().enumerate() {
            let v = mem::replace(&mut self.registers[base + src], FlatVal::UNINIT);
            if v.is_occupied() {
                vals[idx] = v;
            } else {
                for prev in (0..idx).rev() {
                    self.registers[base + args[prev]] =
                        mem::replace(&mut vals[prev], FlatVal::UNINIT);
                }
                return None;
            }
        }
        Some(vals)
    }

    #[inline]
    pub(super) fn can_fast_store_return(&self) -> bool {
        let frame = self.frames.last().expect("running frame");
        !frame.has_resources() && matches!(frame.end, End::Store(_))
    }

    #[inline]
    pub(super) fn can_fast_list_sort_return(&self) -> bool {
        let frame = self.frames.last().expect("running frame");
        !frame.has_resources() && matches!(frame.end, End::ListSort { .. })
    }

    #[inline]
    pub(super) fn can_fast_list_cb_return(&self) -> bool {
        let frame = self.frames.last().expect("running frame");
        !frame.has_resources() && matches!(frame.end, End::ListCb { .. })
    }

    #[cfg_attr(not(target_arch = "wasm32"), inline)]
    pub(super) fn finish_fast_store_return(
        &mut self,
        reg: RegVal,
        code: usize,
        pc: usize,
        base: usize,
        sync: &mut BudgetSync,
    ) -> Option<FastExit> {
        let admit_err = if reg.is_ptr() {
            self.heap.admit_ordinary(reg)
        } else {
            Ok(())
        };
        if let Err(error) = admit_err {
            self.pending = Some(reg);
            self.flush_budget(sync);
            self.frames.last_mut().expect("running frame").pc = pc + 1;
            return Some(FastExit::StepError { code, pc, error });
        }
        let has_heap_leftover = self.registers[base..].iter().any(FlatVal::needs_heap_drop);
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
        if let Err(error) = self.release_registers(base) {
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

    #[allow(clippy::too_many_lines)]
    fn run_loop<const INSTRUMENTED: bool>(
        &mut self,
    ) -> Result<KernelLanguageExit<FlatVal, FlatCause>, Error> {
        let image = self.image;
        self.heap.set_execution(self.execution);
        loop {
            if !INSTRUMENTED
                && (self.attn.mask() & ATTN_MASK_RUN_LOOP) == 0
                && !self.frames.is_empty()
                && self.fuel > 0
                && self.quantum > 0
            {
                let (_, exit) = self.run_fast_batch(u64::MAX, ATTN_MASK_RUN_LOOP, true);
                if let FastExit::StepError { code, pc, error } = exit {
                    let step_res = self.classify_step_error(code, pc, error);
                    self.handle_sandbox_step_result(step_res)?;
                }
                continue;
            }
            self.debug_assert_attention();

            if INSTRUMENTED
                && self
                    .attn
                    .external_interrupt()
                    .is_some_and(|flag| flag.load(Ordering::Acquire))
            {
                self.interrupt_active_fiber()?;
            }
            if self.attn.has_pending_async_work() {
                if let Some(owner) = self.attn.take_pending_resume_close() {
                    self.resume_owner_close(owner)?;
                    continue;
                }
                if let Some(res) = self.attn.take_pending_provide_result() {
                    match res {
                        PendingProvideResult::Ready(pid, ctx) => {
                            self.complete_dynamic_provide_ok(pid, ctx)?;
                        }
                        PendingProvideResult::Failed(pid, cause) => {
                            self.complete_dynamic_provide_err(pid, cause)?;
                        }
                    }
                    continue;
                }
                if let Some((layer, memo_id, sub_owner)) = self.attn.take_pending_layer_build() {
                    self.begin_build_layer(
                        layer,
                        memo_id,
                        sub_owner,
                        false,
                        LayerBuildTarget::Top,
                    )?;
                    continue;
                }
            }
            if self.attn.has_failure() && !self.failure_elected {
                let res = self.prepare_failure();
                self.handle_sandbox_step_result(res)?;
            }
            self.drain_dropped_continuations();
            if self.frames.is_empty() && !self.attn.has_discard() && !self.attn.has_ready() {
                if self.attn.has_failure() {
                    let cause = self.attn.take_failure().expect("failure root");
                    if self.active_fiber != 1 {
                        self.complete_child_fiber(FiberOutcome::Failure(cause))?;
                        continue;
                    }
                    if let Some(abort) = self.take_sandbox_abort() {
                        if matches!(abort, SandboxAbort::Abandoned) {
                            let final_cause = self
                                .combine_root_defects(Some(cause))?
                                .expect("abandoned interrupt cause");
                            return Ok(KernelLanguageExit::Failure(final_cause));
                        }
                        self.heap.drop_cause(cause)?;
                        return Err(abort.into_error());
                    }
                    let final_cause = self
                        .combine_root_defects(Some(cause))?
                        .expect("root failure");
                    return Ok(KernelLanguageExit::Failure(final_cause));
                }
                if self.arguments.is_empty() && self.attn.has_top() {
                    if self.active_fiber != 1 {
                        let val = self.attn.take_top().expect("child fiber return");
                        self.complete_child_fiber(FiberOutcome::Success(val))?;
                        continue;
                    }
                    if self.main_stage != MainStage::Done {
                        let res = self.advance_main();
                        self.handle_sandbox_step_result(res)?;
                        if INSTRUMENTED && let Some(inst) = self.instrumentation.as_deref_mut() {
                            inst.metrics.frames +=
                                u64::try_from(self.frames.len()).unwrap_or(u64::MAX);
                        }
                        continue;
                    }
                    let value = self.attn.take_top().expect("completed top value");
                    if !self.root_defects.is_empty() {
                        self.heap.drop_val(value)?;
                        let cause = self.combine_root_defects(None)?.expect("root defects");
                        return Ok(KernelLanguageExit::Failure(cause));
                    }
                    return Ok(KernelLanguageExit::Success(value));
                }
                if !self.attn.has_top() {
                    return Err(Error::UnsupportedOperation(
                        "deadlock: no runnable fibers remain",
                    ));
                }
            }
            if (self.attn.mask() & ATTN_SANDBOX_LIMITS) != 0 && self.check_sandbox_pre_step()? {
                continue;
            }
            if self.fuel == 0 {
                if let Some(abort) = self.take_sandbox_abort() {
                    return Err(abort.into_error());
                }
                if self.sandbox.fuel_limited {
                    self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::Fuel))?;
                    continue;
                }
                return Err(Error::OutOfFuel);
            }
            self.fuel -= 1;
            if let Err(err) = self.maybe_quantum_preempt() {
                self.handle_sandbox_step_result(Err(err))?;
                continue;
            }
            if self.attn.has_pending_async_work() {
                continue;
            }
            if self.attn.has_discard() {
                let res = self.discard_step();
                self.handle_sandbox_step_result(res)?;
            } else if let Some(id) = self.attn.take_ready() {
                let res = self.invoke_step(id);
                self.handle_sandbox_step_result(res)?;
            } else if self.attn.has_failure() {
                let res = self.unwind_frame();
                self.handle_sandbox_step_result(res)?;
            } else if let Some(callee) = self.attn.take_top() {
                let arg = self
                    .arguments
                    .pop_front()
                    .expect("top application has an argument");
                let res = self.apply_reg(callee, arg, End::Top, false);
                self.handle_sandbox_step_result(res)?;
            } else if !self.frames.is_empty() {
                let prev_depth = if INSTRUMENTED { self.frames.len() } else { 0 };
                let (code, pc, base) = {
                    let frame: &mut Frame = self.frames.last_mut().expect("running frame");
                    let at = frame.pc;
                    frame.pc += 1;
                    (frame.code, at, frame.base)
                };
                let instr = &image.functions[code].instructions[pc];
                if INSTRUMENTED && let Some(inst) = self.instrumentation.as_deref_mut() {
                    inst.on_dispatch(&self.frames, instr);
                    inst.on_before_step(
                        code,
                        instr,
                        base,
                        &self.frames,
                        &self.registers,
                        self.heap,
                    );
                }
                if let Some(t2) = self.native.as_mut() {
                    t2.counters.instructions_dispatched += 1;
                }
                let step_res = match self.step_at(code, pc, instr) {
                    Ok(()) => Ok(()),
                    Err(error) => self.classify_step_error(code, pc, error),
                };
                self.handle_sandbox_step_result(step_res)?;
                if INSTRUMENTED && let Some(inst) = self.instrumentation.as_deref_mut() {
                    inst.on_after_step_at(prev_depth, code, pc, &self.frames, instr);
                }
            }
        }
    }

    pub(super) fn restore_evidence(&mut self) {
        self.current_evidence = self.frames.last().and_then(|frame| frame.evidence);
    }

    pub(super) fn drain_fiber_ctx_roots(
        &mut self,
        mut ctx: FiberContext,
        roots: &mut Vec<FlatVal>,
    ) {
        roots.extend(ctx.scratch);
        if let Some(reg) = ctx.pending.take() {
            KernelValue::push_roots(reg, roots);
        }
        if let Some(c) = ctx.failure.take() {
            roots.push(c.into_val());
        }
        if let Some(reg) = ctx.pending_handler.take() {
            KernelValue::push_roots(reg, roots);
        }
        if let Some(reg) = ctx.top.take() {
            KernelValue::push_roots(reg, roots);
        }
        roots.extend(ctx.arguments);
        roots.extend(ctx.inherited_services);
        for op in ctx.inherited_tail_ops {
            KernelValue::push_roots(op.function, roots);
        }
        roots.extend(ctx.fiber_refs.into_values());
        if let Some(res) = ctx.pending_provide_result.take() {
            match res {
                PendingProvideResult::Ready(_, v) => roots.push(v),
                PendingProvideResult::Failed(_, c) => roots.push(c.into_val()),
            }
        }
        if let Some((l, _, _)) = ctx.pending_layer_build.take() {
            roots.push(l);
        }
        for reg in ctx.registers {
            KernelValue::push_roots(reg, roots);
        }
        for frame in ctx.frames {
            if let Some(extras) = frame.extras {
                self.detach_frame_vars(extras.vars, roots);
                self.drain_frame_iterators(extras.iterators, roots);
            }
            self.drain_end_roots(frame.end, roots);
        }
        if let Some(d) = ctx.discard.take() {
            self.drain_discard_roots(d, roots);
        }
    }

    pub(super) fn cleanup_async_roots(&mut self, roots: &mut Vec<FlatVal>) {
        roots.extend(mem::take(&mut self.inherited_services));
        for op in mem::take(&mut self.inherited_tail_ops) {
            KernelValue::push_roots(op.function, roots);
        }
        self.lazy_waiters.clear();
        roots.extend(mem::take(&mut self.fiber_refs).into_values());
        for c in mem::take(&mut self.root_defects) {
            roots.push(c.into_val());
        }
        if let Some(res) = self.attn.take_pending_provide_result() {
            match res {
                PendingProvideResult::Ready(_, v) => roots.push(v),
                PendingProvideResult::Failed(_, c) => roots.push(c.into_val()),
            }
        }
        if let Some((l, _, _)) = self.attn.take_pending_layer_build() {
            roots.push(l);
        }
        for state in mem::take(&mut self.closing_scopes).into_values() {
            self.drain_closing_scope_roots(*state, roots);
        }
        for pp in mem::take(&mut self.pending_provides).into_values() {
            roots.push(pp.body_thunk);
            roots.extend(pp.prev_memo);
        }
        for ctx in mem::take(&mut self.parked_fibers).into_values() {
            self.drain_fiber_ctx_roots(ctx, roots);
        }
        for rec in mem::take(&mut self.fiber_table).into_values() {
            match rec.outcome {
                FiberOutcome::Running => {}
                FiberOutcome::Success(v) => roots.push(v),
                FiberOutcome::Failure(c) => roots.push(c.into_val()),
            }
            if let Some(sup) = rec.supervisor {
                roots.push(sup.callback);
                roots.extend(sup.services);
            }
        }
        self.cleanup_coords_and_groups(roots);
        self.cleanup_memo_maps(roots);
        for (id, task) in mem::take(&mut self.pending_host_tasks) {
            self.host_services.wake_hub().cancel(id);
            #[cfg(feature = "vm-plugins")]
            if let (Some(pw), Some(plugins)) = (task.plugin_wait.as_ref(), self.plugins.as_ref()) {
                plugins.cancel_task(&pw.plugin, id);
            }
            if let Some(cf) = task.catch_fn {
                KernelValue::push_roots(cf, roots);
            }
        }
        self.run_queue.clear();
        self.timers.clear();
        self.test_clock_waiter = None;
        self.isaac_rngs.clear();
        self.attn.set_pending_resume_close(None);
    }
}
