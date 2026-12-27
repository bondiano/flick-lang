//! The resumable Engine step loop, with an optional debugger check.

use std::sync::atomic::Ordering;

use flick_vm_core::Error;
use flick_vm_core::debug::DebugRun;
use flick_vm_kernel::value::KernelLanguageExit;

use super::machine::{
    End, FiberOutcome, LayerBuildTarget, Machine, MainStage, PendingProvideResult,
};
use super::machine_attention::ATTN_MASK_STEP_LOOP;
use super::machine_fast_loop::FastExit;
use super::stepper::StepLoopExit;

impl Machine<'_, '_> {
    /// Runs up to `max_steps` steps. Whether a debugger is attached is tracked
    /// in the Engine's attention mask; without one (and with no external
    /// interrupt flag or other attention bit active), straight-line blocks and
    /// hot control transfers run via the batched fast loop.
    #[allow(clippy::too_many_lines)]
    pub(super) fn run_steps(&mut self, max_steps: usize) -> Result<StepLoopExit, Error> {
        let debugging = self.attn.has_debug();
        let image = self.image;
        self.heap.set_execution(self.execution);
        let mut steps_taken = 0usize;
        if let Some(active_finished) = self.attn.take_idle_yield() {
            self.schedule_next(active_finished)?;
            if self.attn.has_idle_yield() {
                return Ok(StepLoopExit::Idle);
            }
        }
        loop {
            if (self.attn.mask() & ATTN_MASK_STEP_LOOP) == 0
                && !self.frames.is_empty()
                && steps_taken < max_steps
                && !self.is_slice_over()
                && self.fuel > 0
                && self.quantum > 0
            {
                let budget = (max_steps - steps_taken) as u64;
                let (ran, exit) = self.run_fast_batch(budget, ATTN_MASK_STEP_LOOP, false);
                steps_taken += usize::try_from(ran).unwrap_or(usize::MAX);
                if let FastExit::StepError { code, pc, error } = exit {
                    self.classify_step_error(code, pc, error)?;
                }
                continue;
            }
            self.debug_assert_attention();

            if self.attn.has_idle_yield() {
                self.drain_dropped_continuations();
                return Ok(StepLoopExit::Idle);
            }
            if self
                .attn
                .external_interrupt()
                .is_some_and(|flag| flag.load(Ordering::Relaxed))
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
                if debugging && self.debug_stops_on_failure()? {
                    return Ok(StepLoopExit::Paused(steps_taken));
                }
                self.prepare_failure()?;
                if debugging {
                    self.debug_saw_failure();
                }
            }
            self.drain_dropped_continuations();
            if self.frames.is_empty() && !self.attn.has_discard() && !self.attn.has_ready() {
                if self.attn.has_failure() {
                    let cause = self.attn.take_failure().expect("failure root");
                    if self.active_fiber != 1 {
                        self.complete_child_fiber(FiberOutcome::Failure(cause))?;
                        continue;
                    }
                    let final_cause = self
                        .combine_root_defects(Some(cause))?
                        .expect("root failure");
                    return Ok(StepLoopExit::Finished(KernelLanguageExit::Failure(
                        final_cause,
                    )));
                }
                if self.arguments.is_empty() && self.attn.has_top() {
                    if self.active_fiber != 1 {
                        let val = self.attn.take_top().expect("child fiber return");
                        self.complete_child_fiber(FiberOutcome::Success(val))?;
                        continue;
                    }
                    if self.main_stage != MainStage::Done {
                        self.advance_main()?;
                        continue;
                    }
                    let value = self.attn.take_top().expect("completed top value");
                    if !self.root_defects.is_empty() {
                        self.heap.drop_val(value)?;
                        let cause = self.combine_root_defects(None)?.expect("root defects");
                        return Ok(StepLoopExit::Finished(KernelLanguageExit::Failure(cause)));
                    }
                    return Ok(StepLoopExit::Finished(KernelLanguageExit::Success(value)));
                }
                if !self.attn.has_top() {
                    return Err(Error::UnsupportedOperation(
                        "deadlock: no runnable fibers remain",
                    ));
                }
            }
            if steps_taken >= max_steps || self.is_slice_over() {
                return Ok(StepLoopExit::Paused(steps_taken));
            }
            // The instruction a debugger stopped before has paid its step.
            let resuming = debugging && self.attn.debug().is_some_and(DebugRun::resuming);
            if self.fuel == 0 && !resuming {
                return Err(Error::OutOfFuel);
            }
            if resuming {
                self.attn.debug_mut().map(DebugRun::take_resume);
            } else {
                self.fuel -= 1;
                steps_taken += 1;
                self.maybe_quantum_preempt()?;
            }
            if self.attn.has_pending_async_work() {
                continue;
            }
            if self.attn.has_discard() {
                self.discard_step()?;
            } else if let Some(id) = self.attn.take_ready() {
                self.invoke_step(id)?;
            } else if self.attn.has_failure() {
                self.unwind_frame()?;
            } else if let Some(callee) = self.attn.take_top() {
                let arg = self
                    .arguments
                    .pop_front()
                    .expect("top application has an argument");
                self.apply_reg(callee, arg, End::Top, false)?;
            } else if !self.frames.is_empty() {
                if debugging && !resuming && self.debug_stops_before() {
                    return Ok(StepLoopExit::Paused(steps_taken));
                }
                let (code, pc) = {
                    let frame = self.frames.last_mut().expect("running frame");
                    let at = frame.pc;
                    frame.pc += 1;
                    (frame.code, at)
                };
                let instr = &image.functions[code].instructions[pc];
                if let Err(error) = self.step_at(code, pc, instr) {
                    self.classify_step_error(code, pc, error)?;
                }
            }
        }
    }
}
