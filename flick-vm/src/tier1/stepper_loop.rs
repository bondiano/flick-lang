//! The resumable tier-1 step loop, with an optional debugger check.

use std::sync::atomic::Ordering;

use crate::debug::DebugRun;
use crate::tier0::causes::StepFailure;
use crate::tier0::{Error, LanguageExit};

use super::machine::{End, Machine, MainStage, RegVal};
use super::machine_fibers::FiberOutcome;
use super::machine_layers::{LayerBuildTarget, PendingProvideResult};
use super::stepper::StepLoopExit;

impl Machine<'_, '_> {
    /// Runs up to `max_steps` steps, checking the attached debugger before
    /// each instruction only when there is one.
    pub(super) fn run_steps(&mut self, max_steps: usize) -> Result<StepLoopExit, Error> {
        if self.debug.is_some() {
            self.run_steps_with::<true>(max_steps)
        } else {
            self.run_steps_with::<false>(max_steps)
        }
    }

    #[allow(clippy::too_many_lines)]
    fn run_steps_with<const DEBUG: bool>(
        &mut self,
        max_steps: usize,
    ) -> Result<StepLoopExit, Error> {
        let image = self.image;
        let mut steps_taken = 0usize;
        if let Some(active_finished) = self.idle_yield.take() {
            self.schedule_next(active_finished)?;
            if self.idle_yield.is_some() {
                return Ok(StepLoopExit::Idle);
            }
        }
        loop {
            if self.idle_yield.is_some() {
                return Ok(StepLoopExit::Idle);
            }
            if self
                .external_interrupt
                .as_ref()
                .is_some_and(|flag| flag.load(Ordering::Relaxed))
            {
                self.interrupt_active_fiber()?;
            }
            if let Some(owner) = self.pending_resume_close.take() {
                self.resume_owner_close(owner)?;
                continue;
            }
            if let Some(res) = self.pending_provide_result.take() {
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
            if let Some((layer, memo_id, sub_owner)) = self.pending_layer_build.take() {
                self.begin_build_layer(layer, memo_id, sub_owner, false, LayerBuildTarget::Top)?;
                continue;
            }
            if self.failure.is_some() && !self.failure_elected {
                if DEBUG && self.debug_stops_on_failure()? {
                    return Ok(StepLoopExit::Paused(steps_taken));
                }
                self.prepare_failure()?;
            }
            self.drain_dropped_continuations();
            if self.discard.is_none()
                && self.ready.is_none()
                && self.failure.is_some()
                && self.frames.is_empty()
            {
                let cause = self.failure.take().expect("failure root");
                if self.active_fiber != 1 {
                    self.complete_child_fiber(FiberOutcome::Failure(cause))?;
                    continue;
                }
                let final_cause = self
                    .combine_root_defects(Some(cause))?
                    .expect("root failure");
                return Ok(StepLoopExit::Finished(LanguageExit::Failure(final_cause)));
            }
            if self.discard.is_none()
                && self.ready.is_none()
                && self.frames.is_empty()
                && self.arguments.is_empty()
                && self.top.is_some()
            {
                if self.active_fiber != 1 {
                    let reg = self.top.take().expect("child fiber return");
                    let val = self.materialize_reg(reg);
                    self.complete_child_fiber(FiberOutcome::Success(val))?;
                    continue;
                }
                if self.main_stage != MainStage::Done {
                    self.advance_main()?;
                    continue;
                }
                let reg = self.top.take().expect("completed top value");
                let value = self.materialize_reg(reg);
                if !self.root_defects.is_empty() {
                    self.heap.drop_value(value)?;
                    let cause = self.combine_root_defects(None)?.expect("root defects");
                    return Ok(StepLoopExit::Finished(LanguageExit::Failure(cause)));
                }
                return Ok(StepLoopExit::Finished(LanguageExit::Success(value)));
            }
            if self.discard.is_none()
                && self.ready.is_none()
                && self.failure.is_none()
                && self.frames.is_empty()
                && self.top.is_none()
            {
                return Err(Error::UnsupportedOperation(
                    "deadlock: no runnable fibers remain",
                ));
            }
            if steps_taken >= max_steps {
                return Ok(StepLoopExit::Paused(steps_taken));
            }
            if self.fuel == 0 {
                return Err(Error::OutOfFuel);
            }
            // The instruction a debugger stopped before has paid its step.
            let resuming = DEBUG && self.debug.as_deref_mut().is_some_and(DebugRun::take_resume);
            if !resuming {
                self.fuel -= 1;
                steps_taken += 1;
                self.maybe_quantum_preempt()?;
            }
            if self.pending_resume_close.is_some()
                || self.pending_provide_result.is_some()
                || self.pending_layer_build.is_some()
            {
                continue;
            }
            if self.discard.is_some() {
                self.discard_step()?;
            } else if let Some(id) = self.ready.take() {
                self.invoke_step(id)?;
            } else if self.failure.is_some() {
                self.unwind_frame()?;
            } else if let Some(callee) = self.top.take() {
                let arg = self
                    .arguments
                    .pop_front()
                    .expect("top application has an argument");
                self.apply_reg(callee, RegVal::Value(arg), End::Top, false)?;
            } else if !self.frames.is_empty() {
                if DEBUG && !resuming && self.debug_stops_before() {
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
                    match StepFailure::classify(error) {
                        StepFailure::Language(spec) => {
                            let span = image
                                .span(code, pc)
                                .or_else(|| self.last_defect_span.take());
                            self.last_defect_span = None;
                            self.raise_defect(spec.with_span(span))?;
                        }
                        StepFailure::Evaluator(err) => return Err(err),
                    }
                }
            }
        }
    }
}
