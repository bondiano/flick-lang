//! Bounded cooperative fuel-slice dispatch loop for [`super::session_step`].

use crate::reference::causes::StepFailure;
use crate::reference::{Error, LanguageExit};
use crate::sandbox::LimitKind;

use super::machine::{End, Frame, Machine, MainStage, RegVal, SliceBudget};
use super::machine_fibers::FiberOutcome;
use super::machine_layers::{LayerBuildTarget, PendingProvideResult};
use super::machine_sandbox::SandboxAbort;
use super::session_step::SliceExit;

impl Machine<'_, '_> {
    #[allow(clippy::too_many_lines)]
    pub(super) fn run_slice(&mut self, slice_fuel: u64) -> Result<SliceExit, Error> {
        let image = self.image;
        self.slice_budget = SliceBudget::Active {
            remaining: slice_fuel,
            yielded: false,
        };
        loop {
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
                if let Some(abort) = self.sandbox.abort.take() {
                    if matches!(abort, SandboxAbort::Abandoned) {
                        let final_cause = self
                            .combine_root_defects(Some(cause))?
                            .expect("abandoned interrupt cause");
                        return Ok(SliceExit::Completed(LanguageExit::Failure(final_cause)));
                    }
                    self.heap.drop_cause(cause)?;
                    return Err(abort.into_error());
                }
                let final_cause = self
                    .combine_root_defects(Some(cause))?
                    .expect("root failure");
                return Ok(SliceExit::Completed(LanguageExit::Failure(final_cause)));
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
                    let res = self.advance_main();
                    self.handle_sandbox_step_result(res)?;
                    continue;
                }
                let reg = self.top.take().expect("completed top value");
                let value = self.materialize_reg(reg);
                if !self.root_defects.is_empty() {
                    self.heap.drop_value(value)?;
                    let cause = self.combine_root_defects(None)?.expect("root defects");
                    return Ok(SliceExit::Completed(LanguageExit::Failure(cause)));
                }
                return Ok(SliceExit::Completed(LanguageExit::Success(value)));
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
            if self.check_sandbox_pre_step()? {
                continue;
            }
            if self.fuel == 0 {
                if let Some(abort) = self.sandbox.abort.take() {
                    return Err(abort.into_error());
                }
                if self.sandbox.fuel_limited {
                    self.begin_sandbox_unwind(SandboxAbort::Limit(LimitKind::Fuel))?;
                    continue;
                }
                return Err(Error::OutOfFuel);
            }
            if matches!(
                self.slice_budget,
                SliceBudget::Active { yielded: true, .. }
                    | SliceBudget::Active { remaining: 0, .. }
            ) {
                return Ok(SliceExit::Yielded);
            }
            self.fuel -= 1;
            if let SliceBudget::Active { remaining, .. } = &mut self.slice_budget {
                *remaining = remaining.saturating_sub(1);
            }
            if let Err(err) = self.maybe_quantum_preempt() {
                self.handle_sandbox_step_result(Err(err))?;
                continue;
            }
            if self.pending_resume_close.is_some()
                || self.pending_provide_result.is_some()
                || self.pending_layer_build.is_some()
            {
                continue;
            }
            if self.discard.is_some() {
                let res = self.discard_step();
                self.handle_sandbox_step_result(res)?;
            } else if let Some(id) = self.ready.take() {
                let res = self.invoke_step(id);
                self.handle_sandbox_step_result(res)?;
            } else if self.failure.is_some() {
                let res = self.unwind_frame();
                self.handle_sandbox_step_result(res)?;
            } else if let Some(callee) = self.top.take() {
                let arg = self
                    .arguments
                    .pop_front()
                    .expect("top application has an argument");
                let res = self.apply_reg(callee, RegVal::Value(arg), End::Top, false);
                self.handle_sandbox_step_result(res)?;
            } else if !self.frames.is_empty() {
                let (code, pc) = {
                    let frame: &mut Frame = self.frames.last_mut().expect("running frame");
                    let at = frame.pc;
                    frame.pc += 1;
                    (frame.code, at)
                };
                let instr = &image.functions[code].instructions[pc];
                if let Some(t2) = self.native.as_mut() {
                    t2.counters.instructions_dispatched += 1;
                }
                let step_res = match self.step_at(code, pc, instr) {
                    Ok(()) => Ok(()),
                    Err(error) => match StepFailure::classify(error) {
                        StepFailure::Language(spec) => {
                            let span = image
                                .span(code, pc)
                                .or_else(|| self.last_defect_span.take());
                            self.last_defect_span = None;
                            self.raise_defect(spec.with_span(span))
                        }
                        StepFailure::Evaluator(err) => Err(err),
                    },
                };
                self.handle_sandbox_step_result(step_res)?;
            }
        }
    }
}
