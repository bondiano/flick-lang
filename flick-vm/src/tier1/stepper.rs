//! Steppable tier-1 execution for safe-point hot swaps and migrations.
//!
//! A [`SuspendedTier1`] owns its compiled [`Prepared`] image and live frame
//! stack without borrowing the session's [`Heap`] or [`SessionPersistentState`]
//! between steps. Hot swaps extend its [`Prepared`] image monotonically via
//! [`super::session::extend_prepared`] so frames already on the stack finish on
//! old code while subsequent `Instr::Global` reads observe swapped definitions.

use std::collections::BTreeSet;
use std::mem;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::sync::Arc;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;

use flick_core::ir::memory::{CodeId, Name, Program};

use crate::stdlib::ConsoleSink;
use crate::tier0::causes::StepFailure;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use crate::tier0::{ClosureParts, Value};
use crate::tier0::{
    Error, ExecutionReport, Heap, HostMode, LanguageExit, ProgramOutcome, SessionPersistentState,
};

use super::machine::{End, GlobalState, Machine, MainStage, RegVal};
use super::machine_fibers::FiberOutcome;
use super::machine_layers::{LayerBuildTarget, PendingProvideResult};
use super::opcode::{PrepareError, Prepared};
use super::session::{extend_prepared, load_persistent_into_machine, save_persistent_from_machine};
use super::stepper_pins::collect_pinned_codes;
use super::stepper_state::Tier1State;

fn take_initializing_globals(machine: &Machine<'_, '_>) -> Vec<Name> {
    machine
        .globals
        .iter()
        .enumerate()
        .filter(|(_, state)| matches!(state, GlobalState::Initializing))
        .map(|(idx, _)| machine.image.global_names[idx].clone())
        .collect()
}

/// Result of advancing a [`SuspendedTier1`] execution by up to `max_steps`.
#[derive(Debug)]
pub(crate) enum Tier1StepResult {
    Running { steps_taken: usize },
    Idle,
    Finished(ExecutionReport),
}

pub(super) enum StepLoopExit {
    Paused(usize),
    Idle,
    Finished(LanguageExit),
}

/// A paused tier-1 VM execution that survives across safe-point hot swaps and
/// state migrations without holding borrows into `VmSession`.
pub(crate) struct SuspendedTier1 {
    pub(super) image: Prepared,
    execution: usize,
    initializing_globals: Vec<Name>,
    pub(super) state: Tier1State,
}

impl SuspendedTier1 {
    /// Starts a new steppable tier-1 computation rooted at `entry`.
    pub(crate) fn start(
        heap: &mut Heap,
        image: Prepared,
        execution: usize,
        persistent: &mut SessionPersistentState,
        entry: &Name,
        fuel: u64,
        host_mode: HostMode,
    ) -> Result<Self, Error> {
        let entry_id = image
            .global_names
            .iter()
            .position(|n| n == entry)
            .ok_or_else(|| Error::UnknownGlobal(entry.clone()))?;
        let (state, initializing_globals) = {
            let mut machine =
                Machine::new(heap, &image, Vec::new(), fuel, host_mode, Vec::new(), false);
            machine.execution = execution;
            load_persistent_into_machine(&mut machine, persistent);
            if let Err(err) = machine.start_global_top(entry_id) {
                save_persistent_from_machine(&mut machine, persistent);
                let _ = machine.cleanup();
                return Err(err);
            }
            let init_globals = take_initializing_globals(&machine);
            save_persistent_from_machine(&mut machine, persistent);
            (Tier1State::from_machine(&mut machine), init_globals)
        };
        Ok(Self {
            image,
            execution,
            initializing_globals,
            state,
        })
    }

    /// Starts a cooperative tier-1 `main` execution (honoring `image.entry`,
    /// optional `image.root`, `program_args`, and `yield_on_idle`) for attach.
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    #[expect(clippy::too_many_arguments, reason = "cooperative main setup inputs")]
    pub(crate) fn start_main(
        heap: &mut Heap,
        image: Prepared,
        execution: usize,
        persistent: &mut SessionPersistentState,
        fuel: u64,
        host_mode: HostMode,
        program_args: Vec<String>,
        external_interrupt: Option<Arc<AtomicBool>>,
        console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    ) -> Result<Self, Error> {
        let (state, initializing_globals) = {
            let mut machine = Machine::new(
                heap,
                &image,
                Vec::new(),
                fuel,
                host_mode,
                program_args,
                true,
            );
            machine.execution = execution;
            machine.external_interrupt = external_interrupt;
            machine.yield_on_idle = true;
            machine.console_sink = console_sink;
            load_persistent_into_machine(&mut machine, persistent);
            if let Err(err) = machine.start_entry() {
                save_persistent_from_machine(&mut machine, persistent);
                let _ = machine.cleanup();
                return Err(err);
            }
            let init_globals = take_initializing_globals(&machine);
            save_persistent_from_machine(&mut machine, persistent);
            (Tier1State::from_machine(&mut machine), init_globals)
        };
        Ok(Self {
            image,
            execution,
            initializing_globals,
            state,
        })
    }

    /// Advances this computation by up to `max_steps` bytecode steps.
    pub(crate) fn step_n(
        &mut self,
        heap: &mut Heap,
        persistent: &mut SessionPersistentState,
        max_steps: usize,
    ) -> Tier1StepResult {
        self.step_n_with_sink(heap, persistent, max_steps, None)
    }

    /// Advances this computation by up to `max_steps` bytecode steps with an
    /// optional live [`ConsoleSink`].
    pub(crate) fn step_n_with_sink(
        &mut self,
        heap: &mut Heap,
        persistent: &mut SessionPersistentState,
        max_steps: usize,
        console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    ) -> Tier1StepResult {
        let image = &self.image;
        let state = &mut self.state;
        let mut machine = Machine::new(
            heap,
            image,
            Vec::new(),
            state.fuel,
            state.host_mode,
            Vec::new(),
            false,
        );
        machine.execution = self.execution;
        state.restore(&mut machine);
        machine.console_sink = console_sink;
        load_persistent_into_machine(&mut machine, persistent);
        for name in mem::take(&mut self.initializing_globals) {
            if let Some(idx) = image.global_names.iter().position(|n| n == &name)
                && matches!(machine.globals[idx], GlobalState::Empty)
            {
                machine.globals[idx] = GlobalState::Initializing;
            }
        }
        let res = machine.run_steps(max_steps);
        match res {
            Ok(StepLoopExit::Paused(steps_taken)) => {
                self.initializing_globals = take_initializing_globals(&machine);
                save_persistent_from_machine(&mut machine, persistent);
                state.capture(&mut machine);
                Tier1StepResult::Running { steps_taken }
            }
            Ok(StepLoopExit::Idle) => {
                self.initializing_globals = take_initializing_globals(&machine);
                save_persistent_from_machine(&mut machine, persistent);
                state.capture(&mut machine);
                Tier1StepResult::Idle
            }
            Ok(StepLoopExit::Finished(exit)) => {
                let outcome = match machine.report_exit(exit) {
                    Ok(o) => o,
                    Err(e) => ProgramOutcome::Fault(e),
                };
                save_persistent_from_machine(&mut machine, persistent);
                let outcome = if let Err(err) = machine.cleanup() {
                    let _ = outcome.release(machine.heap);
                    ProgramOutcome::Fault(err)
                } else {
                    outcome
                };
                Tier1StepResult::Finished(ExecutionReport {
                    outcome,
                    stdout: mem::take(&mut machine.stdout),
                    stderr: mem::take(&mut machine.stderr),
                })
            }
            Err(error) => {
                save_persistent_from_machine(&mut machine, persistent);
                let _ = machine.cleanup();
                Tier1StepResult::Finished(ExecutionReport {
                    outcome: ProgramOutcome::Fault(error),
                    stdout: mem::take(&mut machine.stdout),
                    stderr: mem::take(&mut machine.stderr),
                })
            }
        }
    }

    /// Returns `true` when any live `CodeId` in `extra_codes` is not yet compiled
    /// into this task's [`Prepared`] image.
    pub(crate) fn needs_code_extension(&self, extra_codes: &BTreeSet<CodeId>) -> bool {
        extra_codes
            .iter()
            .any(|code| !self.image.code_indices.contains_key(code))
    }

    /// Prepares a candidate extended [`Prepared`] image for a hot swap without
    /// mutating this task yet, so commit stays atomic.
    pub(crate) fn stage_hot_swap(
        &self,
        program: &Program,
        swapped: &[Name],
        extra_codes: &BTreeSet<CodeId>,
    ) -> Result<Prepared, PrepareError> {
        let mut candidate = self.image.clone();
        extend_prepared(&mut candidate, program, swapped, extra_codes)?;
        Ok(candidate)
    }

    /// Commits a pre-verified extended [`Prepared`] image onto this paused task
    /// and invalidates its per-task effect-handler lookup cache.
    /// Hands the native HTTP servers of this computation the new values of
    /// swapped handler bindings.
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) fn relink_host_handlers(
        &mut self,
        heap: &mut Heap,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        self.state.host_services.relink_http_handlers(heap, relinks)
    }

    pub(crate) fn commit_hot_swap(&mut self, extended: Prepared) {
        self.image = extended;
        self.state.handler_cache.clear();
        self.state.handler_epoch = self.state.next_handler_epoch;
        self.state.next_handler_epoch = self.state.next_handler_epoch.wrapping_add(1);
    }

    /// Returns all IR `CodeId`s currently pinned by suspended frames, unboxed
    /// static closures, handlers, continuations, generators, scopes, or parked
    /// fibers so retirement never reclaims active code.
    pub(crate) fn pinned_codes(&self) -> BTreeSet<CodeId> {
        collect_pinned_codes(&self.image, &self.state)
    }

    /// Aborts this suspended computation and releases all owned heap roots.
    pub(crate) fn abort(mut self, heap: &mut Heap) -> Result<(), Error> {
        let image = &self.image;
        let state = &mut self.state;
        let mut machine = Machine::new(
            heap,
            image,
            Vec::new(),
            state.fuel,
            state.host_mode,
            Vec::new(),
            false,
        );
        machine.execution = self.execution;
        state.restore(&mut machine);
        machine.globals.fill_with(|| GlobalState::Empty);
        machine.cleanup()
    }
}

impl Machine<'_, '_> {
    #[allow(clippy::too_many_lines)]
    pub(super) fn run_steps(&mut self, max_steps: usize) -> Result<StepLoopExit, Error> {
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
            self.fuel -= 1;
            steps_taken += 1;
            self.maybe_quantum_preempt()?;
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
