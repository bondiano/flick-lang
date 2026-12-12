//! Steppable Engine execution for safe-point hot swaps and migrations.
//!
//! A [`SuspendedEngine`] owns its compiled [`Prepared`] image and live frame
//! stack without borrowing the session's [`Heap`] or [`SessionPersistentState`]
//! between steps. Hot swaps extend its [`Prepared`] image monotonically via
//! [`super::session::extend_prepared`] so frames already on the stack finish on
//! old code while subsequent `Instr::Global` reads observe swapped definitions.

use std::collections::BTreeSet;
use std::mem;
use std::sync::Arc;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{CodeId, Name, Program};

use crate::debug::DebugRun;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use crate::reference::ClosureParts;
use crate::reference::Value;
use crate::reference::{
    Error, ExecutionReport, Heap, HostMode, LanguageExit, ProgramOutcome, SessionPersistentState,
};
use crate::stdlib::ConsoleSink;

use super::machine::{GlobalOrigin, GlobalState, Machine};
use super::machine_native::NativeRuntime;
use super::opcode::{PrepareError, Prepared};
use super::session::{extend_prepared, load_persistent_into_machine, save_persistent_from_machine};
use super::stepper_pins::collect_pinned_codes;
use super::stepper_state::EngineState;
use crate::engine::native::compiled::CompiledLoopTable;
use crate::engine::native::region::CompiledRegionModule;
use crate::engine::native::{BailoutHook, ExecutionCounters, RegionBailoutHook};

fn take_initializing_globals(machine: &Machine<'_, '_>) -> Vec<Name> {
    machine
        .globals
        .iter()
        .enumerate()
        .filter(|(_, state)| matches!(state, GlobalState::Initializing))
        .map(|(idx, _)| machine.image.global_names[idx].clone())
        .collect()
}

/// Result of advancing a [`SuspendedEngine`] execution by up to `max_steps`.
#[derive(Debug)]
pub(crate) enum EngineStepResult {
    Running { steps_taken: usize },
    Idle,
    Finished(ExecutionReport),
}

pub(super) enum StepLoopExit {
    Paused(usize),
    Idle,
    Finished(LanguageExit),
}

/// A paused Engine VM execution that survives across safe-point hot swaps and
/// state migrations without holding borrows into `VmSession`.
pub(crate) struct SuspendedEngine {
    pub(super) image: Prepared,
    execution: usize,
    initializing_globals: Vec<Name>,
    pub(super) state: EngineState,
    /// The debugger attached to this computation, if any.
    pub(crate) debug: Option<Box<DebugRun>>,
    /// Native loops and regions of a native computation.
    pub(crate) native: Option<NativeCode>,
    /// What its native code did so far.
    pub(crate) native_counters: ExecutionCounters,
}

/// The compiled native code a stepped native computation enters.
pub(crate) struct NativeCode {
    pub(crate) loops: Arc<CompiledLoopTable>,
    pub(crate) regions: Arc<CompiledRegionModule>,
}

impl SuspendedEngine {
    /// Starts a new steppable Engine computation of `entry`, applied to
    /// `arguments` when there are any.
    #[expect(clippy::too_many_arguments, reason = "stepped task setup inputs")]
    pub(crate) fn start(
        heap: &mut Heap,
        image: Prepared,
        execution: usize,
        persistent: &mut SessionPersistentState,
        entry: &Name,
        arguments: Vec<Value>,
        fuel: u64,
        host_mode: HostMode,
    ) -> Result<Self, Error> {
        let Some(entry_id) = image.global_names.iter().position(|n| n == entry) else {
            heap.drop_values(arguments)?;
            return Err(Error::UnknownGlobal(entry.clone()));
        };
        let (state, initializing_globals) = {
            let mut machine =
                Machine::new(heap, &image, arguments, fuel, host_mode, Vec::new(), false);
            machine.execution = execution;
            machine.global_origin = if persistent.globals.is_empty() {
                GlobalOrigin::Cold
            } else {
                GlobalOrigin::Warm
            };
            load_persistent_into_machine(&mut machine, persistent);
            if let Err(err) = machine.start_global_top(entry_id) {
                save_persistent_from_machine(&mut machine, persistent);
                let _ = machine.cleanup();
                return Err(err);
            }
            let init_globals = take_initializing_globals(&machine);
            save_persistent_from_machine(&mut machine, persistent);
            (EngineState::from_machine(&mut machine), init_globals)
        };
        Ok(Self {
            image,
            execution,
            initializing_globals,
            state,
            debug: None,
            native: None,
            native_counters: ExecutionCounters::default(),
        })
    }

    /// Starts a cooperative Engine `main` execution (honoring `image.entry`,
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
            machine.attn.set_external_interrupt(external_interrupt);
            machine.yield_on_idle = true;
            machine.console_sink = console_sink;
            machine.global_origin = if persistent.globals.is_empty() {
                GlobalOrigin::Cold
            } else {
                GlobalOrigin::Warm
            };
            load_persistent_into_machine(&mut machine, persistent);
            if let Err(err) = machine.start_entry() {
                save_persistent_from_machine(&mut machine, persistent);
                let _ = machine.cleanup();
                return Err(err);
            }
            let init_globals = take_initializing_globals(&machine);
            save_persistent_from_machine(&mut machine, persistent);
            (EngineState::from_machine(&mut machine), init_globals)
        };
        Ok(Self {
            image,
            execution,
            initializing_globals,
            state,
            debug: None,
            native: None,
            native_counters: ExecutionCounters::default(),
        })
    }

    /// Advances this computation by up to `max_steps` bytecode steps.
    pub(crate) fn step_n(
        &mut self,
        heap: &mut Heap,
        persistent: &mut SessionPersistentState,
        max_steps: usize,
    ) -> EngineStepResult {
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
    ) -> EngineStepResult {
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
        machine.attn.set_debug(self.debug.take());
        machine.native = self.native.as_ref().map(|native| {
            NativeRuntime::new(
                &native.loops,
                &native.regions,
                BailoutHook::None,
                RegionBailoutHook::None,
            )
        });
        load_persistent_into_machine(&mut machine, persistent);
        if let Err(err) = machine.link_native_ffi() {
            save_persistent_from_machine(&mut machine, persistent);
            let outcome = machine.finish(Err(err));
            return EngineStepResult::Finished(ExecutionReport {
                outcome,
                stdout: mem::take(&mut machine.stdout),
                stderr: mem::take(&mut machine.stderr),
            });
        }
        for name in mem::take(&mut self.initializing_globals) {
            if let Some(idx) = image.global_names.iter().position(|n| n == &name)
                && matches!(machine.globals[idx], GlobalState::Empty)
            {
                machine.globals[idx] = GlobalState::Initializing;
            }
        }
        let res = machine.run_steps(max_steps);
        self.debug = machine.attn.take_debug();
        if let Some(runtime) = machine.native.take() {
            self.native_counters.merge(&runtime.counters);
        }
        match res {
            Ok(StepLoopExit::Paused(steps_taken)) => {
                self.initializing_globals = take_initializing_globals(&machine);
                save_persistent_from_machine(&mut machine, persistent);
                state.capture(&mut machine);
                EngineStepResult::Running { steps_taken }
            }
            Ok(StepLoopExit::Idle) => {
                self.initializing_globals = take_initializing_globals(&machine);
                save_persistent_from_machine(&mut machine, persistent);
                state.capture(&mut machine);
                EngineStepResult::Idle
            }
            Ok(StepLoopExit::Finished(exit)) => {
                let outcome = match machine.report_exit(exit) {
                    Ok(o) => o,
                    Err(e) => ProgramOutcome::Fault(e),
                };
                save_persistent_from_machine(&mut machine, persistent);
                let norm_res = machine.normalize_session_closures();
                let outcome = if let Err(err) = norm_res.and_then(|()| machine.cleanup()) {
                    let _ = outcome.release(machine.heap);
                    ProgramOutcome::Fault(err)
                } else {
                    outcome
                };
                EngineStepResult::Finished(ExecutionReport {
                    outcome,
                    stdout: mem::take(&mut machine.stdout),
                    stderr: mem::take(&mut machine.stderr),
                })
            }
            Err(error) => {
                save_persistent_from_machine(&mut machine, persistent);
                let _ = machine.normalize_session_closures();
                let _ = machine.cleanup();
                EngineStepResult::Finished(ExecutionReport {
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
            .any(|&code| code < 0x8000_0000 && !self.image.code_indices.contains_key(&code))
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
        // Native code was compiled for the old image; bytecode runs the rest.
        self.native = None;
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

    /// Summarizes live OS host resources owned by this suspended computation.
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(crate) fn active_host_resources(&self) -> Vec<(String, String, String)> {
        self.state.host_services.active_resource_summaries()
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
