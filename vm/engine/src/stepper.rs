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

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_core::ClosureParts;
use flick_vm_core::Value;
use flick_vm_core::debug::DebugRun;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatVal};
use flick_vm_core::{Error, ExecutionReport, Heap};
use flick_vm_kernel::value::{KernelLanguageExit, KernelOutcome};
use flick_vm_stdlib::ConsoleSink;
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::session_types::SessionPersistentState;

use super::flat_cold_boundary::{
    export_outcome_with_seen, import_values_consuming, new_flat_heap_like,
};
use super::flat_persist_sync::{PersistSync, drop_flat_outcome, drop_flat_persistent_roots};
use super::machine::{GlobalState, Machine, SliceBudget};
use super::machine_native::NativeRuntime;
use super::opcode::{PrepareError, Prepared};
use super::session::extend_prepared;
use super::stepper_pins::collect_pinned_codes;
use super::stepper_state::EngineState;
use crate::native::compiled::CompiledLoopTable;
use crate::native::region::CompiledRegionModule;
use crate::native::{BailoutHook, ExecutionCounters, RegionBailoutHook};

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
pub enum EngineStepResult {
    Running { steps_taken: usize },
    Idle,
    Finished(ExecutionReport),
}

pub(super) enum StepLoopExit {
    Paused(usize),
    Idle,
    Finished(KernelLanguageExit<FlatVal, FlatCause>),
}

/// A paused Engine VM execution that survives across safe-point hot swaps and
/// state migrations without holding borrows into `VmSession`.
pub struct SuspendedEngine {
    pub(super) image: Prepared,
    execution: usize,
    initializing_globals: Vec<Name>,
    pub(super) flat_heap: Box<FlatHeap>,
    persist_sync: PersistSync,
    pub(super) state: EngineState,
    /// The debugger attached to this computation, if any.
    pub debug: Option<Box<DebugRun>>,
    /// Native loops and regions of a native computation.
    pub native: Option<NativeCode>,
    /// What its native code did so far.
    pub native_counters: ExecutionCounters,
}

/// The compiled native code a stepped native computation enters.
pub struct NativeCode {
    pub loops: Arc<CompiledLoopTable>,
    pub regions: Arc<CompiledRegionModule>,
}

impl SuspendedEngine {
    /// Starts a new steppable Engine computation of `entry`, applied to
    /// `arguments` when there are any.
    #[expect(clippy::too_many_arguments, reason = "stepped task setup inputs")]
    pub fn start(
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
        let mut flat_heap = Box::new(new_flat_heap_like(heap));
        let flat_args = match import_values_consuming(heap, &mut flat_heap, arguments) {
            Ok(args) => args,
            Err(err) => {
                let _ = flat_heap.finish();
                return Err(err);
            }
        };
        let mut persist_sync = PersistSync::default();
        let setup = {
            let mut machine = Machine::new(
                &mut flat_heap,
                &image,
                execution,
                flat_args,
                fuel,
                host_mode,
                Vec::new(),
                false,
            );
            machine.global_origin = if persistent.globals.is_empty() {
                super::machine::GlobalOrigin::Cold
            } else {
                super::machine::GlobalOrigin::Warm
            };
            machine.native_ffi = persistent.native_ffi.clone();
            #[cfg(feature = "vm-plugins")]
            machine.plugins.clone_from(&persistent.plugins);
            let res = persist_sync
                .sync_in_machine(heap, &mut machine, persistent)
                .and_then(|()| machine.start_global_top(entry_id));
            if let Err(err) = res {
                let _ = persist_sync.sync_out_machine(heap, &mut machine, persistent);
                drop_flat_persistent_roots(&mut machine);
                let _ = machine.cleanup();
                Err(err)
            } else {
                let _ = persist_sync.sync_out_machine(heap, &mut machine, persistent);
                let init_globals = take_initializing_globals(&machine);
                Ok((EngineState::from_machine(&mut machine), init_globals))
            }
        };
        let (state, initializing_globals) = match setup {
            Ok(s) => s,
            Err(err) => {
                if let Ok(stats) = flat_heap.finish() {
                    heap.merge_external_stats(&stats, flat_heap.peak_live_bytes());
                }
                return Err(err);
            }
        };
        Ok(Self {
            image,
            execution,
            initializing_globals,
            flat_heap,
            persist_sync,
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
    pub fn start_main(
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
        let mut flat_heap = Box::new(new_flat_heap_like(heap));
        let mut persist_sync = PersistSync::default();
        let setup = {
            let mut machine = Machine::new(
                &mut flat_heap,
                &image,
                execution,
                Vec::new(),
                fuel,
                host_mode,
                program_args,
                true,
            );
            machine.attn.set_external_interrupt(external_interrupt);
            machine.yield_on_idle = true;
            machine.console_sink = console_sink;
            machine.global_origin = if persistent.globals.is_empty() {
                super::machine::GlobalOrigin::Cold
            } else {
                super::machine::GlobalOrigin::Warm
            };
            machine.native_ffi = persistent.native_ffi.clone();
            #[cfg(feature = "vm-plugins")]
            machine.plugins.clone_from(&persistent.plugins);
            let res = persist_sync
                .sync_in_machine(heap, &mut machine, persistent)
                .and_then(|()| machine.start_entry());
            if let Err(err) = res {
                let _ = persist_sync.sync_out_machine(heap, &mut machine, persistent);
                drop_flat_persistent_roots(&mut machine);
                let _ = machine.cleanup();
                Err(err)
            } else {
                let _ = persist_sync.sync_out_machine(heap, &mut machine, persistent);
                let init_globals = take_initializing_globals(&machine);
                Ok((EngineState::from_machine(&mut machine), init_globals))
            }
        };
        let (state, initializing_globals) = match setup {
            Ok(s) => s,
            Err(err) => {
                if let Ok(stats) = flat_heap.finish() {
                    heap.merge_external_stats(&stats, flat_heap.peak_live_bytes());
                }
                return Err(err);
            }
        };
        Ok(Self {
            image,
            execution,
            initializing_globals,
            flat_heap,
            persist_sync,
            state,
            debug: None,
            native: None,
            native_counters: ExecutionCounters::default(),
        })
    }

    /// Advances this computation by up to `max_steps` bytecode steps.
    pub fn step_n(
        &mut self,
        heap: &mut Heap,
        persistent: &mut SessionPersistentState,
        max_steps: usize,
    ) -> EngineStepResult {
        self.step_n_with_sink(heap, persistent, max_steps, None)
    }

    /// Advances this computation by up to `max_steps` bytecode steps with an
    /// optional live [`ConsoleSink`].
    #[expect(
        clippy::too_many_lines,
        reason = "stepper loop handles host calls, interrupts, yield, and finish"
    )]
    pub fn step_n_with_sink(
        &mut self,
        heap: &mut Heap,
        persistent: &mut SessionPersistentState,
        max_steps: usize,
        console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    ) -> EngineStepResult {
        enum StepOutcome {
            Running { steps_taken: usize },
            Idle,
            Finished(KernelOutcome<FlatVal, FlatCause>, String, String),
        }
        let image = &self.image;
        let state = &mut self.state;
        let step_out = {
            let mut machine = Machine::new(
                &mut self.flat_heap,
                image,
                self.execution,
                Vec::new(),
                state.fuel,
                state.host_mode,
                Vec::new(),
                false,
            );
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
            let init_res = self
                .persist_sync
                .sync_in_machine(heap, &mut machine, persistent)
                .and_then(|()| machine.link_native_ffi());
            if let Err(err) = init_res {
                let _ = self
                    .persist_sync
                    .sync_out_machine(heap, &mut machine, persistent);
                drop_flat_persistent_roots(&mut machine);
                let outcome = machine.finish(Err(err));
                StepOutcome::Finished(
                    outcome,
                    mem::take(&mut machine.stdout),
                    mem::take(&mut machine.stderr),
                )
            } else {
                for name in mem::take(&mut self.initializing_globals) {
                    if let Some(idx) = image.global_names.iter().position(|n| n == &name)
                        && matches!(machine.globals[idx], GlobalState::Empty)
                    {
                        machine.globals[idx] = GlobalState::Initializing;
                    }
                }
                // native code counts what it does against the step too
                machine.slice_budget = SliceBudget::Active {
                    remaining: max_steps as u64,
                    yielded: false,
                };
                let res = machine.run_steps(max_steps);
                self.debug = machine.attn.take_debug();
                if let Some(runtime) = machine.native.take() {
                    self.native_counters.merge(&runtime.counters);
                }
                match res {
                    Ok(StepLoopExit::Paused(steps_taken)) => {
                        self.initializing_globals = take_initializing_globals(&machine);
                        let _ = self
                            .persist_sync
                            .sync_out_machine(heap, &mut machine, persistent);
                        state.capture(&mut machine);
                        StepOutcome::Running { steps_taken }
                    }
                    Ok(StepLoopExit::Idle) => {
                        self.initializing_globals = take_initializing_globals(&machine);
                        let _ = self
                            .persist_sync
                            .sync_out_machine(heap, &mut machine, persistent);
                        state.capture(&mut machine);
                        StepOutcome::Idle
                    }
                    Ok(StepLoopExit::Finished(exit)) => {
                        let outcome = match machine.report_exit(exit) {
                            Ok(o) => o,
                            Err(e) => KernelOutcome::Fault(e),
                        };
                        let sync_res =
                            self.persist_sync
                                .sync_out_machine(heap, &mut machine, persistent);
                        let norm_res = machine.normalize_session_closures();
                        drop_flat_persistent_roots(&mut machine);
                        let outcome = if let Err(err) =
                            sync_res.and(norm_res).and_then(|()| machine.cleanup())
                        {
                            drop_flat_outcome(machine.heap, outcome);
                            KernelOutcome::Fault(err)
                        } else {
                            outcome
                        };
                        StepOutcome::Finished(
                            outcome,
                            mem::take(&mut machine.stdout),
                            mem::take(&mut machine.stderr),
                        )
                    }
                    Err(error) => {
                        let _ = self
                            .persist_sync
                            .sync_out_machine(heap, &mut machine, persistent);
                        let _ = machine.normalize_session_closures();
                        drop_flat_persistent_roots(&mut machine);
                        let _ = machine.cleanup();
                        StepOutcome::Finished(
                            KernelOutcome::Fault(error),
                            mem::take(&mut machine.stdout),
                            mem::take(&mut machine.stderr),
                        )
                    }
                }
            }
        };
        match step_out {
            StepOutcome::Running { steps_taken } => EngineStepResult::Running { steps_taken },
            StepOutcome::Idle => EngineStepResult::Idle,
            StepOutcome::Finished(k_outcome, stdout, stderr) => {
                let state = self.persist_sync.build_out_state(heap);
                let outcome = export_outcome_with_seen(&mut self.flat_heap, heap, k_outcome, state);
                let finished_flat = mem::replace(&mut self.flat_heap, Box::new(FlatHeap::new()));
                let peak = finished_flat.peak_live_bytes();
                if let Ok(stats) = finished_flat.finish() {
                    heap.merge_external_stats(&stats, peak);
                }
                EngineStepResult::Finished(ExecutionReport {
                    outcome,
                    stdout,
                    stderr,
                })
            }
        }
    }

    /// Returns `true` when any live `CodeId` in `extra_codes` is not yet compiled
    /// into this task's [`Prepared`] image.
    pub fn needs_code_extension(&self, extra_codes: &BTreeSet<CodeId>) -> bool {
        extra_codes
            .iter()
            .any(|&code| code < 0x8000_0000 && !self.image.code_indices.contains_key(&code))
    }

    /// Prepares a candidate extended [`Prepared`] image for a hot swap without
    /// mutating this task yet, so commit stays atomic.
    pub fn stage_hot_swap(
        &self,
        program: &Program,
        swapped: &[Name],
        extra_codes: &BTreeSet<CodeId>,
    ) -> Result<Prepared, PrepareError> {
        let mut candidate = self.image.clone();
        extend_prepared(&mut candidate, program, swapped, extra_codes)?;
        Ok(candidate)
    }

    /// Hands the native HTTP servers of this computation the new values of
    /// swapped handler bindings.
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub fn relink_host_handlers(
        &mut self,
        heap: &Heap,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        self.persist_sync.relink_host_handlers(
            heap,
            &mut self.flat_heap,
            &mut self.state.host_services,
            self.state.host_cold_heap.as_deref_mut(),
            &mut self.state.host_cold_owned,
            &mut self.state.host_cold_reverse,
            relinks,
        )
    }

    pub fn commit_hot_swap(&mut self, extended: Prepared) {
        if let Some(native) = &mut self.native {
            // the native code there is belongs to the old image
            *native = NativeCode {
                loops: Arc::default(),
                regions: Arc::new(CompiledRegionModule::compile_when_hot(&Arc::new(
                    extended.clone(),
                ))),
            };
        }
        self.image = extended;
        self.state.handler_cache.clear();
        self.state.handler_epoch = self.state.next_handler_epoch;
        self.state.next_handler_epoch = self.state.next_handler_epoch.wrapping_add(1);
    }

    /// Returns all IR `CodeId`s currently pinned by suspended frames, unboxed
    /// static closures, handlers, continuations, generators, scopes, or parked
    /// fibers so retirement never reclaims active code.
    pub fn pinned_codes(&self) -> BTreeSet<CodeId> {
        collect_pinned_codes(&self.image, &self.state)
    }

    /// Summarizes live OS host resources owned by this suspended computation.
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub fn active_host_resources(&self) -> Vec<(String, String, String)> {
        self.state.host_services.active_resource_summaries()
    }

    /// Aborts this suspended computation and releases all owned heap roots.
    pub fn abort(mut self, heap: &mut Heap) -> Result<(), Error> {
        let res = {
            let image = &self.image;
            let state = &mut self.state;
            let mut machine = Machine::new(
                &mut self.flat_heap,
                image,
                self.execution,
                Vec::new(),
                state.fuel,
                state.host_mode,
                Vec::new(),
                false,
            );
            state.restore(&mut machine);
            drop_flat_persistent_roots(&mut machine);
            machine.cleanup()
        };
        let peak = self.flat_heap.peak_live_bytes();
        let stats = self.flat_heap.finish()?;
        heap.merge_external_stats(&stats, peak);
        res
    }
}
