//! Cooperative fuel-sliced Engine / native execution for [`crate::session::VmSession`].
//!
//! Mirrors `reference::program::stepper` (`start_session_eval`, `step_session_eval`,
//! `abandon_session_eval`) while executing on Engine register bytecode plus
//! native WebAssembly integer loops and pure regions.

use std::collections::BTreeSet;
use std::mem;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{CodeId, Name};

use crate::native::{BailoutHook, ExecutionCounters, RegionBailoutHook};
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatVal};
use flick_vm_core::sandbox::SandboxConfig;
use flick_vm_core::{Error, ExecutionReport, Heap, ProgramOutcome, Value};
use flick_vm_kernel::value::{KernelLanguageExit, KernelOutcome};
use flick_vm_kernel::{SandboxAbort, SandboxRuntime};
use flick_vm_stdlib::HostCallbacks;
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::session_types::{SessionPersistentState, SessionStepStatus};

use super::flat_cold_boundary::{export_outcome_with_seen, new_flat_heap_like};
use super::flat_persist_sync::PersistSync;
use super::machine::{End, Machine, MainStage, SliceBudget};
use super::machine_native::NativeRuntime;
use super::opcode::Prepared;
use super::profile::is_engine_awaitable_task;
use super::session_step_loop::{
    finish_session_machine, restore_initializing_globals, take_initializing_globals,
};
use super::stepper::NativeCode;
use super::stepper_pins::collect_pinned_codes;
use super::stepper_state::EngineState;

/// Configuration for starting a cooperative Engine/native session evaluation.
pub struct EngineSessionStartSpec<'a> {
    pub entry: &'a Name,
    pub await_task: bool,
    pub main_protocol: bool,
    pub root_layer: Option<&'a Value>,
    pub provided_layers: &'a [Value],
    pub fuel: u64,
    pub host_mode: HostMode,
    pub program_args: &'a [String],
    pub external_interrupt: Option<Arc<AtomicBool>>,
    pub sandbox: &'a SandboxConfig,
    pub rollback_module: Option<String>,
    pub native: Option<NativeCode>,
    pub region_hook: RegionBailoutHook,
}

/// Outcome of advancing a [`SuspendedSessionEngine`] by one bounded fuel slice.
pub struct EngineSliceOutcome {
    pub status: SessionStepStatus,
    pub counters: Option<ExecutionCounters>,
}

pub(super) enum SliceExit {
    Yielded,
    Completed(KernelLanguageExit<FlatVal, FlatCause>),
}

/// Suspended cooperative Engine / native evaluation owned by `VmSession`.
pub struct SuspendedSessionEngine {
    image: Arc<Prepared>,
    native: Option<NativeCode>,
    region_hook: RegionBailoutHook,
    execution: usize,
    initializing_globals: Vec<Name>,
    flat_heap: Box<FlatHeap>,
    persist_sync: PersistSync,
    state: EngineState,
    sandbox: SandboxRuntime,
    await_task: bool,
    awaiting_task: bool,
    pub rollback_module: Option<String>,
    prev_alloc_module: Option<String>,
    native_counters: ExecutionCounters,
}

impl SuspendedSessionEngine {
    /// Starts a cooperative Engine / native evaluation ready for bounded slices.
    pub fn start<'h>(
        heap: &'h mut Heap,
        image: Arc<Prepared>,
        execution: usize,
        persistent: &mut SessionPersistentState,
        spec: EngineSessionStartSpec<'_>,
        host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
    ) -> Result<Box<Self>, Box<ExecutionReport>> {
        let Some(entry_id) = image.global_names.iter().position(|n| n == spec.entry) else {
            return Err(Box::new(ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::UnknownGlobal(spec.entry.clone())),
                stdout: String::new(),
                stderr: String::new(),
            }));
        };
        let mut flat_heap = Box::new(new_flat_heap_like(heap));
        let prev_alloc_module = Some(spec.entry.module.clone());
        let _ = flat_heap.set_allocation_module(Some(&spec.entry.module));
        let mut persist_sync = PersistSync::default();
        let setup = {
            let mut machine = Machine::new(
                &mut flat_heap,
                &image,
                Vec::new(),
                spec.fuel,
                spec.host_mode,
                spec.program_args.to_vec(),
                false,
            );
            machine.set_execution(execution);
            machine.main_stage = if spec.main_protocol {
                MainStage::Function
            } else {
                MainStage::Done
            };
            machine.host_callbacks = host_callbacks;
            machine.attn.set_external_interrupt(spec.external_interrupt);
            machine.configure_sandbox(spec.sandbox);
            machine.native_ffi = persistent.native_ffi.clone();
            #[cfg(feature = "vm-plugins")]
            {
                machine.plugins = persistent.plugins.clone();
            }

            let setup_res = persist_sync
                .sync_in_machine(heap, &mut machine, persistent)
                .and_then(|()| machine.link_native_ffi())
                .and_then(|()| {
                    machine.install_session_context(heap, spec.root_layer, spec.provided_layers)
                })
                .and_then(|()| machine.start_global_top(entry_id));
            if let Err(err) = setup_res {
                let k_outcome = finish_session_machine(
                    &mut machine,
                    heap,
                    &mut persist_sync,
                    Err(err),
                    persistent,
                );
                machine.heap.restore_allocation_module(None);
                Err((k_outcome, machine.stdout, machine.stderr))
            } else {
                let init_globals = take_initializing_globals(&machine);
                let _ = persist_sync.sync_out_machine(heap, &mut machine, persistent);
                let captured_state = EngineState::from_machine(&mut machine);
                let captured_sandbox = mem::take(&mut machine.sandbox);
                Ok((captured_state, captured_sandbox, init_globals))
            }
        };
        let (state, sandbox, initializing_globals) = match setup {
            Ok(ok) => ok,
            Err((k_outcome, stdout, stderr)) => {
                let out_st = persist_sync.build_out_state(heap);
                let outcome = export_outcome_with_seen(&mut flat_heap, heap, k_outcome, out_st);
                let peak = flat_heap.peak_live_bytes();
                if let Ok(stats) = flat_heap.finish() {
                    heap.merge_external_stats(&stats, peak);
                }
                return Err(Box::new(ExecutionReport {
                    outcome,
                    stdout,
                    stderr,
                }));
            }
        };

        Ok(Box::new(Self {
            image,
            native: spec.native,
            region_hook: spec.region_hook,
            execution,
            initializing_globals,
            flat_heap,
            persist_sync,
            state,
            sandbox,
            await_task: !spec.main_protocol && spec.await_task,
            awaiting_task: false,
            rollback_module: spec.rollback_module,
            prev_alloc_module,
            native_counters: ExecutionCounters::default(),
        }))
    }

    #[must_use]
    pub fn stdout(&self) -> &str {
        &self.state.stdout
    }

    #[must_use]
    pub fn stderr(&self) -> &str {
        &self.state.stderr
    }

    #[must_use]
    pub fn pinned_codes(&self) -> BTreeSet<CodeId> {
        collect_pinned_codes(&self.image, &self.state)
    }

    /// Advances this evaluation by at most `slice_fuel` steps.
    ///
    /// Returns `(Some(self), outcome)` when yielded and `(None, outcome)` when finished.
    #[expect(
        clippy::too_many_lines,
        reason = "restores state, drives cooperative slice + optional task await, and captures/finishes"
    )]
    pub fn step_slice<'h>(
        mut self: Box<Self>,
        heap: &'h mut Heap,
        persistent: &mut SessionPersistentState,
        slice_fuel: u64,
        host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
    ) -> (Option<Box<Self>>, EngineSliceOutcome) {
        type SliceFinished = (
            KernelOutcome<FlatVal, FlatCause>,
            Option<ExecutionCounters>,
            String,
            String,
        );
        enum SliceControl {
            Yielded { fuel_used: u64 },
            Finished(Box<SliceFinished>),
        }
        let image = Arc::clone(&self.image);
        let control = {
            let mut machine = Machine::new(
                &mut self.flat_heap,
                &image,
                Vec::new(),
                self.state.fuel,
                self.state.host_mode,
                Vec::new(),
                false,
            );
            machine.set_execution(self.execution);
            self.state.restore(&mut machine);
            machine.sandbox = mem::take(&mut self.sandbox);
            machine.update_sandbox_attention();
            machine.host_callbacks = host_callbacks;
            machine.native = self.native.as_ref().map(|native| {
                NativeRuntime::new(
                    &native.loops,
                    &native.regions,
                    BailoutHook::None,
                    self.region_hook,
                )
            });
            let sync_res = self
                .persist_sync
                .sync_in_machine(heap, &mut machine, persistent);
            restore_initializing_globals(&mut machine, mem::take(&mut self.initializing_globals));

            let (slice_res, fuel_used) = if let Err(err) = sync_res {
                (Err(err), 0)
            } else {
                let res = machine.run_slice(slice_fuel);
                let remaining_after = match mem::take(&mut machine.slice_budget) {
                    SliceBudget::Active { remaining, .. } => remaining,
                    SliceBudget::Unbounded => 0,
                };
                (res, slice_fuel.saturating_sub(remaining_after))
            };

            let mut total_used = fuel_used;
            let finished_result: Option<Result<KernelLanguageExit<FlatVal, FlatCause>, Error>> =
                match slice_res {
                    Ok(SliceExit::Yielded) => None,
                    Ok(SliceExit::Completed(exit)) => {
                        if self.await_task && !self.awaiting_task {
                            match exit {
                                KernelLanguageExit::Success(val) => {
                                    if is_engine_awaitable_task(machine.heap, val) {
                                        self.awaiting_task = true;
                                        match machine.await_task_reg(val, End::Top) {
                                            Ok(()) => {
                                                let rem = slice_fuel.saturating_sub(fuel_used);
                                                if rem == 0 {
                                                    None
                                                } else {
                                                    let res2 = machine.run_slice(rem);
                                                    let left_after2 = match mem::take(
                                                        &mut machine.slice_budget,
                                                    ) {
                                                        SliceBudget::Active {
                                                            remaining, ..
                                                        } => remaining,
                                                        SliceBudget::Unbounded => 0,
                                                    };
                                                    total_used = fuel_used.saturating_add(
                                                        rem.saturating_sub(left_after2),
                                                    );
                                                    match res2 {
                                                        Ok(SliceExit::Yielded) => None,
                                                        Ok(SliceExit::Completed(exit2)) => {
                                                            Some(Ok(exit2))
                                                        }
                                                        Err(err) => Some(Err(err)),
                                                    }
                                                }
                                            }
                                            Err(err) => Some(Err(err)),
                                        }
                                    } else {
                                        Some(Ok(KernelLanguageExit::Success(val)))
                                    }
                                }
                                KernelLanguageExit::Failure(cause) => {
                                    Some(Ok(KernelLanguageExit::Failure(cause)))
                                }
                            }
                        } else {
                            Some(Ok(exit))
                        }
                    }
                    Err(err) => Some(Err(err)),
                };

            self.native_counters.merge(&machine.take_counters());
            if let Some(final_res) = finished_result {
                let counters = self.native.is_some().then(|| self.native_counters.clone());
                let outcome = finish_session_machine(
                    &mut machine,
                    heap,
                    &mut self.persist_sync,
                    final_res,
                    persistent,
                );
                machine
                    .heap
                    .restore_allocation_module(self.prev_alloc_module.take());
                SliceControl::Finished(Box::new((
                    outcome,
                    counters,
                    mem::take(&mut machine.stdout),
                    mem::take(&mut machine.stderr),
                )))
            } else {
                self.initializing_globals = take_initializing_globals(&machine);
                let _ = self
                    .persist_sync
                    .sync_out_machine(heap, &mut machine, persistent);
                self.sandbox = mem::take(&mut machine.sandbox);
                self.state.capture(&mut machine);
                SliceControl::Yielded {
                    fuel_used: total_used,
                }
            }
        };

        match control {
            SliceControl::Yielded { fuel_used } => (
                Some(self),
                EngineSliceOutcome {
                    status: SessionStepStatus::Yielded { fuel_used },
                    counters: None,
                },
            ),
            SliceControl::Finished(finished) => {
                let (k_outcome, counters, stdout, stderr) = *finished;
                let mut finished_flat =
                    mem::replace(&mut self.flat_heap, Box::new(FlatHeap::new()));
                let out_st = self.persist_sync.build_out_state(heap);
                let outcome = export_outcome_with_seen(&mut finished_flat, heap, k_outcome, out_st);
                let peak = finished_flat.peak_live_bytes();
                if let Ok(stats) = finished_flat.finish() {
                    heap.merge_external_stats(&stats, peak);
                }
                (
                    None,
                    EngineSliceOutcome {
                        status: SessionStepStatus::Finished(ExecutionReport {
                            outcome,
                            stdout,
                            stderr,
                        }),
                        counters,
                    },
                )
            }
        }
    }

    /// Abandons this evaluation, unwinding open scopes in LIFO order under
    /// bounded grace fuel and releasing all execution roots cleanly.
    pub fn abandon<'h>(
        mut self: Box<Self>,
        heap: &'h mut Heap,
        persistent: &mut SessionPersistentState,
        host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
    ) -> ExecutionReport {
        let image = Arc::clone(&self.image);
        let (k_outcome, stdout, stderr) = {
            let mut machine = Machine::new(
                &mut self.flat_heap,
                &image,
                Vec::new(),
                self.state.fuel,
                self.state.host_mode,
                Vec::new(),
                false,
            );
            machine.set_execution(self.execution);
            self.state.restore(&mut machine);
            machine.sandbox = mem::take(&mut self.sandbox);
            machine.update_sandbox_attention();
            machine.host_callbacks = host_callbacks;
            let sync_res = self
                .persist_sync
                .sync_in_machine(heap, &mut machine, persistent);
            restore_initializing_globals(&mut machine, mem::take(&mut self.initializing_globals));

            let unwind_res = sync_res
                .and_then(|()| machine.begin_sandbox_unwind(SandboxAbort::Abandoned))
                .and_then(|()| machine.run());
            let outcome = finish_session_machine(
                &mut machine,
                heap,
                &mut self.persist_sync,
                unwind_res,
                persistent,
            );
            machine
                .heap
                .restore_allocation_module(self.prev_alloc_module.take());
            (
                outcome,
                mem::take(&mut machine.stdout),
                mem::take(&mut machine.stderr),
            )
        };
        let out_st = self.persist_sync.build_out_state(heap);
        let outcome = export_outcome_with_seen(&mut self.flat_heap, heap, k_outcome, out_st);
        let peak = self.flat_heap.peak_live_bytes();
        if let Ok(stats) = self.flat_heap.finish() {
            heap.merge_external_stats(&stats, peak);
        }
        ExecutionReport {
            outcome,
            stdout,
            stderr,
        }
    }
}
