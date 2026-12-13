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

use crate::engine::native::{BailoutHook, ExecutionCounters, RegionBailoutHook};
use crate::reference::{
    Data, Error, ExecutionReport, Heap, HostMode, LanguageExit, ProgramOutcome,
    SessionPersistentState, SessionStepStatus, Value,
};
use crate::sandbox::SandboxConfig;
use crate::stdlib::HostCallbacks;

use super::machine::{End, GlobalState, Machine, MainStage, RegVal, SliceBudget};
use super::machine_layers::{MemoRestore, Provider};
use super::machine_native::NativeRuntime;
use super::machine_sandbox::{SandboxAbort, SandboxRuntime};
use super::opcode::Prepared;
use super::session::{load_persistent_into_machine, save_persistent_from_machine};
use super::stepper::NativeCode;
use super::stepper_pins::collect_pinned_codes;
use super::stepper_state::EngineState;

/// Configuration for starting a cooperative Engine/native session evaluation.
pub(crate) struct EngineSessionStartSpec<'a> {
    pub(crate) entry: &'a Name,
    pub(crate) await_task: bool,
    pub(crate) main_protocol: bool,
    pub(crate) root_layer: Option<&'a Value>,
    pub(crate) provided_layers: &'a [Value],
    pub(crate) fuel: u64,
    pub(crate) host_mode: HostMode,
    pub(crate) program_args: &'a [String],
    pub(crate) external_interrupt: Option<Arc<AtomicBool>>,
    pub(crate) sandbox: &'a SandboxConfig,
    pub(crate) rollback_module: Option<String>,
    pub(crate) native: Option<NativeCode>,
    pub(crate) region_hook: RegionBailoutHook,
}

/// Outcome of advancing a [`SuspendedSessionEngine`] by one bounded fuel slice.
pub(crate) struct EngineSliceOutcome {
    pub(crate) status: SessionStepStatus,
    pub(crate) counters: Option<ExecutionCounters>,
}

pub(super) enum SliceExit {
    Yielded,
    Completed(LanguageExit),
}

/// Suspended cooperative Engine / native evaluation owned by `VmSession`.
pub(crate) struct SuspendedSessionEngine {
    image: Arc<Prepared>,
    native: Option<NativeCode>,
    region_hook: RegionBailoutHook,
    execution: usize,
    initializing_globals: Vec<Name>,
    state: EngineState,
    sandbox: SandboxRuntime,
    await_task: bool,
    awaiting_task: bool,
    pub(crate) rollback_module: Option<String>,
    prev_alloc_module: Option<u32>,
    native_counters: ExecutionCounters,
}

impl SuspendedSessionEngine {
    /// Starts a cooperative Engine / native evaluation ready for bounded slices.
    pub(crate) fn start<'h>(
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
        let prev_alloc_module = heap.set_allocation_module(Some(&spec.entry.module));
        let (state, sandbox, initializing_globals) = {
            let mut machine = Machine::new(
                heap,
                &image,
                Vec::new(),
                spec.fuel,
                spec.host_mode,
                spec.program_args.to_vec(),
                false,
            );
            machine.execution = execution;
            machine.main_stage = if spec.main_protocol {
                MainStage::Function
            } else {
                MainStage::Done
            };
            machine.host_callbacks = host_callbacks;
            machine.attn.set_external_interrupt(spec.external_interrupt);
            machine.configure_sandbox(spec.sandbox);
            load_persistent_into_machine(&mut machine, persistent);

            let setup_res = machine
                .link_native_ffi()
                .and_then(|()| {
                    machine.install_session_context(spec.root_layer, spec.provided_layers)
                })
                .and_then(|()| machine.start_global_top(entry_id));
            if let Err(err) = setup_res {
                let outcome = finish_session_machine(&mut machine, Err(err), persistent);
                machine.heap.restore_allocation_module(prev_alloc_module);
                return Err(Box::new(ExecutionReport {
                    outcome,
                    stdout: machine.stdout,
                    stderr: machine.stderr,
                }));
            }
            let init_globals = take_initializing_globals(&machine);
            save_persistent_from_machine(&mut machine, persistent);
            let captured_state = EngineState::from_machine(&mut machine);
            let captured_sandbox = mem::take(&mut machine.sandbox);
            (captured_state, captured_sandbox, init_globals)
        };

        Ok(Box::new(Self {
            image,
            native: spec.native,
            region_hook: spec.region_hook,
            execution,
            initializing_globals,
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
    pub(crate) fn stdout(&self) -> &str {
        &self.state.stdout
    }

    #[must_use]
    pub(crate) fn stderr(&self) -> &str {
        &self.state.stderr
    }

    #[must_use]
    pub(crate) fn pinned_codes(&self) -> BTreeSet<CodeId> {
        collect_pinned_codes(&self.image, &self.state)
    }

    /// Advances this evaluation by at most `slice_fuel` steps.
    ///
    /// Returns `(Some(self), outcome)` when yielded and `(None, outcome)` when finished.
    #[expect(
        clippy::too_many_lines,
        reason = "restores state, drives cooperative slice + optional task await, and captures/finishes"
    )]
    pub(crate) fn step_slice<'h>(
        mut self: Box<Self>,
        heap: &'h mut Heap,
        persistent: &mut SessionPersistentState,
        slice_fuel: u64,
        host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
    ) -> (Option<Box<Self>>, EngineSliceOutcome) {
        let image = Arc::clone(&self.image);
        let mut machine = Machine::new(
            heap,
            &image,
            Vec::new(),
            self.state.fuel,
            self.state.host_mode,
            Vec::new(),
            false,
        );
        machine.execution = self.execution;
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
        load_persistent_into_machine(&mut machine, persistent);
        restore_initializing_globals(&mut machine, mem::take(&mut self.initializing_globals));

        let slice_res = machine.run_slice(slice_fuel);
        let remaining_after = match mem::take(&mut machine.slice_budget) {
            SliceBudget::Active { remaining, .. } => remaining,
            SliceBudget::Unbounded => 0,
        };
        let fuel_used = slice_fuel.saturating_sub(remaining_after);

        let finished_result: Option<Result<LanguageExit, Error>> = match slice_res {
            Ok(SliceExit::Yielded) => {
                if let Some(runtime) = machine.native.take() {
                    self.native_counters.merge(&runtime.counters);
                }
                self.initializing_globals = take_initializing_globals(&machine);
                save_persistent_from_machine(&mut machine, persistent);
                self.sandbox = mem::take(&mut machine.sandbox);
                self.state.capture(&mut machine);
                return (
                    Some(self),
                    EngineSliceOutcome {
                        status: SessionStepStatus::Yielded { fuel_used },
                        counters: None,
                    },
                );
            }
            Ok(SliceExit::Completed(exit)) => {
                if self.await_task && !self.awaiting_task {
                    match exit {
                        LanguageExit::Success(val) => match is_awaitable_task(machine.heap, &val) {
                            Ok(true) => {
                                self.awaiting_task = true;
                                match machine.await_task_reg(RegVal::from_value(val), End::Top) {
                                    Ok(()) => {
                                        let rem = slice_fuel.saturating_sub(fuel_used);
                                        if rem == 0 {
                                            if let Some(runtime) = machine.native.take() {
                                                self.native_counters.merge(&runtime.counters);
                                            }
                                            self.initializing_globals =
                                                take_initializing_globals(&machine);
                                            save_persistent_from_machine(&mut machine, persistent);
                                            self.sandbox = mem::take(&mut machine.sandbox);
                                            self.state.capture(&mut machine);
                                            return (
                                                Some(self),
                                                EngineSliceOutcome {
                                                    status: SessionStepStatus::Yielded {
                                                        fuel_used,
                                                    },
                                                    counters: None,
                                                },
                                            );
                                        }
                                        let res2 = machine.run_slice(rem);
                                        let left_after2 = match mem::take(&mut machine.slice_budget)
                                        {
                                            SliceBudget::Active { remaining, .. } => remaining,
                                            SliceBudget::Unbounded => 0,
                                        };
                                        let used2 = rem.saturating_sub(left_after2);
                                        match res2 {
                                            Ok(SliceExit::Yielded) => {
                                                if let Some(runtime) = machine.native.take() {
                                                    self.native_counters.merge(&runtime.counters);
                                                }
                                                self.initializing_globals =
                                                    take_initializing_globals(&machine);
                                                save_persistent_from_machine(
                                                    &mut machine,
                                                    persistent,
                                                );
                                                self.sandbox = mem::take(&mut machine.sandbox);
                                                self.state.capture(&mut machine);
                                                return (
                                                    Some(self),
                                                    EngineSliceOutcome {
                                                        status: SessionStepStatus::Yielded {
                                                            fuel_used: fuel_used
                                                                .saturating_add(used2),
                                                        },
                                                        counters: None,
                                                    },
                                                );
                                            }
                                            Ok(SliceExit::Completed(exit2)) => Some(Ok(exit2)),
                                            Err(err) => Some(Err(err)),
                                        }
                                    }
                                    Err(err) => Some(Err(err)),
                                }
                            }
                            Ok(false) => Some(Ok(LanguageExit::Success(val))),
                            Err(err) => {
                                let _ = machine.heap.drop_value(val);
                                Some(Err(err))
                            }
                        },
                        LanguageExit::Failure(cause) => Some(Ok(LanguageExit::Failure(cause))),
                    }
                } else {
                    Some(Ok(exit))
                }
            }
            Err(err) => Some(Err(err)),
        };

        if let Some(runtime) = machine.native.take() {
            self.native_counters.merge(&runtime.counters);
        }
        let counters = self.native.is_some().then_some(self.native_counters);
        let outcome = finish_session_machine(
            &mut machine,
            finished_result.expect("finished result"),
            persistent,
        );
        machine
            .heap
            .restore_allocation_module(self.prev_alloc_module.take());
        (
            None,
            EngineSliceOutcome {
                status: SessionStepStatus::Finished(ExecutionReport {
                    outcome,
                    stdout: mem::take(&mut machine.stdout),
                    stderr: mem::take(&mut machine.stderr),
                }),
                counters,
            },
        )
    }

    /// Abandons this evaluation, unwinding open scopes in LIFO order under
    /// bounded grace fuel and releasing all execution roots cleanly.
    pub(crate) fn abandon<'h>(
        mut self: Box<Self>,
        heap: &'h mut Heap,
        persistent: &mut SessionPersistentState,
        host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
    ) -> ExecutionReport {
        let image = Arc::clone(&self.image);
        let mut machine = Machine::new(
            heap,
            &image,
            Vec::new(),
            self.state.fuel,
            self.state.host_mode,
            Vec::new(),
            false,
        );
        machine.execution = self.execution;
        self.state.restore(&mut machine);
        machine.sandbox = mem::take(&mut self.sandbox);
        machine.update_sandbox_attention();
        machine.host_callbacks = host_callbacks;
        load_persistent_into_machine(&mut machine, persistent);
        restore_initializing_globals(&mut machine, mem::take(&mut self.initializing_globals));

        let unwind_res = machine
            .begin_sandbox_unwind(SandboxAbort::Abandoned)
            .and_then(|()| machine.run());
        let outcome = finish_session_machine(&mut machine, unwind_res, persistent);
        machine
            .heap
            .restore_allocation_module(self.prev_alloc_module.take());
        ExecutionReport {
            outcome,
            stdout: mem::take(&mut machine.stdout),
            stderr: mem::take(&mut machine.stderr),
        }
    }
}

fn finish_session_machine(
    machine: &mut Machine<'_, '_>,
    result: Result<LanguageExit, Error>,
    persistent: &mut SessionPersistentState,
) -> ProgramOutcome {
    let outcome = match result.and_then(|exit| machine.report_exit(exit)) {
        Ok(outcome) => outcome,
        Err(error) => ProgramOutcome::Fault(error),
    };
    save_persistent_from_machine(machine, persistent);
    let norm_res = machine.normalize_session_closures();
    let outcome = if let Err(error) = norm_res.and_then(|()| machine.cleanup()) {
        let _ = outcome.release(machine.heap);
        ProgramOutcome::Fault(error)
    } else {
        outcome
    };
    machine.restore_heap_limit();
    outcome
}

fn take_initializing_globals(machine: &Machine<'_, '_>) -> Vec<Name> {
    machine
        .globals
        .iter()
        .enumerate()
        .filter(|(_, state)| matches!(state, GlobalState::Initializing))
        .map(|(idx, _)| machine.image.global_names[idx].clone())
        .collect()
}

fn restore_initializing_globals(machine: &mut Machine<'_, '_>, names: Vec<Name>) {
    for name in names {
        if let Some(idx) = machine.image.global_names.iter().position(|n| n == &name)
            && matches!(machine.globals[idx], GlobalState::Empty)
        {
            machine.globals[idx] = GlobalState::Initializing;
        }
    }
}

fn is_awaitable_task(heap: &Heap, val: &Value) -> Result<bool, Error> {
    let Value::Object(token) = val else {
        return Ok(false);
    };
    Ok(matches!(
        heap.object(token.id)?.data,
        Data::Task { .. }
            | Data::MaskedTask { .. }
            | Data::CachedRunTask { .. }
            | Data::CachedInvalidateTask { .. }
            | Data::ExitTask(_)
    ))
}

impl Machine<'_, '_> {
    fn install_session_context(
        &mut self,
        root_layer: Option<&Value>,
        provided_layers: &[Value],
    ) -> Result<(), Error> {
        if let Some(root) = root_layer {
            let dup = self.heap.dup(root)?;
            let id = self.handler_identity()?;
            let owner = self.current_owner;
            self.providers.insert(
                id,
                Provider {
                    layer: dup,
                    owner,
                    previous: owner,
                    restore_memo: MemoRestore::Unchanged,
                },
            );
            self.root = Some(id);
            self.bump_handler_epoch();
        }
        for layer in provided_layers.iter().rev() {
            let dup = self.heap.dup(layer)?;
            self.inherited_services.push(dup);
        }
        Ok(())
    }
}
