//! Safe-point `main` driver integrating [`super::AttachServer`] with [`crate::session::VmSession`].

use std::collections::BTreeSet;
use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_core::ir::memory::{CodeId, Name, Program};

use crate::debug::{DebugRun, DebugSnapshot};
#[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
use crate::engine::PrepareError;
use crate::engine::opcode::{PrepareOpts, Prepared};
use crate::engine::session as engine_session;
use crate::engine::stepper::{EngineStepResult, SuspendedEngine};
#[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
use crate::plugins;
use crate::reference::{
    ClosureParts, Error, ExecutionReport, Heap, MainReferenceSliceResult, ProgramOutcome,
    SessionRunSpec, SuspendedMainReference, Value, abort_main_reference, execute_session_step,
    start_main_reference, step_main_reference,
};
use crate::sandbox::verify_bytecode;
use crate::session::program_swap::StagedProgramSwap;
use crate::session::{ExecutionTier, HotSwapError, SessionProgram, VmSession};
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
use crate::stdlib::HostBridge;
use crate::stdlib::{ConsoleSink, format_uncaught_cause, format_uncaught_raised};

/// Optional Node FFI host bridge type passed to [`VmSession::run_main_with_attach`].
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub type AttachBridge = HostBridge;

/// Placeholder uninhabited FFI host bridge type when the `ffi` feature is disabled.
#[cfg(not(all(feature = "ffi", not(target_arch = "wasm32"))))]
#[derive(Debug)]
pub enum AttachBridge {}

use flick_vm_stdlib::foreign_bridge::ForeignBridge;

fn as_foreign_bridge(
    bridge: Option<&mut AttachBridge>,
) -> Option<&mut (dyn ForeignBridge + 'static)> {
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    {
        bridge.map(|b| b as &mut (dyn ForeignBridge + 'static))
    }
    #[cfg(not(all(feature = "ffi", not(target_arch = "wasm32"))))]
    {
        if let Some(b) = bridge {
            match *b {}
        }
        None
    }
}

use super::control::Control;
use super::handler::dispatch_safe_point_work;
use super::server::AttachServer;

const MAIN_SAFE_POINT_SLICE_STEPS: usize = 2_048;
const IDLE_WAIT_SLICE: Duration = Duration::from_millis(1);
/// How often a paused program looks whether it may still wait.
const PAUSED_WAIT_SLICE: Duration = Duration::from_millis(20);

/// Outcome returned when `main` finishes while running with [`AttachServer`].
#[derive(Debug)]
pub struct AttachMainOutcome {
    pub report: ExecutionReport,
}

pub(crate) enum ActiveMainTask {
    Reference(Box<SuspendedMainReference>),
    Engine(Box<SuspendedEngine>),
}

impl ActiveMainTask {
    pub(crate) fn pinned_codes(&self) -> BTreeSet<CodeId> {
        match self {
            Self::Reference(t0) => t0.pinned_codes(),
            Self::Engine(t1) => t1.pinned_codes(),
        }
    }

    pub(crate) fn active_host_resources(&self) -> Vec<(String, String, String)> {
        match self {
            Self::Reference(t0) => t0.active_host_resources(),
            Self::Engine(t1) => t1.active_host_resources(),
        }
    }

    /// Where the task keeps its debugger, while it has frames.
    pub(super) fn debug_slot(&mut self) -> Option<&mut Option<Box<DebugRun>>> {
        match self {
            Self::Reference(t0) => t0.debug_slot(),
            Self::Engine(t1) => Some(&mut t1.debug),
        }
    }

    pub(super) fn debug_run(&self) -> Option<&DebugRun> {
        match self {
            Self::Reference(t0) => t0.debug_run(),
            Self::Engine(t1) => t1.debug.as_deref(),
        }
    }

    pub(super) fn debug_snapshot(
        &self,
        heap: &Heap,
        program: &Program,
        frame: usize,
        limited_fuel: bool,
    ) -> Option<DebugSnapshot> {
        match self {
            Self::Reference(t0) => t0.debug_snapshot(heap, program, frame, limited_fuel),
            Self::Engine(t1) => Some(t1.debug_snapshot(heap, &program.debug, frame, limited_fuel)),
        }
    }

    pub(crate) fn abort(
        self,
        heap: &mut Heap,
        program: &Program,
        bridge: Option<&mut AttachBridge>,
    ) -> Result<(), Error> {
        match self {
            Self::Reference(t0) => {
                abort_main_reference(*t0, heap, program, as_foreign_bridge(bridge))
            }
            Self::Engine(t1) => t1.abort(heap),
        }
    }
}

impl VmSession {
    /// Releases an [`AttachMainOutcome`], shuts down the session cleanly, and returns
    /// `(stdout, stderr, Result<(), String>)`.
    pub fn finish_main_outcome(
        &mut self,
        outcome: AttachMainOutcome,
    ) -> (String, String, Result<(), String>) {
        let report = outcome.report;
        let status = match report.outcome {
            ProgramOutcome::Returned(value) => {
                if let Err(err) = self.heap.drop_value(value) {
                    let _ = self.shutdown();
                    Err(format!("vm error: failed to drop return value: {err}"))
                } else {
                    self.shutdown()
                        .map_err(|leak| format!("vm error: memory leak on exit: {leak}"))
                }
            }
            ProgramOutcome::Raised(value) => {
                let formatted = format_uncaught_raised(&self.heap, &value);
                let _ = self.heap.drop_value(value);
                let _ = self.shutdown();
                Err(formatted)
            }
            ProgramOutcome::Failed(cause) => {
                let formatted = format_uncaught_cause(&self.heap, &cause);
                let _ = self.heap.drop_cause(cause);
                let _ = self.shutdown();
                Err(formatted)
            }
            ProgramOutcome::Fault(err) => {
                let _ = self.shutdown();
                Err(format!("vm error: {err}"))
            }
        };
        (report.stdout, report.stderr, status)
    }

    pub(super) fn run_global_for_attach(
        &mut self,
        entry: &Name,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> ExecutionReport {
        let spec = SessionRunSpec {
            entry,
            await_task: false,
            root_layer: self.root_layer.as_ref(),
            provided_layers: &[],
            handlers: &[],
            fuel: self.fuel,
            host_mode: self.host_mode,
            program_args: &self.program_args,
            external_interrupt: interrupt,
            synthetic_codes: SessionProgram::synthetic_codes(),
            sandbox: &self.sandbox,
        };
        execute_session_step(
            &mut self.heap,
            self.program.program(),
            self.execution,
            &mut self.persistent,
            &spec,
            self.host_callbacks.as_deref_mut(),
        )
    }

    pub(crate) fn stage_active_main_extension(
        &self,
        staged: Option<&StagedProgramSwap>,
        target_names: &[Name],
    ) -> Result<Option<Prepared>, HotSwapError> {
        let Some(ActiveMainTask::Engine(t1)) = &self.active_main else {
            return Ok(None);
        };
        let extra_codes = self.all_pinned_codes();
        if staged.is_none() && !t1.needs_code_extension(&extra_codes) {
            return Ok(None);
        }
        let mut candidate_program = self.program.program().clone();
        if let Some(staged) = staged {
            for global in &mut candidate_program.globals {
                if let Some(&new_init) = staged.new_initializers.get(&global.name) {
                    global.initializer = new_init;
                }
            }
        }
        let ext = t1
            .stage_hot_swap(&candidate_program, target_names, &extra_codes)
            .map_err(|e| HotSwapError::InvalidIr(e.to_string()))?;
        Ok(Some(ext))
    }

    /// `replaced` holds the functions the swapped globals held before the
    /// swap; a native server serving one of them gets the new value.
    pub(crate) fn commit_active_main_swap(
        &mut self,
        target_names: &[Name],
        staged_main_ext: Option<Prepared>,
        replaced: Vec<(Name, ClosureParts)>,
    ) -> Result<(), HotSwapError> {
        let relinks: Vec<(ClosureParts, Value)> = replaced
            .into_iter()
            .filter_map(|(name, old)| {
                let new = self.persistent.globals.get(&name)?;
                Some((old, new.representation()))
            })
            .collect();
        let vm_error = |e: Error| HotSwapError::Vm(e.to_string());
        match (&mut self.active_main, staged_main_ext) {
            (Some(ActiveMainTask::Engine(t1)), ext) => {
                if let Some(ext) = ext {
                    t1.commit_hot_swap(ext);
                }
                t1.relink_host_handlers(&self.heap, &relinks)
                    .map_err(vm_error)
            }
            (Some(ActiveMainTask::Reference(t0)), _) => {
                let mut swapped_vals: Vec<(Name, Value)> = Vec::new();
                for name in target_names {
                    if let Some(val) = self.persistent.globals.get(name) {
                        swapped_vals.push((name.clone(), val.representation()));
                    }
                }
                t0.update_swapped_callbacks(&mut self.heap, &swapped_vals)
                    .map_err(vm_error)?;
                t0.relink_host_handlers(&mut self.heap, &relinks)
                    .map_err(vm_error)
            }
            _ => Ok(()),
        }
    }

    /// Services all currently queued [`AttachServer`] requests at the current VM safe point.
    pub fn service_attach_pending(
        &mut self,
        server: &AttachServer,
        entry_module: Option<&str>,
    ) -> usize {
        self.serve_pending(server, entry_module, None)
    }

    fn serve_pending(
        &mut self,
        server: &AttachServer,
        entry_module: Option<&str>,
        mut control: Option<&mut Control<'_>>,
    ) -> usize {
        let mut count = 0;
        while !server.asked_to_end()
            && let Some(work) = server.try_recv_work()
        {
            dispatch_safe_point_work(self, &work, entry_module, server, control.as_deref_mut());
            count += 1;
        }
        count
    }

    /// Executes `entry` using the `main` protocol on this session while servicing
    /// authenticated [`AttachServer`] requests at cooperative safe points.
    ///
    /// - `process_interrupt` cancels `main` when the host process receives `SIGINT`/`SIGTERM`.
    /// - Client `Ctrl-C` over `server` cancels only the active attach evaluation task,
    ///   never `main`.
    pub fn run_main_with_attach(
        &mut self,
        entry: &Name,
        root: Option<&Name>,
        server: &AttachServer,
        mut bridge: Option<&mut AttachBridge>,
        mut console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
        process_interrupt: Option<Arc<AtomicBool>>,
    ) -> AttachMainOutcome {
        if let Err(message) =
            self.check_services(self.program.program(), slice::from_ref(entry), root)
        {
            return AttachMainOutcome {
                report: ExecutionReport {
                    outcome: ProgramOutcome::Fault(Error::VerificationFailed(message)),
                    stdout: String::new(),
                    stderr: String::new(),
                },
            };
        }
        self.root_layer_name = root.cloned();
        let entry_module = Some(entry.module.as_str());
        let mut control = Control::new(server, process_interrupt.clone());
        server.heed_process_interrupt(process_interrupt.clone());
        let started = match self.start_active_main_task(
            entry,
            root,
            bridge.as_deref_mut(),
            console_sink.as_deref_mut(),
            process_interrupt,
        ) {
            Ok(task) => task,
            Err(report) => return AttachMainOutcome { report: *report },
        };

        self.active_main = Some(started);
        loop {
            let _ = self.serve_pending(server, entry_module, Some(&mut control));
            if control.holds(self) {
                if let Some(work) = server.recv_work_timeout(PAUSED_WAIT_SLICE) {
                    dispatch_safe_point_work(self, &work, entry_module, server, Some(&mut control));
                }
                continue;
            }
            control.arm(self);

            let Some(mut main_task) = self.active_main.take() else {
                return AttachMainOutcome {
                    report: ExecutionReport {
                        outcome: ProgramOutcome::Fault(Error::UnsupportedOperation(
                            "active main task missing",
                        )),
                        stdout: String::new(),
                        stderr: String::new(),
                    },
                };
            };

            let step_outcome = self.step_active_main_slice(
                &mut main_task,
                bridge.as_deref_mut(),
                console_sink.as_deref_mut(),
            );

            match step_outcome {
                MainPoll::Running => {
                    self.active_main = Some(main_task);
                    control.after_slice(self);
                }
                MainPoll::Idle => {
                    self.active_main = Some(main_task);
                    control.after_wait(self);
                    if let Some(work) = server.recv_work_timeout(IDLE_WAIT_SLICE) {
                        dispatch_safe_point_work(
                            self,
                            &work,
                            entry_module,
                            server,
                            Some(&mut control),
                        );
                    }
                }
                MainPoll::Finished(report) => {
                    control.release(self, "the program ended");
                    let _ = self.serve_pending(server, entry_module, Some(&mut control));
                    return AttachMainOutcome { report };
                }
            }
        }
    }

    fn start_active_main_task(
        &mut self,
        entry: &Name,
        root: Option<&Name>,
        bridge: Option<&mut AttachBridge>,
        console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
        process_interrupt: Option<Arc<AtomicBool>>,
    ) -> Result<ActiveMainTask, Box<ExecutionReport>> {
        if self.tier == ExecutionTier::Engine && bridge.is_none() {
            let extra_codes = self.all_pinned_codes();
            // Keep session `CodeId`s canonical (no synthetic specialization IDs
            // leaking into persistent globals or `:image save`) and avoid folding
            // pre-initialized globals from static initializers on warm images.
            let opts = PrepareOpts {
                closed_dict_pool: self.persistent.globals.is_empty(),
                closure_spec: false,
                ..PrepareOpts::all()
            };
            let prepared = {
                #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
                {
                    if let Some(linked) = self.linked_vm_plugins() {
                        engine_session::prepare_session_for_plugins_with_opts(
                            self.program.program(),
                            entry,
                            root,
                            &extra_codes,
                            opts,
                        )
                        .and_then(|img| {
                            plugins::apply_passes(img, linked).map_err(PrepareError::Plugin)
                        })
                    } else {
                        engine_session::prepare_session_with_opts(
                            self.program.program(),
                            entry,
                            root,
                            &extra_codes,
                            opts,
                        )
                    }
                }
                #[cfg(not(all(feature = "vm-plugins", not(target_arch = "wasm32"))))]
                {
                    engine_session::prepare_session_with_opts(
                        self.program.program(),
                        entry,
                        root,
                        &extra_codes,
                        opts,
                    )
                }
            };
            prepared
                .map_err(|_| Error::UnsupportedOperation("unsupported operation on the Engine"))
                .and_then(|img| {
                    verify_bytecode(&img).map_err(|e| Error::VerificationFailed(e.to_string()))?;
                    SuspendedEngine::start_main(
                        &mut self.heap,
                        img,
                        self.execution,
                        &mut self.persistent,
                        self.fuel,
                        self.host_mode,
                        self.program_args.clone(),
                        process_interrupt,
                        console_sink,
                    )
                })
                .map(|t1| ActiveMainTask::Engine(Box::new(t1)))
                .map_err(|err| {
                    Box::new(ExecutionReport {
                        outcome: ProgramOutcome::Fault(err),
                        stdout: String::new(),
                        stderr: String::new(),
                    })
                })
        } else {
            start_main_reference(
                &mut self.heap,
                self.program.program(),
                self.execution,
                &mut self.persistent,
                entry,
                root,
                self.fuel,
                self.host_mode,
                self.program_args.clone(),
                process_interrupt,
                &self.sandbox,
                as_foreign_bridge(bridge),
                console_sink,
                self.host_callbacks.as_deref_mut(),
            )
            .map(|t0| ActiveMainTask::Reference(Box::new(t0)))
        }
    }

    fn step_active_main_slice(
        &mut self,
        main_task: &mut ActiveMainTask,
        bridge: Option<&mut AttachBridge>,
        console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    ) -> MainPoll {
        match main_task {
            ActiveMainTask::Reference(t0) => match step_main_reference(
                t0,
                &mut self.heap,
                self.program.program(),
                &mut self.persistent,
                MAIN_SAFE_POINT_SLICE_STEPS,
                as_foreign_bridge(bridge),
                console_sink,
                self.host_callbacks.as_deref_mut(),
            ) {
                MainReferenceSliceResult::Running => MainPoll::Running,
                MainReferenceSliceResult::Idle => MainPoll::Idle,
                MainReferenceSliceResult::Finished(report) => MainPoll::Finished(report),
            },
            ActiveMainTask::Engine(t1) => match t1.step_n_with_sink(
                &mut self.heap,
                &mut self.persistent,
                MAIN_SAFE_POINT_SLICE_STEPS,
                console_sink,
            ) {
                EngineStepResult::Running { .. } => MainPoll::Running,
                EngineStepResult::Idle => MainPoll::Idle,
                EngineStepResult::Finished(report) => MainPoll::Finished(report),
            },
        }
    }
}

enum MainPoll {
    Running,
    Idle,
    Finished(ExecutionReport),
}
