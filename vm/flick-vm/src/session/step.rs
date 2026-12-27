//! Cooperative single-threaded stepping (`start_eval`, `step`, `abandon`) on [`VmSession`].

use std::collections::BTreeSet;
use std::slice;
use std::sync::Arc;

use flick_core::ir::memory::{CodeId, Name, Program};
use flick_vm_core::sandbox::check_program_capabilities;

use super::hotswap_types::ExecutionTier;
use super::program::SessionProgram;
use super::{EvalOutcome, VmSession};
use crate::engine::native::RegionBailoutHook;
use crate::engine::opcode::Prepared as EnginePrepared;
use crate::engine::session_step::{EngineSessionStartSpec, SuspendedSessionEngine};
use crate::engine::stepper::NativeCode;
use crate::engine::{self, native};
use crate::reference::{
    Error, ExecutionReport, Heap, ProgramOutcome, SessionHandlerKind, SessionRunSpec,
    SessionStepStatus, SuspendedSessionEval, TestCaseResult, TestRunOptions, TestRunOutcome, Value,
    abandon_session_eval, execute_tests_program_with_options, start_session_eval,
    step_session_eval,
};
use crate::sandbox::LimitKind;

/// Active cooperative session evaluation running on either Reference or Engine.
pub(crate) enum ActiveEval {
    Reference(Box<SuspendedSessionEval>),
    Engine(Box<SuspendedSessionEngine>),
}

impl ActiveEval {
    pub(crate) fn stdout(&self) -> &str {
        match self {
            Self::Reference(s) => s.stdout(),
            Self::Engine(s) => s.stdout(),
        }
    }

    pub(crate) fn stderr(&self) -> &str {
        match self {
            Self::Reference(s) => s.stderr(),
            Self::Engine(s) => s.stderr(),
        }
    }

    pub(crate) fn rollback_module(&self) -> Option<&str> {
        match self {
            Self::Reference(s) => s.rollback_module.as_deref(),
            Self::Engine(s) => s.rollback_module.as_deref(),
        }
    }

    pub(crate) fn pinned_codes(&self) -> BTreeSet<CodeId> {
        match self {
            Self::Reference(s) => s.pinned_codes(),
            Self::Engine(s) => s.pinned_codes(),
        }
    }
}

/// Result of advancing an active cooperative evaluation by one bounded fuel slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StepOutcome {
    /// The fuel slice completed and more VM work remains; call [`VmSession::step`]
    /// again or [`VmSession::abandon`] to unwind scopes cleanly.
    Yielded { fuel_used: u64 },
    /// The evaluation finished normally or with a language-level outcome
    /// (`Value`, `Declaration`, `TypedError`, `UnhandledEffect`, `Interrupted`,
    /// `CapabilityDenied`).
    Completed(EvalOutcome),
    /// A sandbox resource limit (`fuel`, `heap_bytes`, `wall_time_ms`,
    /// `max_stack_depth`) fired and unwound LIFO finalizers.
    LimitExceeded {
        kind: LimitKind,
        message: String,
        stdout: String,
        stderr: String,
    },
    /// An unrecoverable VM fault stopped evaluation.
    Faulted {
        message: String,
        stdout: String,
        stderr: String,
    },
}

impl VmSession {
    /// Returns `true` while a cooperative evaluation started by
    /// [`Self::start_eval`] or [`Self::start_eval_loaded`] is in progress.
    #[must_use]
    pub const fn has_active_eval(&self) -> bool {
        self.active_eval.is_some()
    }

    /// Returns stdout buffered so far by an active cooperative evaluation.
    #[must_use]
    pub fn active_stdout(&self) -> Option<&str> {
        self.active_eval.as_ref().map(ActiveEval::stdout)
    }

    /// Returns stderr buffered so far by an active cooperative evaluation.
    #[must_use]
    pub fn active_stderr(&self) -> Option<&str> {
        self.active_eval.as_ref().map(ActiveEval::stderr)
    }

    /// Starts a cooperative evaluation of `incoming` phrase `entry` (similar to
    /// [`Self::eval_phrase`]), yielding back to the host via [`Self::step`].
    ///
    /// # Errors
    /// Returns an [`EvalOutcome`] immediately if another evaluation is already
    /// active, if static capability checks deny `entry`, or if root-layer setup fails.
    pub fn start_eval(
        &mut self,
        incoming: &Program,
        entry: &Name,
        root: Option<&Name>,
        await_task: bool,
    ) -> Result<(), EvalOutcome> {
        if self.active_eval.is_some() {
            return Err(EvalOutcome::Fault {
                message: "an evaluation is already in progress; call step() or abandon() first"
                    .to_owned(),
                stdout: String::new(),
            });
        }
        if let Some(denied) = self.check_link(incoming, slice::from_ref(entry), root) {
            return Err(denied);
        }
        self.program.load(incoming);
        #[cfg(all(feature = "vm-plugins", not(target_arch = "wasm32")))]
        if let Err(message) = self.relink_vm_plugins() {
            self.rollback_module(&entry.module);
            return Err(EvalOutcome::Fault {
                message,
                stdout: String::new(),
            });
        }
        if let Some(err_outcome) = self.ensure_root_layer(root, None) {
            self.rollback_module(&entry.module);
            return Err(err_outcome);
        }
        self.start_eval_inner(entry, await_task, false, Some(entry.module.clone()))
    }

    /// Starts a cooperative evaluation of an already-loaded global (for example
    /// `Main.main` from [`Self::load_image`] / [`Self::load_image_bytes`]).
    ///
    /// When `main_protocol` is `true`, runs the standard Flick `main` apply/await
    /// protocol; when `false`, evaluates the global and optionally auto-awaits a
    /// returned task.
    ///
    /// # Errors
    /// Returns an [`EvalOutcome`] immediately if another evaluation is already
    /// active, if static capability checks deny `entry`, or if root-layer setup fails.
    pub fn start_eval_loaded(
        &mut self,
        entry: &Name,
        main_protocol: bool,
    ) -> Result<(), EvalOutcome> {
        if self.active_eval.is_some() {
            return Err(EvalOutcome::Fault {
                message: "an evaluation is already in progress; call step() or abandon() first"
                    .to_owned(),
                stdout: String::new(),
            });
        }
        if let Some(denied) = self.check_link(
            self.program.program(),
            slice::from_ref(entry),
            self.root_layer_name.as_ref(),
        ) {
            return Err(denied);
        }
        let root_name = self.root_layer_name.clone();
        if let Some(err_outcome) = self.ensure_root_layer(root_name.as_ref(), None) {
            return Err(err_outcome);
        }
        self.start_eval_inner(entry, !main_protocol, main_protocol, None)
    }

    pub(super) fn start_eval_inner(
        &mut self,
        entry: &Name,
        await_task: bool,
        main_protocol: bool,
        rollback_module: Option<String>,
    ) -> Result<(), EvalOutcome> {
        if self.tier != ExecutionTier::Reference
            && self.handlers.is_empty()
            && !self.debugger.is_armed()
            && let Some((image, native)) = self.try_prepare_coop_engine(entry)
        {
            let provided_reps: Vec<Value> = self
                .layers
                .iter()
                .map(|l| l.value.representation())
                .collect();
            let region_hook = if self.force_region_guard_fail {
                RegionBailoutHook::ForceWasmGuard
            } else {
                RegionBailoutHook::None
            };
            let spec = EngineSessionStartSpec {
                entry,
                await_task,
                main_protocol,
                root_layer: self.root_layer.as_ref(),
                provided_layers: &provided_reps,
                fuel: self.fuel,
                host_mode: self.host_mode,
                program_args: &self.program_args,
                external_interrupt: None,
                sandbox: &self.sandbox,
                rollback_module: rollback_module.clone(),
                native,
                region_hook,
            };
            return match SuspendedSessionEngine::start(
                &mut self.heap,
                image,
                self.execution,
                &mut self.persistent,
                spec,
                self.host_callbacks.as_deref_mut(),
            ) {
                Ok(suspended) => {
                    self.active_eval = Some(ActiveEval::Engine(suspended));
                    Ok(())
                }
                Err(report) => {
                    let outcome = self.classify_value_report(*report);
                    if let Some(module) = rollback_module {
                        self.rollback_module(&module);
                    }
                    Err(outcome)
                }
            };
        }

        let provided_reps: Vec<Value> = self
            .layers
            .iter()
            .map(|l| l.value.representation())
            .collect();
        let handler_reps: Vec<(Value, SessionHandlerKind)> = self
            .handlers
            .iter()
            .map(|h| (h.closure.representation(), h.kind.into()))
            .collect();
        let spec = SessionRunSpec {
            entry,
            await_task,
            root_layer: self.root_layer.as_ref(),
            provided_layers: &provided_reps,
            handlers: &handler_reps,
            fuel: self.fuel,
            host_mode: self.host_mode,
            program_args: &self.program_args,
            external_interrupt: None,
            synthetic_codes: SessionProgram::synthetic_codes(),
            sandbox: &self.sandbox,
        };
        match start_session_eval(
            &mut self.heap,
            self.program.program(),
            self.execution,
            &mut self.persistent,
            &spec,
            main_protocol,
            rollback_module.clone(),
            self.host_callbacks.as_deref_mut(),
        ) {
            Ok(suspended) => {
                self.active_eval = Some(ActiveEval::Reference(suspended));
                Ok(())
            }
            Err(report) => {
                let outcome = self.classify_value_report(*report);
                if let Some(module) = rollback_module {
                    self.rollback_module(&module);
                }
                Err(outcome)
            }
        }
    }

    fn try_prepare_coop_engine(
        &mut self,
        entry: &Name,
    ) -> Option<(Arc<EnginePrepared>, Option<NativeCode>)> {
        match self.tier {
            ExecutionTier::Reference => None,
            ExecutionTier::Engine => self
                .get_or_prepare_engine(entry, None)
                .ok()
                .map(|image| (image, None)),
            ExecutionTier::EngineNative => {
                self.get_or_prepare_native(entry, None)
                    .ok()
                    .map(|compiled| {
                        let native = NativeCode {
                            loops: Arc::clone(&compiled.loops),
                            regions: Arc::clone(&compiled.regions),
                        };
                        (Arc::clone(&compiled.bytecode), Some(native))
                    })
            }
        }
    }

    pub(super) fn step_active_eval(&mut self, fuel: u64) -> SessionStepStatus {
        match self.active_eval.take() {
            None => SessionStepStatus::Finished(ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::UnsupportedOperation(
                    "no active evaluation to step",
                )),
                stdout: String::new(),
                stderr: String::new(),
            }),
            Some(ActiveEval::Reference(t0)) => {
                let mut slot = Some(t0);
                let status = step_session_eval(
                    &mut self.heap,
                    self.program.program(),
                    &mut self.persistent,
                    &mut slot,
                    fuel,
                    self.host_callbacks.as_deref_mut(),
                );
                if let Some(next) = slot {
                    self.active_eval = Some(ActiveEval::Reference(next));
                }
                status
            }
            Some(ActiveEval::Engine(t1)) => {
                let (next, out) = t1.step_slice(
                    &mut self.heap,
                    &mut self.persistent,
                    fuel,
                    self.host_callbacks.as_deref_mut(),
                );
                if let Some(suspended) = next {
                    self.active_eval = Some(ActiveEval::Engine(suspended));
                }
                if let Some(counters) = out.counters {
                    self.last_native_counters = Some(counters);
                }
                out.status
            }
        }
    }

    /// Runs the active cooperative evaluation for up to `fuel` VM steps.
    pub fn step(&mut self, fuel: u64) -> StepOutcome {
        let rollback_module = self
            .active_eval
            .as_ref()
            .and_then(|s| s.rollback_module().map(str::to_owned));
        match self.step_active_eval(fuel) {
            SessionStepStatus::Yielded { fuel_used } => StepOutcome::Yielded { fuel_used },
            SessionStepStatus::Finished(report) => {
                self.finish_step_report(report, rollback_module.as_deref())
            }
        }
    }

    /// Abandons the active cooperative evaluation, unwinding open scopes and
    /// running LIFO finalizers cleanly without corrupting the session or
    /// leaking heap slots.
    pub fn abandon(&mut self) -> EvalOutcome {
        let Some(active) = self.active_eval.take() else {
            return EvalOutcome::Interrupted {
                stdout: String::new(),
            };
        };
        let rollback_module = active.rollback_module().map(str::to_owned);
        let report = match active {
            ActiveEval::Reference(mut state) => {
                // Finalizers run to the end: no debugger stops them.
                state.debug = None;
                abandon_session_eval(
                    &mut self.heap,
                    self.program.program(),
                    &mut self.persistent,
                    *state,
                    self.host_callbacks.as_deref_mut(),
                )
            }
            ActiveEval::Engine(state) => state.abandon(
                &mut self.heap,
                &mut self.persistent,
                self.host_callbacks.as_deref_mut(),
            ),
        };
        let outcome = self.classify_value_report(report);
        if let Some(module) = rollback_module {
            self.rollback_module(&module);
        }
        match outcome {
            EvalOutcome::Interrupted { stdout }
            | EvalOutcome::Fault { stdout, .. }
            | EvalOutcome::LimitExceeded { stdout, .. }
            | EvalOutcome::Value { stdout, .. }
            | EvalOutcome::Declaration { stdout }
            | EvalOutcome::TypedError { stdout, .. }
            | EvalOutcome::UnhandledEffect { stdout, .. }
            | EvalOutcome::CapabilityDenied { stdout, .. } => EvalOutcome::Interrupted { stdout },
        }
    }

    fn finish_step_report(
        &mut self,
        report: ExecutionReport,
        rollback_module: Option<&str>,
    ) -> StepOutcome {
        let stderr = report.stderr.clone();
        let outcome = self.classify_value_report(report);
        let failed = matches!(
            outcome,
            EvalOutcome::TypedError { .. }
                | EvalOutcome::UnhandledEffect { .. }
                | EvalOutcome::Interrupted { .. }
                | EvalOutcome::CapabilityDenied { .. }
                | EvalOutcome::LimitExceeded { .. }
                | EvalOutcome::Fault { .. }
        );
        if failed && let Some(module) = rollback_module {
            self.rollback_module(module);
        }
        match outcome {
            EvalOutcome::LimitExceeded {
                kind,
                message,
                stdout,
            } => StepOutcome::LimitExceeded {
                kind,
                message,
                stdout,
                stderr,
            },
            EvalOutcome::Fault { message, stdout } => StepOutcome::Faulted {
                message,
                stdout,
                stderr,
            },
            other => StepOutcome::Completed(other),
        }
    }

    /// Runs a loaded `Test` suite global from the session's linked program on an
    /// isolated counted heap and verifies zero leaked heap slots.
    pub fn run_loaded_test_suite(
        &self,
        entry: &Name,
        seed: i32,
        fuel_per_test: u64,
        skip_groups: &[String],
    ) -> Result<Vec<TestCaseResult>, Error> {
        self.run_loaded_test_suite_filtered(entry, seed, fuel_per_test, skip_groups, None)
    }

    /// Runs a loaded `Test` suite global with an optional substring `filter`.
    pub fn run_loaded_test_suite_filtered(
        &self,
        entry: &Name,
        seed: i32,
        fuel_per_test: u64,
        skip_groups: &[String],
        filter: Option<&str>,
    ) -> Result<Vec<TestCaseResult>, Error> {
        let root = self.root_layer_name.as_ref();
        let mut roots = vec![entry.clone()];
        roots.extend(root.cloned());
        let cap_roots = match root {
            Some(r) if r.module == "Host" && r.name == "live" => &roots[..1],
            _ => &roots,
        };
        let program = self.program.program();
        self.runtime
            .check(program, Some(&roots))
            .map_err(|err| Error::VerificationFailed(err.to_string()))?;
        check_program_capabilities(program, Some(cap_roots), self.capabilities()).map_err(
            |err| Error::CapabilityDenied {
                capability: err.capability,
                binding: err.binding,
            },
        )?;
        let mut heap = Heap::new();
        let skip_refs: Vec<&str> = skip_groups.iter().map(String::as_str).collect();
        let options = TestRunOptions {
            skip_groups: &skip_refs,
            filter: filter.filter(|s| !s.is_empty()),
            ..TestRunOptions::default()
        };
        let results = match self.tier {
            ExecutionTier::Reference => execute_tests_program_with_options(
                &mut heap,
                program,
                entry,
                root,
                seed,
                fuel_per_test,
                options,
                self.host_mode,
            ),
            ExecutionTier::Engine => engine::execute_tests_program_with_options(
                &mut heap,
                program,
                entry,
                root,
                seed,
                fuel_per_test,
                options,
                self.host_mode,
            )
            .map_err(|err| Error::VerificationFailed(err.to_string()))?,
            ExecutionTier::EngineNative => {
                let image = match root {
                    Some(root) => native::prepare_rooted(program, entry, root),
                    None => native::prepare(program, entry),
                }
                .map_err(|err| Error::VerificationFailed(err.to_string()))?;
                native::execute_prepared_tests_with_options(
                    &mut heap,
                    &image,
                    seed,
                    fuel_per_test,
                    options,
                    self.host_mode,
                )
            }
        };
        match results {
            Ok(TestRunOutcome::Completed(cases)) => {
                heap.finish()?;
                Ok(cases)
            }
            Ok(TestRunOutcome::ForbiddenOnly(_)) => {
                unreachable!("OnlyMode::Auto never forbids only")
            }
            Err(err) => {
                let _ = heap.finish();
                Err(err)
            }
        }
    }
}
