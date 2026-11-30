//! Backend-neutral REPL engine driving any backend implementing the optional
//! `flick:backend/session@0.1.0` interface (`live` or `replay`) over the
//! versioned framed CBOR stdio protocol.

use std::collections::BTreeSet;
use std::path::Path;
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::Duration;

use flick_backend::session::protocol::{
    EvalResult, HostMessage, PROTOCOL_VERSION, ValueShape, WireValue,
};
use flick_backend::session::{
    BackendSession, PhraseOutput, PhraseRequest, PriorPhrase, SessionCapability, SessionConfig,
    emit_phrase, open_session,
};
use flick_backend::{BackendPin, Environment, Failure, OptionValue, Profile};
use flick_core::diagnostics::Diagnostic;
use flick_core::repl::{PrintOptions, PrintableValue, Session};

use super::backend_prepare::{
    build_phrase_program, format_backend_diagnostics, session_for_backend,
};
use super::backend_replay::{CommitParams, ReplayState, format_fault_message, wire_limits_for};
use super::backend_session::{
    EvalWaitOutcome, SessionRunner, TempSessionDir, wire_value_to_printable,
};
use super::backend_types::{
    PhraseExec, encode_interface_summary, typed_error_response, unhandled_effect_response,
};
use super::compare::history::CompareHistory;
use super::engine::{EngineResponse, PhraseTiming};
use super::output::{DEFAULT_MAX_VALUE_BYTES, format_repl_value};
use super::vm_errors;

/// REPL engine that drives any backend exporting `flick:backend/session@0.1.0`.
pub struct BackendReplEngine {
    pub(super) name: String,
    backend: Arc<dyn BackendSession + Send + Sync>,
    pin: BackendPin,
    capability: SessionCapability,
    options: Vec<OptionValue>,
    pub(super) session: Arc<Mutex<Session>>,
    pub(super) print_options: PrintOptions,
    pub(super) max_value_bytes: usize,
    pub(super) prior_phrases: Vec<PriorPhrase>,
    emitted_builtins: BTreeSet<String>,
    pub(super) replay: ReplayState,
    chunk_seq: u64,
    session_dir: TempSessionDir,
    pub(super) runner: Option<SessionRunner>,
    verify_determinism: bool,
    last_interrupt_finalized: Option<bool>,
    pub(super) last_killed_after_grace: bool,
    last_elapsed_ms: Option<u64>,
    pub(super) last_timing: Option<PhraseTiming>,
    pub(super) last_replay_notices: Vec<String>,
    pub(super) compare_history: CompareHistory,
    pub(super) last_printable: Option<PrintableValue>,
}

impl BackendReplEngine {
    #[cfg(test)]
    pub fn open(
        name: impl Into<String>,
        backend: Arc<dyn BackendSession + Send + Sync>,
        pin: BackendPin,
        environment: Environment,
        options: Vec<OptionValue>,
        print_options: PrintOptions,
        interrupt_grace: Duration,
    ) -> Result<Self, String> {
        Self::open_with_project(
            name,
            backend,
            pin,
            environment,
            options,
            print_options,
            interrupt_grace,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(not(feature = "wasm-backends"), allow(dead_code))]
    pub fn open_with_project(
        name: impl Into<String>,
        backend: Arc<dyn BackendSession + Send + Sync>,
        pin: BackendPin,
        environment: Environment,
        options: Vec<OptionValue>,
        print_options: PrintOptions,
        interrupt_grace: Duration,
        project_root: Option<&Path>,
    ) -> Result<Self, String> {
        let name = name.into();
        let config = SessionConfig {
            backend: pin.clone(),
            environment: environment.clone(),
            tags: Vec::new(),
            profile: Profile::Debug,
            options: options.clone(),
            toolchains: Vec::new(),
            runtime_dependencies: Vec::new(),
            protocol_version: PROTOCOL_VERSION,
        };
        let (capability, plan) = open_session(&*backend, &config).map_err(|e| e.to_string())?;
        let session_dir = TempSessionDir::create(&name)?;
        session_dir.write_artifacts(&plan.bootstrap)?;
        let runner = SessionRunner::spawn(
            &plan,
            capability_label(capability),
            session_dir.path(),
            project_root,
            PROTOCOL_VERSION,
            interrupt_grace,
        )?;
        Ok(Self::from_parts(
            name,
            backend,
            pin,
            capability,
            environment,
            options,
            print_options,
            session_dir,
            runner,
        ))
    }

    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    pub fn open_with_runner(
        name: impl Into<String>,
        backend: Arc<dyn BackendSession + Send + Sync>,
        pin: BackendPin,
        environment: Environment,
        options: Vec<OptionValue>,
        print_options: PrintOptions,
        session_dir: TempSessionDir,
        runner: SessionRunner,
    ) -> Result<Self, String> {
        let capability = backend.session_capability();
        if capability == SessionCapability::None {
            return Err(format!(
                "backend `{}` does not support interactive REPL sessions (session capability: none)",
                pin.identity.id
            ));
        }
        Ok(Self::from_parts(
            name.into(),
            backend,
            pin,
            capability,
            environment,
            options,
            print_options,
            session_dir,
            runner,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn from_parts(
        name: String,
        backend: Arc<dyn BackendSession + Send + Sync>,
        pin: BackendPin,
        capability: SessionCapability,
        environment: Environment,
        options: Vec<OptionValue>,
        print_options: PrintOptions,
        session_dir: TempSessionDir,
        runner: SessionRunner,
    ) -> Self {
        let session = session_for_backend(&backend.describe(), environment, &options);
        Self {
            name,
            backend,
            pin,
            capability,
            options,
            session: Arc::new(Mutex::new(session)),
            print_options,
            max_value_bytes: DEFAULT_MAX_VALUE_BYTES,
            prior_phrases: Vec::new(),
            emitted_builtins: BTreeSet::new(),
            replay: ReplayState::default(),
            chunk_seq: 0,
            session_dir,
            runner: Some(runner),
            verify_determinism: true,
            last_interrupt_finalized: None,
            last_killed_after_grace: false,
            last_elapsed_ms: None,
            last_timing: None,
            last_replay_notices: Vec::new(),
            compare_history: CompareHistory::default(),
            last_printable: None,
        }
    }

    pub fn capability(&self) -> SessionCapability {
        self.capability
    }

    #[cfg(test)]
    pub fn last_interrupt_finalized(&self) -> Option<bool> {
        self.last_interrupt_finalized
    }

    #[cfg(test)]
    pub fn last_killed_after_grace(&self) -> bool {
        self.last_killed_after_grace
    }

    #[cfg(test)]
    pub fn last_elapsed_ms(&self) -> Option<u64> {
        self.last_elapsed_ms
    }

    #[cfg(test)]
    pub fn session_dir(&self) -> &Path {
        self.session_dir.path()
    }

    pub(super) fn session_lock(&self) -> MutexGuard<'_, Session> {
        self.session.lock().expect("REPL session lock poisoned")
    }

    #[cfg(all(test, feature = "lua-repl-tests"))]
    pub fn add_session_file(&mut self, rel_path: &str, text: impl Into<String>) {
        self.session_lock().add_file(rel_path, text);
    }

    #[cfg(test)]
    pub fn ping(&mut self, seq: u64) -> Result<(), String> {
        let Some(runner) = self.runner.as_mut() else {
            return Err("session runner is not running".to_owned());
        };
        runner.ping(seq)
    }

    pub(super) fn diag_error(&self, diagnostics: &[Diagnostic]) -> EngineResponse {
        let session = self.session_lock();
        EngineResponse::Error {
            stdout: String::new(),
            message: vm_errors::render_diagnostics(&session, diagnostics, self.print_options.color),
        }
    }

    pub(super) fn begin_eval(&mut self) -> Result<(), EngineResponse> {
        let was_killed = self.last_killed_after_grace;
        self.last_interrupt_finalized = None;
        self.last_killed_after_grace = false;
        self.last_timing = None;
        self.last_replay_notices.clear();
        self.last_printable = None;
        if self.runner.as_ref().is_none_or(|r| !r.is_alive()) {
            let message = if was_killed {
                "session runner was terminated after failing to respond to interrupt; \
                 switch or restart with `:backend <name>`"
                    .to_owned()
            } else {
                "session runner process is no longer running; switch or restart the session"
                    .to_owned()
            };
            return Err(EngineResponse::Error {
                stdout: String::new(),
                message,
            });
        }
        Ok(())
    }

    fn rollback_error(&mut self, message: String) -> EngineResponse {
        self.session_lock().rollback_last();
        EngineResponse::Error {
            stdout: String::new(),
            message,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn commit_accepted(
        &mut self,
        is_replay: bool,
        phrase_id: u32,
        exec: &PhraseExec<'_>,
        eval_entry: Option<String>,
        cached_value: Option<WireValue>,
        cached_shape: Option<ValueShape>,
        own_modules: Vec<flick_ir::Module>,
        output: &PhraseOutput,
        commit: PriorPhrase,
    ) {
        let printable_for_history = cached_value.clone().map(wire_value_to_printable);
        self.record_compare_commit(exec, printable_for_history);
        if is_replay {
            self.replay.commit_phrase(
                CommitParams {
                    phrase_id,
                    module: &exec.module,
                    kind: exec.kind,
                    entry: eval_entry,
                    is_task: exec.is_task,
                    action: exec.action.clone(),
                    all_effects: exec.all_effects.clone(),
                    cached_value,
                    cached_shape,
                    own_modules,
                    entry_artifact: &output.entry_artifact,
                    artifacts: &output.artifacts,
                },
                &mut self.prior_phrases,
                commit,
            );
        } else {
            self.prior_phrases.push(commit);
        }
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn execute_phrase(
        &mut self,
        exec: PhraseExec<'_>,
        interrupt: &Arc<AtomicBool>,
    ) -> EngineResponse {
        let is_replay = self.capability == SessionCapability::Replay;
        if is_replay {
            match self.replay.check_before_replay() {
                Ok(notices) => self.last_replay_notices = notices,
                Err(message) => return self.rollback_error(message),
            }
        }
        let phrase_id = u32::try_from(self.prior_phrases.len() + 1).unwrap_or(u32::MAX);
        self.chunk_seq = self.chunk_seq.saturating_add(1);
        let empty = BTreeSet::new();
        let extra_own = if is_replay {
            self.replay.prior_modules()
        } else {
            Vec::new()
        };
        let prepared = {
            let session = self.session_lock();
            build_phrase_program(
                session.sources(),
                &exec.compilation,
                &exec.module,
                phrase_id,
                exec.user_input,
                if is_replay {
                    &empty
                } else {
                    &self.emitted_builtins
                },
                &extra_own,
            )
        };
        let own_modules = if is_replay {
            exec.compilation
                .modules
                .iter()
                .map(|m| (*m.ir).clone())
                .collect()
        } else {
            Vec::new()
        };
        let mut req_options = self.options.clone();
        req_options.push(OptionValue {
            key: "session.chunk_seq".to_owned(),
            value: self.chunk_seq.to_string(),
        });
        req_options.extend(prepared.extra_options);
        req_options.extend(exec.extra_options.clone());

        let interface_bytes = encode_interface_summary(&exec.module, &exec.exports);
        let request = PhraseRequest {
            backend: self.pin.clone(),
            phrase_id,
            module: exec.module.clone(),
            kind: exec.kind,
            entry: exec.entry.clone(),
            is_task: exec.is_task,
            show_entry: exec.show_entry.clone(),
            exports: exec.exports.clone(),
            program: prepared.program.to_cbor(),
            prior_phrases: self.prior_phrases.clone(),
            options: req_options,
        };
        let output = match emit_phrase(&*self.backend, &request, self.verify_determinism) {
            Ok(out) => out,
            Err(Failure::Rejected(d)) => {
                return self.rollback_error(format_backend_diagnostics(&d));
            }
            Err(err) => {
                return self.rollback_error(format!("backend phrase emission failed: {err}"));
            }
        };
        if let Err(err) = self.session_dir.write_artifacts(&output.artifacts) {
            return self.rollback_error(err);
        }
        if !is_replay {
            for art in &output.artifacts {
                if let Some(stem) = art.path.strip_suffix(".js") {
                    let mod_name = stem.replace('/', ".");
                    if mod_name != exec.module {
                        self.emitted_builtins.insert(mod_name);
                    }
                }
            }
        }
        let Some(runner) = self.runner.as_mut() else {
            return self.rollback_error("session runner unavailable".to_owned());
        };
        if let Err(err) = runner.load(phrase_id, &exec.module, &output.entry_artifact) {
            return self.rollback_error(err);
        }

        let eval_limits = wire_limits_for(is_replay, exec.kind, self.print_options.limits);
        let expected_shape = exec.expected_type.as_ref().and_then(|t| t.shape.clone());
        let eval_entry = output.entry_symbol.clone().or_else(|| exec.entry.clone());
        let eval_msg = HostMessage::Eval {
            phrase_id,
            module: exec.module.clone(),
            entry: eval_entry.clone(),
            is_task: exec.is_task,
            show_entry: exec.show_entry.clone(),
            expected_type: exec.expected_type.clone(),
            limits: Some(eval_limits),
            action: exec.action.clone(),
        };

        match runner.eval(phrase_id, &eval_msg, interrupt) {
            EvalWaitOutcome::Result {
                outcome,
                stdout,
                elapsed_ms,
                build_ms,
                run_ms,
                ..
            } => {
                self.last_elapsed_ms = Some(elapsed_ms);
                self.last_timing = Some(PhraseTiming {
                    elapsed_ms,
                    build_ms,
                    run_ms,
                });
                let commit = PriorPhrase {
                    id: phrase_id,
                    module: exec.module.clone(),
                    exports: exec.exports.clone(),
                    artifact_path: Some(output.entry_artifact.clone()),
                    interface: interface_bytes,
                };
                match outcome {
                    EvalResult::Value { value } => {
                        self.commit_accepted(
                            is_replay,
                            phrase_id,
                            &exec,
                            eval_entry,
                            Some(value.clone()),
                            expected_shape,
                            own_modules,
                            &output,
                            commit,
                        );
                        let printable = wire_value_to_printable(value);
                        let formatted = format_repl_value(
                            &printable,
                            exec.display_ty.as_ref(),
                            &self.print_options,
                            self.max_value_bytes,
                        );
                        self.last_printable = Some(printable);
                        EngineResponse::Output {
                            stdout,
                            result: Some(formatted),
                        }
                    }
                    EvalResult::Declaration => {
                        self.commit_accepted(
                            is_replay,
                            phrase_id,
                            &exec,
                            eval_entry,
                            None,
                            None,
                            own_modules,
                            &output,
                            commit,
                        );
                        EngineResponse::Output {
                            stdout,
                            result: exec.declaration_label,
                        }
                    }
                    EvalResult::TypedError {
                        rendered,
                        error_type,
                    } => {
                        self.session_lock().rollback_last();
                        typed_error_response(stdout, rendered, error_type, exec.err_type.as_ref())
                    }
                    EvalResult::UnhandledEffect { effect, op } => {
                        self.session_lock().rollback_last();
                        unhandled_effect_response(stdout, &effect, &op)
                    }
                    EvalResult::Fault { message } => {
                        self.session_lock().rollback_last();
                        EngineResponse::Error {
                            stdout,
                            message: format_fault_message(message),
                        }
                    }
                }
            }
            EvalWaitOutcome::Interrupted {
                finalized,
                stdout,
                killed_after_grace,
                ..
            } => {
                self.last_interrupt_finalized = Some(finalized);
                self.last_killed_after_grace = killed_after_grace;
                self.session_lock().rollback_last();
                if killed_after_grace {
                    self.runner = None;
                }
                EngineResponse::Interrupted { stdout }
            }
            EvalWaitOutcome::ProtocolError(message) => self.rollback_error(message),
        }
    }
}

pub use super::backend_types::capability_label;
