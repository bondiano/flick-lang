//! Backend-neutral REPL engine driving any backend implementing the optional
//! `flick:backend/session@0.1.0` interface (`live` or `replay`) over the
//! versioned framed CBOR stdio protocol.

use std::collections::BTreeSet;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_backend::session::protocol::{
    EvalResult, HostMessage, PROTOCOL_VERSION, WirePrintLimits,
};
use flick_backend::session::{
    BackendSession, PhraseRequest, PriorPhrase, SessionCapability, SessionConfig, emit_phrase,
    open_session,
};
use flick_backend::{BackendPin, Environment, OptionValue, Profile};
use flick_core::diagnostics::Diagnostic;
use flick_core::repl::{PrintOptions, SearchLimit, Session};
use flick_core::types::show_signature;

use super::backend_prepare::{build_phrase_program, link_runtime_package};
use super::backend_session::{
    EvalWaitOutcome, SessionRunner, TempSessionDir, wire_value_to_printable,
};
use super::backend_types::{
    PhraseExec, encode_interface_summary, exec_for_eval, exec_for_handle, exec_for_provide,
    typed_error_response, unhandled_effect_response,
};
use super::engine::{EngineResponse, FixPreview, ReplEngine};
use super::output::{DEFAULT_MAX_VALUE_BYTES, format_repl_value};
use super::view::{CodeViewKind, CodeViewOptions, render_code_view};
use super::vm_errors;

/// REPL engine that drives any backend exporting `flick:backend/session@0.1.0`.
pub struct BackendReplEngine {
    name: String,
    backend: Arc<dyn BackendSession + Send + Sync>,
    pin: BackendPin,
    capability: SessionCapability,
    options: Vec<OptionValue>,
    session: Session,
    print_options: PrintOptions,
    max_value_bytes: usize,
    prior_phrases: Vec<PriorPhrase>,
    emitted_builtins: BTreeSet<String>,
    chunk_seq: u64,
    session_dir: TempSessionDir,
    runner: Option<SessionRunner>,
    verify_determinism: bool,
    last_interrupt_finalized: Option<bool>,
    last_killed_after_grace: bool,
    last_elapsed_ms: Option<u64>,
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
        link_runtime_package(session_dir.path(), project_root)?;
        let runner = SessionRunner::spawn(
            &plan,
            capability_label(capability),
            session_dir.path(),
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
        Self {
            name,
            backend,
            pin,
            capability,
            options,
            session: Session::with_target(environment.backend),
            print_options,
            max_value_bytes: DEFAULT_MAX_VALUE_BYTES,
            prior_phrases: Vec::new(),
            emitted_builtins: BTreeSet::new(),
            chunk_seq: 0,
            session_dir,
            runner: Some(runner),
            verify_determinism: true,
            last_interrupt_finalized: None,
            last_killed_after_grace: false,
            last_elapsed_ms: None,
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

    #[cfg(test)]
    pub fn ping(&mut self, seq: u64) -> Result<(), String> {
        let Some(runner) = self.runner.as_mut() else {
            return Err("session runner is not running".to_owned());
        };
        runner.ping(seq)
    }

    fn diag_error(&self, diagnostics: &[Diagnostic]) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: vm_errors::render_diagnostics(
                &self.session,
                diagnostics,
                self.print_options.color,
            ),
        }
    }

    fn begin_eval(&mut self) -> Result<(), EngineResponse> {
        let was_killed = self.last_killed_after_grace;
        self.last_interrupt_finalized = None;
        self.last_killed_after_grace = false;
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

    #[allow(clippy::too_many_lines)]
    fn execute_phrase(
        &mut self,
        exec: PhraseExec<'_>,
        interrupt: &Arc<AtomicBool>,
    ) -> EngineResponse {
        let phrase_id = u32::try_from(self.prior_phrases.len() + 1).unwrap_or(u32::MAX);
        self.chunk_seq = self.chunk_seq.saturating_add(1);
        let prepared = build_phrase_program(
            self.session.sources(),
            &exec.compilation,
            &exec.module,
            phrase_id,
            exec.user_input,
            &self.emitted_builtins,
        );
        let mut req_options = self.options.clone();
        req_options.push(OptionValue {
            key: "session.chunk_seq".to_owned(),
            value: self.chunk_seq.to_string(),
        });
        req_options.extend(prepared.extra_options);
        req_options.extend(exec.extra_options);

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
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("backend phrase emission failed: {err}"),
                };
            }
        };

        if let Err(err) = self.session_dir.write_artifacts(&output.artifacts) {
            self.session.rollback_last();
            return EngineResponse::Error {
                stdout: String::new(),
                message: err,
            };
        }
        for artifact in &output.artifacts {
            if let Some(stem) = artifact.path.strip_suffix(".js") {
                let mod_name = stem.replace('/', ".");
                if mod_name != exec.module {
                    self.emitted_builtins.insert(mod_name);
                }
            }
        }

        let Some(runner) = self.runner.as_mut() else {
            self.session.rollback_last();
            return EngineResponse::Error {
                stdout: String::new(),
                message: "session runner unavailable".to_owned(),
            };
        };

        if let Err(err) = runner.load(phrase_id, &exec.module, &output.entry_artifact) {
            self.session.rollback_last();
            return EngineResponse::Error {
                stdout: String::new(),
                message: err,
            };
        }

        let eval_msg = HostMessage::Eval {
            phrase_id,
            module: exec.module.clone(),
            entry: output.entry_symbol.or(exec.entry),
            is_task: exec.is_task,
            show_entry: exec.show_entry,
            expected_type: exec.expected_type,
            limits: Some(WirePrintLimits {
                max_depth: self.print_options.limits.max_depth,
                max_list_items: self.print_options.limits.max_list_items,
                max_record_fields: self.print_options.limits.max_record_fields,
            }),
            action: exec.action,
        };

        match runner.eval(phrase_id, &eval_msg, interrupt) {
            EvalWaitOutcome::Result {
                outcome,
                stdout,
                elapsed_ms,
                ..
            } => {
                self.last_elapsed_ms = Some(elapsed_ms);
                let commit = PriorPhrase {
                    id: phrase_id,
                    module: exec.module,
                    exports: exec.exports,
                    artifact_path: Some(output.entry_artifact),
                    interface: interface_bytes,
                };
                match outcome {
                    EvalResult::Value { value } => {
                        self.prior_phrases.push(commit);
                        let printable = wire_value_to_printable(value);
                        let formatted = format_repl_value(
                            &printable,
                            exec.display_ty.as_ref(),
                            &self.print_options,
                            self.max_value_bytes,
                        );
                        EngineResponse::Output {
                            stdout,
                            result: Some(formatted),
                        }
                    }
                    EvalResult::Declaration => {
                        self.prior_phrases.push(commit);
                        EngineResponse::Output {
                            stdout,
                            result: exec.declaration_label,
                        }
                    }
                    EvalResult::TypedError {
                        rendered,
                        error_type,
                    } => {
                        self.session.rollback_last();
                        typed_error_response(stdout, rendered, error_type, exec.err_type.as_ref())
                    }
                    EvalResult::UnhandledEffect { effect, op } => {
                        self.session.rollback_last();
                        unhandled_effect_response(stdout, &effect, &op)
                    }
                    EvalResult::Fault { message } => {
                        self.session.rollback_last();
                        EngineResponse::Error {
                            stdout,
                            message: format!("runtime error: {message}"),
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
                self.session.rollback_last();
                if killed_after_grace {
                    self.runner = None;
                }
                EngineResponse::Interrupted { stdout }
            }
            EvalWaitOutcome::ProtocolError(message) => {
                self.session.rollback_last();
                EngineResponse::Error {
                    stdout: String::new(),
                    message,
                }
            }
        }
    }
}

impl ReplEngine for BackendReplEngine {
    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        if let Err(resp) = self.begin_eval() {
            return resp;
        }
        let exec = match self.session.enter(input) {
            Ok(accepted) => exec_for_eval(accepted, input),
            Err(diagnostics) => return self.diag_error(&diagnostics),
        };
        self.execute_phrase(exec, &interrupt)
    }

    fn handle(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        if let Err(resp) = self.begin_eval() {
            return resp;
        }
        let exec = match self.session.enter_handle(expr) {
            Ok(accepted) => exec_for_handle(accepted, expr),
            Err(diagnostics) => return self.diag_error(&diagnostics),
        };
        self.execute_phrase(exec, &interrupt)
    }

    fn provide(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        if let Err(resp) = self.begin_eval() {
            return resp;
        }
        let exec = match self.session.enter_provide(expr) {
            Ok(accepted) => exec_for_provide(accepted, expr),
            Err(diagnostics) => return self.diag_error(&diagnostics),
        };
        self.execute_phrase(exec, &interrupt)
    }

    fn spawn_bg(&mut self, _expr: &str) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("`:bg` is not supported yet on backend `{}`", self.name),
        }
    }

    fn list_jobs(&self) -> Vec<String> {
        Vec::new()
    }

    fn kill_job(&mut self, id: u64) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("no background job {id}"),
        }
    }

    fn type_of(&mut self, expr: &str) -> EngineResponse {
        match self.session.type_of_expr(expr) {
            Ok(ty) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(show_signature(&ty)),
            },
            Err(diagnostics) => self.diag_error(&diagnostics),
        }
    }

    fn kind_of(&mut self, ty: &str) -> EngineResponse {
        match self.session.kind_of_type(ty) {
            Ok(kind) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(kind.to_string()),
            },
            Err(diagnostics) => self.diag_error(&diagnostics),
        }
    }

    fn info_of(&mut self, name: &str) -> EngineResponse {
        match self.session.info_of(name) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => self.diag_error(&diagnostics),
        }
    }

    fn browse(&mut self, module: &str) -> EngineResponse {
        match self.session.browse_module(module) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => self.diag_error(&diagnostics),
        }
    }

    fn doc_of(&mut self, name: &str) -> EngineResponse {
        let options = self.print_options;
        match self.session.doc_of(name, &options) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => self.diag_error(&diagnostics),
        }
    }

    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse {
        match self.session.search_formatted(query, limit) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => self.diag_error(&diagnostics),
        }
    }

    fn code_view(
        &mut self,
        kind: CodeViewKind,
        expr: &str,
        options: CodeViewOptions,
    ) -> EngineResponse {
        render_code_view(
            &mut self.session,
            kind,
            expr,
            options,
            false,
            self.print_options.color,
        )
    }

    fn prepare_fix(&self) -> FixPreview {
        vm_errors::prepare_fix(&self.session, self.print_options.color)
    }

    fn set_print_options(&mut self, options: PrintOptions) {
        self.print_options = options;
    }

    fn set_max_value_bytes(&mut self, max_bytes: usize) {
        self.max_value_bytes = max_bytes;
    }

    fn backend_name(&self) -> &str {
        &self.name
    }

    fn interrupt_note(&self) -> Option<&str> {
        self.last_killed_after_grace
            .then_some("session runner terminated after grace period")
    }

    fn shutdown(&mut self) -> Result<(), String> {
        if let Some(mut runner) = self.runner.take() {
            runner.shutdown();
        }
        Ok(())
    }
}

pub use super::backend_types::capability_label;
