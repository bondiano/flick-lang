//! [`ReplEngine`] trait implementation and recovery helpers for [`BackendReplEngine`].

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ide::Help;
use flick_core::repl::{
    CheckedBuffer, DependencyQuery, DocSection, PrintOptions, PrintableValue, PromoteCommand,
    Promoted, ReplCompletion, SearchLimit, SearchOutcome,
};
use flick_core::types::show_signature;

use super::backend_engine::BackendReplEngine;
use super::backend_types::{exec_for_eval, exec_for_handle, exec_for_provide};
#[cfg(feature = "vm")]
use super::bytecode::BytecodeView;
use super::compare::ComparePlan;
use super::compare::history::{HistoryEntry, build_compare_plan, find_missing_let_bang_binders};
use super::config::ReplayEffectsPolicy;
use super::engine::{
    CompletionHandle, EngineResponse, FixPreview, PhraseTiming, ReplEngine, SignatureHandle,
    StructuredDiag,
};
use super::recovery::CommittedPhrase;
use super::view::{CodeViewKind, CodeViewOptions, render_code_view};
use super::vm_errors;

impl ReplEngine for BackendReplEngine {
    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        if let Err(resp) = self.begin_eval() {
            return resp;
        }
        let entered = {
            let mut session = self.session_lock();
            session.enter(input).map(|a| exec_for_eval(a, input))
        };
        let exec = match entered {
            Ok(exec) => exec,
            Err(d) => return self.diag_error(&d),
        };
        let lost = {
            let mut session = self.session_lock();
            let lost = session.check_uses_lost_binding(&exec.compilation, &exec.module);
            if lost.is_some() {
                session.rollback_last();
            }
            lost
        };
        if let Some(lost) = lost {
            return EngineResponse::Error {
                stdout: String::new(),
                message: lost.diagnostic_message(),
            };
        }
        self.execute_phrase(exec, &interrupt)
    }

    fn handle(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        if let Err(resp) = self.begin_eval() {
            return resp;
        }
        let entered = {
            let mut session = self.session_lock();
            session.enter_handle(expr).map(|a| exec_for_handle(a, expr))
        };
        let exec = match entered {
            Ok(exec) => exec,
            Err(d) => return self.diag_error(&d),
        };
        let lost = {
            let mut session = self.session_lock();
            let lost = session.check_uses_lost_binding(&exec.compilation, &exec.module);
            if lost.is_some() {
                session.rollback_last();
            }
            lost
        };
        if let Some(lost) = lost {
            return EngineResponse::Error {
                stdout: String::new(),
                message: lost.diagnostic_message(),
            };
        }
        self.execute_phrase(exec, &interrupt)
    }

    fn provide(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        if let Err(resp) = self.begin_eval() {
            return resp;
        }
        let entered = {
            let mut session = self.session_lock();
            session
                .enter_provide(expr)
                .map(|a| exec_for_provide(a, expr))
        };
        let exec = match entered {
            Ok(exec) => exec,
            Err(d) => return self.diag_error(&d),
        };
        let lost = {
            let mut session = self.session_lock();
            let lost = session.check_uses_lost_binding(&exec.compilation, &exec.module);
            if lost.is_some() {
                session.rollback_last();
            }
            lost
        };
        if let Some(lost) = lost {
            return EngineResponse::Error {
                stdout: String::new(),
                message: lost.diagnostic_message(),
            };
        }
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
        let res = self.session_lock().type_of_expr(expr);
        match res {
            Ok(ty) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(show_signature(&ty)),
            },
            Err(d) => self.diag_error(&d),
        }
    }

    fn kind_of(&mut self, ty: &str) -> EngineResponse {
        let res = self.session_lock().kind_report(ty);
        match res {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(d) => self.diag_error(&d),
        }
    }

    fn info_of(&mut self, name: &str) -> EngineResponse {
        let res = self.session_lock().info_of(name);
        match res {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(d) => self.diag_error(&d),
        }
    }

    fn dependencies(&mut self, query: DependencyQuery, name: &str) -> EngineResponse {
        let res = self.session_lock().dependencies(query, name);
        match res {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(d) => self.diag_error(&d),
        }
    }

    fn browse(&mut self, module: &str) -> EngineResponse {
        let res = self.session_lock().browse_module(module);
        match res {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(d) => self.diag_error(&d),
        }
    }

    fn list_scope(&mut self, query: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(self.session_lock().list_scope(query)),
        }
    }

    fn search_outcome(
        &mut self,
        query: &str,
        limit: SearchLimit,
    ) -> Result<SearchOutcome, EngineResponse> {
        let outcome = self.session_lock().search(query, limit);
        outcome.map_err(|d| self.diag_error(&d))
    }

    fn doc_sections(&mut self, name: &str) -> Option<Vec<DocSection>> {
        self.session_lock().doc_sections(name).ok()
    }

    fn doc_of(&mut self, name: &str) -> EngineResponse {
        let options = self.print_options;
        let res = self.session_lock().doc_of(name, &options);
        match res {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(d) => self.diag_error(&d),
        }
    }

    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse {
        let res = self.session_lock().search_formatted(query, limit);
        match res {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(d) => self.diag_error(&d),
        }
    }

    fn code_view(
        &mut self,
        kind: CodeViewKind,
        expr: &str,
        options: CodeViewOptions,
    ) -> EngineResponse {
        let mut session = self.session_lock();
        render_code_view(
            &mut session,
            kind,
            expr,
            options,
            false,
            self.print_options.color,
        )
    }

    #[cfg(feature = "vm")]
    fn inspect_bytecode(
        &mut self,
        phrase: &str,
        options: CodeViewOptions,
    ) -> Result<BytecodeView, String> {
        BytecodeView::compile(
            &mut self.session_lock(),
            phrase,
            options,
            self.print_options.color,
        )
    }

    fn prepare_fix(&self) -> FixPreview {
        let session = self.session_lock();
        vm_errors::prepare_fix(&session, self.print_options.color)
    }

    fn set_print_options(&mut self, options: PrintOptions) {
        self.print_options = options;
    }

    fn set_max_value_bytes(&mut self, max_bytes: usize) {
        self.max_value_bytes = max_bytes;
    }

    fn set_replay_effects(&mut self, policy: ReplayEffectsPolicy) {
        self.replay.policy = policy;
    }

    fn defers_timeout_until_execution(&self) -> bool {
        true
    }

    fn replay_notices(&self) -> &[String] {
        &self.last_replay_notices
    }

    fn last_timing(&self) -> Option<PhraseTiming> {
        self.last_timing
    }

    fn backend_name(&self) -> &str {
        &self.name
    }

    fn interrupt_note(&self) -> Option<&str> {
        self.last_killed_after_grace
            .then_some("session runner terminated after grace period")
    }

    fn prepare_compare(&mut self, expr: &str) -> Result<ComparePlan, String> {
        let color = self.print_options.color;
        let missing = {
            let mut session = self.session_lock();
            find_missing_let_bang_binders(&mut session, &self.compare_history, expr, color)?
        };
        for (ei, bi, module, name) in missing {
            if let Some(val) = self.probe_live_let_bang_binder(&module, &name)
                && let HistoryEntry::LetBang { binders, .. } =
                    &mut self.compare_history.entries_mut()[ei]
            {
                binders[bi].value = Some(val);
            }
        }
        let mut session = self.session.lock().expect("REPL session lock poisoned");
        build_compare_plan(
            &mut session,
            &mut self.compare_history,
            expr,
            color,
            |_, _, _, _| None,
        )
    }

    fn take_last_printable(&mut self) -> Option<PrintableValue> {
        self.last_printable.take()
    }

    fn complete(&self, input: &str, at: u32, dotted: bool) -> Vec<ReplCompletion> {
        self.session_lock().complete_pending(input, at, dotted)
    }

    fn signature_handle(&self) -> Option<SignatureHandle> {
        let session = Arc::clone(&self.session);
        Some(Arc::new(move |input, at| {
            session.lock().ok()?.signature_help_pending(input, at)
        }))
    }

    fn completion_handle(&self) -> Option<CompletionHandle> {
        let session = Arc::clone(&self.session);
        Some(Arc::new(move |input, at, dotted| {
            session
                .lock()
                .map_or_default(|guard| guard.complete_pending(input, at, dotted))
        }))
    }

    fn take_last_committed_phrase(&mut self) -> Option<CommittedPhrase> {
        self.last_committed.take()
    }

    fn replay_declaration(
        &mut self,
        original_phrase_id: usize,
        source: &str,
    ) -> Result<bool, String> {
        if let Err(EngineResponse::Error { message, .. }) = self.begin_eval() {
            return Err(message);
        }
        let exec = {
            let mut session = self.session_lock();
            match session.enter(source) {
                Ok(accepted) => exec_for_eval(accepted, source),
                Err(d) => {
                    return Err(vm_errors::render_diagnostics(
                        &session,
                        &d,
                        self.print_options.color,
                    ));
                }
            }
        };
        let lost = {
            let mut session = self.session_lock();
            if let Some(lost) = session.check_uses_lost_binding(&exec.compilation, &exec.module) {
                session.rollback_last();
                session
                    .enter_lost_declaration(original_phrase_id, source, &lost)
                    .map_err(|d| {
                        vm_errors::render_diagnostics(&session, &d, self.print_options.color)
                    })?;
                true
            } else {
                false
            }
        };
        if lost {
            return Ok(false);
        }
        let interrupt = Arc::new(AtomicBool::new(false));
        match self.execute_phrase(exec, &interrupt) {
            EngineResponse::Output { .. } => Ok(true),
            EngineResponse::TypedError { message, .. } | EngineResponse::Error { message, .. } => {
                Err(message)
            }
            EngineResponse::UnhandledEffect { hint, .. } => Err(hint),
            EngineResponse::Interrupted { .. } => Err("interrupted".to_owned()),
        }
    }

    fn restore_lost_let_bang(
        &mut self,
        original_phrase_id: usize,
        source: &str,
        reasons: &BTreeMap<String, String>,
    ) -> Result<(), String> {
        let mut session = self.session_lock();
        session
            .enter_lost_let_bang(original_phrase_id, source, reasons)
            .map(|_| ())
            .map_err(|d| vm_errors::render_diagnostics(&session, &d, self.print_options.color))
    }

    fn lost_binding_names(&self) -> Vec<String> {
        self.session_lock()
            .lost_bindings()
            .values()
            .filter(|lost| lost.origin_name.is_none())
            .map(|lost| lost.name.clone())
            .collect()
    }

    fn measure_time(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        super::measure::run_time_loop(self, args, &interrupt, |eng, expr, int| {
            let prev_suppress = eng.suppressing_show;
            let prev_prior_len = eng.prior_phrases.len();
            eng.suppressing_show = true;
            let resp = eng.eval(expr, int);
            eng.suppressing_show = prev_suppress;
            if matches!(resp, EngineResponse::Output { .. }) {
                eng.session_lock().rollback_last();
                eng.prior_phrases.truncate(prev_prior_len);
                eng.last_committed = None;
            }
            resp
        })
    }

    fn measure_alloc(&mut self, _args: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("not available on {}", self.name),
        }
    }

    fn measure_profile(&mut self, _args: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("not available on {}", self.name),
        }
    }

    fn render_saved_module(&mut self, module_name: &str) -> Result<String, String> {
        self.session_lock().render_saved_module(module_name)
    }

    fn promote(&mut self, command: PromoteCommand) -> Result<Promoted, String> {
        self.session_lock().promote(command)
    }

    fn phrase_source(&self, phrase_id: Option<usize>) -> Option<String> {
        let session = self.session_lock();
        match phrase_id {
            Some(id) => session.phrase_by_id(id).map(|p| p.source.clone()),
            None => session.phrase_log().last().map(|p| p.source.clone()),
        }
    }

    fn resolve_load_path(&self, path: &Path) -> PathBuf {
        if path.is_absolute() {
            return path.to_path_buf();
        }
        if let Some(root) = self.project_root.as_deref() {
            let candidate = root.join(path);
            if candidate.exists() {
                return candidate;
            }
        }
        path.to_path_buf()
    }

    fn last_diagnostics(&self) -> Vec<StructuredDiag> {
        self.last_diagnostics.clone()
    }

    fn check_buffer(&mut self, path: &Path, text: &str) -> Result<CheckedBuffer, String> {
        Ok(self.session_lock().check_buffer(path, text))
    }

    fn signature_help_pending(&self, input: &str, at: u32) -> Option<Help> {
        self.session_lock().signature_help_pending(input, at)
    }

    fn hover_pending(&self, input: &str, at: u32) -> Option<(String, (u32, u32))> {
        let mut idx = (at as usize).min(input.len());
        while idx > 0 && !input.is_char_boundary(idx) {
            idx -= 1;
        }
        self.session_lock()
            .hover_pending(input, u32::try_from(idx).unwrap_or(u32::MAX))
    }

    fn session_history(&self) -> Vec<(usize, String)> {
        self.session_lock()
            .phrase_log()
            .iter()
            .map(|p| (p.id, p.source.clone()))
            .collect()
    }

    fn shutdown(&mut self) -> Result<(), String> {
        if let Some(mut runner) = self.runner.take() {
            runner.shutdown();
        }
        Ok(())
    }
}
