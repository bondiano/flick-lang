//! [`ReplEngine`] trait implementation and recovery helpers for [`BackendReplEngine`].

use std::collections::BTreeMap;
use std::mem;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_backend::session::{PhraseKind, SessionCapability};
use flick_core::repl::{
    PrintOptions, PrintableValue, ReplCompletion, SearchLimit, SessionPhraseKind,
};
use flick_core::types::show_signature;

use super::backend_engine::BackendReplEngine;
use super::backend_session::SessionRunner;
use super::backend_types::{PhraseExec, exec_for_eval, exec_for_handle, exec_for_provide};
use super::compare::ComparePlan;
use super::compare::history::{
    CAPTURE_LIMITS, HistoryEntry, build_compare_plan, find_missing_let_bang_binders,
};
use super::config::ReplayEffectsPolicy;
use super::engine::{
    CompletionHandle, EngineResponse, FixPreview, PhraseTiming, ReplEngine, StructuredDiag,
};
use super::recovery::{CommittedPhrase, build_cached_binders};
use super::view::{CodeViewKind, CodeViewOptions, render_code_view};
use super::vm_errors;

impl BackendReplEngine {
    pub(super) fn record_compare_commit(
        &mut self,
        exec: &PhraseExec<'_>,
        printable: Option<PrintableValue>,
    ) {
        match exec.kind {
            PhraseKind::LetBang => {
                let mut binders = exec.let_bang_binders.clone();
                if binders.len() == 1 && printable.is_some() {
                    binders[0].value = printable;
                } else if !binders.is_empty()
                    && self.capability() == SessionCapability::Live
                    && self.runner.as_ref().is_some_and(SessionRunner::is_alive)
                {
                    for binder in &mut binders {
                        if binder.value.is_none() {
                            binder.value =
                                self.probe_live_let_bang_binder(&exec.module, &binder.name);
                        }
                    }
                }
                let snapshots: Vec<(String, Option<PrintableValue>)> = binders
                    .iter()
                    .map(|b| (b.name.clone(), b.value.clone()))
                    .collect();
                self.session_lock()
                    .set_let_bang_snapshots(&exec.module, snapshots);
                let cached = build_cached_binders(&binders, &exec.type_ctx);
                self.compare_history
                    .record_let_bang(exec.module.clone(), binders);
                self.last_committed = Some(CommittedPhrase {
                    kind: SessionPhraseKind::LetBang,
                    source: exec.user_input.to_owned(),
                    let_bang_binders: cached,
                });
            }
            PhraseKind::Declaration => match exec.action.as_deref() {
                Some(action) if action.starts_with("install_handler") => {
                    self.compare_history
                        .record_handle(exec.module.clone(), exec.user_input.to_owned());
                    self.last_committed = Some(CommittedPhrase {
                        kind: SessionPhraseKind::Handle,
                        source: exec.user_input.to_owned(),
                        let_bang_binders: Vec::new(),
                    });
                }
                Some("install_layer") => {
                    self.compare_history
                        .record_provide(exec.module.clone(), exec.user_input.to_owned());
                    self.last_committed = Some(CommittedPhrase {
                        kind: SessionPhraseKind::Provide,
                        source: exec.user_input.to_owned(),
                        let_bang_binders: Vec::new(),
                    });
                }
                _ => {
                    self.compare_history
                        .record_decl(exec.module.clone(), exec.user_input.to_owned());
                    let kind = self
                        .session_lock()
                        .phrase_log()
                        .last()
                        .map_or(SessionPhraseKind::Declaration, |p| p.kind);
                    self.last_committed = Some(CommittedPhrase {
                        kind,
                        source: exec.user_input.to_owned(),
                        let_bang_binders: Vec::new(),
                    });
                }
            },
            PhraseKind::Expression => {
                self.last_committed = Some(CommittedPhrase {
                    kind: SessionPhraseKind::Expression,
                    source: exec.user_input.to_owned(),
                    let_bang_binders: Vec::new(),
                });
            }
        }
    }

    fn probe_live_let_bang_binder(&mut self, module: &str, name: &str) -> Option<PrintableValue> {
        let prev_limits = self.print_options.limits;
        let prev_timing = self.last_timing;
        let prev_elapsed = self.last_elapsed_ms;
        let prev_printable = self.last_printable.take();
        let prev_notices = mem::take(&mut self.last_replay_notices);
        let prev_committed = self.last_committed.take();
        let prev_suppress = self.suppressing_show;

        self.print_options.limits = CAPTURE_LIMITS;
        self.suppressing_show = true;
        let prev_prior_len = self.prior_phrases.len();
        let qualified = format!("{module}.{name}");
        let interrupt = Arc::new(AtomicBool::new(false));
        let resp = self.eval(&qualified, Arc::clone(&interrupt));
        let value = if matches!(resp, EngineResponse::Output { .. }) {
            let val = self.last_printable.take();
            self.session_lock().rollback_last();
            self.prior_phrases.truncate(prev_prior_len);
            val
        } else {
            let resp2 = self.eval(name, interrupt);
            if matches!(resp2, EngineResponse::Output { .. }) {
                let val = self.last_printable.take();
                self.session_lock().rollback_last();
                self.prior_phrases.truncate(prev_prior_len);
                val
            } else {
                None
            }
        };

        self.print_options.limits = prev_limits;
        self.last_timing = prev_timing;
        self.last_elapsed_ms = prev_elapsed;
        self.last_printable = prev_printable;
        self.last_replay_notices = prev_notices;
        self.last_committed = prev_committed;
        self.suppressing_show = prev_suppress;
        value
    }
}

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
        let res = self.session_lock().kind_of_type(ty);
        match res {
            Ok(kind) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(kind.to_string()),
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

    fn phrase_source(&self, phrase_id: Option<usize>) -> Option<String> {
        let session = self.session_lock();
        match phrase_id {
            Some(id) => session.phrase_by_id(id).map(|p| p.source.clone()),
            None => session.phrase_log().last().map(|p| p.source.clone()),
        }
    }

    fn last_diagnostics(&self) -> Vec<StructuredDiag> {
        self.last_diagnostics.clone()
    }

    fn complete_pending(&self, input: &str, at: u32) -> Vec<ReplCompletion> {
        let dotted = input[..(at as usize).min(input.len())].ends_with('.');
        self.session_lock().complete_pending(input, at, dotted)
    }

    fn hover_pending(&self, input: &str, at: u32) -> Option<(String, (u32, u32))> {
        self.session_lock().hover_pending(input, at)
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
