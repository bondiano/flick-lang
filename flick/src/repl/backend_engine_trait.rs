//! [`ReplEngine`] trait implementation for [`BackendReplEngine`].

use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_backend::session::PhraseKind;
use flick_core::repl::{PrintOptions, PrintableValue, ReplCompletion, SearchLimit};
use flick_core::types::show_signature;

use super::backend_engine::BackendReplEngine;
use super::backend_types::{PhraseExec, exec_for_eval, exec_for_handle, exec_for_provide};
use super::compare::ComparePlan;
use super::compare::history::{
    CAPTURE_LIMITS, HistoryEntry, build_compare_plan, find_missing_let_bang_binders,
};
use super::config::ReplayEffectsPolicy;
use super::engine::{CompletionHandle, EngineResponse, FixPreview, PhraseTiming, ReplEngine};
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
                if binders.len() == 1 {
                    binders[0].value = printable;
                }
                self.compare_history
                    .record_let_bang(exec.module.clone(), binders);
            }
            PhraseKind::Declaration => match exec.action.as_deref() {
                Some(action) if action.starts_with("install_handler") => {
                    self.compare_history
                        .record_handle(exec.module.clone(), exec.user_input.to_owned());
                }
                Some("install_layer") => {
                    self.compare_history
                        .record_provide(exec.module.clone(), exec.user_input.to_owned());
                }
                _ => {
                    self.compare_history
                        .record_decl(exec.module.clone(), exec.user_input.to_owned());
                }
            },
            PhraseKind::Expression => {}
        }
    }

    fn probe_live_let_bang_binder(&mut self, module: &str, name: &str) -> Option<PrintableValue> {
        let prev_limits = self.print_options.limits;
        self.print_options.limits = CAPTURE_LIMITS;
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

    fn shutdown(&mut self) -> Result<(), String> {
        if let Some(mut runner) = self.runner.take() {
            runner.shutdown();
        }
        Ok(())
    }
}
