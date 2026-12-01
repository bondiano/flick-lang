//! Records committed backend phrases and captures replayable binding values.

use std::mem;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_backend::session::{PhraseKind, SessionCapability};
use flick_core::repl::{PrintableValue, SessionPhraseKind};

use super::backend_engine::BackendReplEngine;
use super::backend_session::SessionRunner;
use super::backend_types::PhraseExec;
use super::compare::history::CAPTURE_LIMITS;
use super::engine::{EngineResponse, ReplEngine};
use super::recovery::{CommittedPhrase, build_cached_binders};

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

    pub(super) fn probe_live_let_bang_binder(
        &mut self,
        module: &str,
        name: &str,
    ) -> Option<PrintableValue> {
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
