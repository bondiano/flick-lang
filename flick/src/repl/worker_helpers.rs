//! Panic formatting, cross-thread slot queries, and journal replay helpers for [`super::worker`].

use std::any::Any;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::mpsc::{self, Sender};

use flick_core::repl::{ReplCompletion, SessionPhraseKind};

use super::engine::{ReloadMode, ReloadOutcome};
use super::recovery::SessionLog;
use super::worker_loop::{WorkerRequest, WorkerTxSlot};

pub(super) fn panic_message(payload: &Box<dyn Any + Send>) -> String {
    if let Some(msg) = payload.downcast_ref::<&str>() {
        (*msg).to_owned()
    } else if let Some(msg) = payload.downcast_ref::<String>() {
        msg.clone()
    } else {
        "unknown panic payload".to_owned()
    }
}

pub(super) fn format_panic_report(phrase: &str, panic_msg: &str) -> String {
    let snippet: String = phrase
        .lines()
        .next()
        .unwrap_or(phrase)
        .chars()
        .take(60)
        .collect();
    format!(
        "internal REPL error while evaluating `{snippet}`: {panic_msg}\n\
         session restarted and previous declarations restored (run with RUST_BACKTRACE=1 for a backtrace)"
    )
}

pub(super) fn complete_via_slot(
    slot: &WorkerTxSlot,
    input: &str,
    at: u32,
    dotted: bool,
) -> Vec<ReplCompletion> {
    let Some(tx) = slot.lock().ok().and_then(|g| g.clone()) else {
        return Vec::new();
    };
    let (reply_tx, reply_rx) = mpsc::channel();
    if tx
        .send(WorkerRequest::Complete {
            input: input.to_owned(),
            at,
            dotted,
            reply: reply_tx,
        })
        .is_err()
    {
        return Vec::new();
    }
    reply_rx
        .recv()
        .ok()
        .and_then(Result::ok)
        .unwrap_or_default()
}

pub(super) fn reload_via_slot(slot: &WorkerTxSlot, mode: ReloadMode) -> ReloadOutcome {
    let Some(tx) = slot.lock().ok().and_then(|g| g.clone()) else {
        return ReloadOutcome::Error {
            diagnostics: Vec::new(),
            message: "REPL worker is not running".to_owned(),
            already_reported: false,
        };
    };
    let (reply_tx, reply_rx) = mpsc::channel();
    if tx
        .send(WorkerRequest::Reload {
            mode,
            reply: reply_tx,
        })
        .is_err()
    {
        return ReloadOutcome::Error {
            diagnostics: Vec::new(),
            message: "REPL worker disconnected during reload".to_owned(),
            already_reported: false,
        };
    }
    match reply_rx.recv() {
        Ok(Ok(outcome)) => outcome,
        Ok(Err(panic_msg)) => ReloadOutcome::Error {
            diagnostics: Vec::new(),
            message: format_panic_report(":reload", &panic_msg),
            already_reported: false,
        },
        Err(_) => ReloadOutcome::Error {
            diagnostics: Vec::new(),
            message: "REPL worker exited during reload".to_owned(),
            already_reported: false,
        },
    }
}

/// Replays `journal` onto a freshly started worker channel using the unified
/// 3-step `#1016` restore policy (declarations replay, plain-data `let!`
/// bindings restore as pure literals, non-data `let!` bindings stay lost).
pub(super) fn replay_journal_on_worker(tx: &Sender<WorkerRequest>, journal: &SessionLog) {
    for entry in journal.entries() {
        let interrupt = Arc::new(AtomicBool::new(false));
        match entry.kind {
            SessionPhraseKind::Import | SessionPhraseKind::Declaration => {
                let (reply_tx, reply_rx) = mpsc::channel();
                if tx
                    .send(WorkerRequest::ReplayDeclaration {
                        original_phrase_id: entry.id,
                        source: entry.source.clone(),
                        reply: reply_tx,
                    })
                    .is_ok()
                {
                    let _ = reply_rx.recv();
                }
            }
            SessionPhraseKind::Redef => {
                let (reply_tx, reply_rx) = mpsc::channel();
                if tx
                    .send(WorkerRequest::Redef {
                        decl: entry.source.clone(),
                        reply: reply_tx,
                    })
                    .is_ok()
                {
                    let _ = reply_rx.recv();
                }
            }
            SessionPhraseKind::Handle => {
                let (reply_tx, reply_rx) = mpsc::channel();
                if tx
                    .send(WorkerRequest::Handle {
                        expr: entry.source.clone(),
                        interrupt,
                        exec_started: None,
                        reply: reply_tx,
                    })
                    .is_ok()
                {
                    let _ = reply_rx.recv();
                }
            }
            SessionPhraseKind::Provide => {
                let (reply_tx, reply_rx) = mpsc::channel();
                if tx
                    .send(WorkerRequest::Provide {
                        expr: entry.source.clone(),
                        interrupt,
                        exec_started: None,
                        reply: reply_tx,
                    })
                    .is_ok()
                {
                    let _ = reply_rx.recv();
                }
            }
            SessionPhraseKind::LetBang => {
                if entry.let_bang_binders.is_empty() {
                    continue;
                }
                let mut reasons = BTreeMap::new();
                for b in &entry.let_bang_binders {
                    if let Err(reason) = &b.literal_decl {
                        reasons.insert(b.name.clone(), reason.clone());
                    }
                }
                if !reasons.is_empty() {
                    let (reply_tx, reply_rx) = mpsc::channel();
                    if tx
                        .send(WorkerRequest::RestoreLostLetBang {
                            original_phrase_id: entry.id,
                            source: entry.source.clone(),
                            reasons,
                            reply: reply_tx,
                        })
                        .is_ok()
                    {
                        let _ = reply_rx.recv();
                    }
                }
                for b in &entry.let_bang_binders {
                    if let Ok(decl) = &b.literal_decl {
                        let (reply_tx, reply_rx) = mpsc::channel();
                        if tx
                            .send(WorkerRequest::Eval {
                                input: decl.clone(),
                                interrupt: Arc::clone(&interrupt),
                                exec_started: None,
                                reply: reply_tx,
                            })
                            .is_ok()
                        {
                            let _ = reply_rx.recv();
                        }
                    }
                }
            }
            SessionPhraseKind::Expression => {}
        }
    }
}
