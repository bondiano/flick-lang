//! Project watches over `flick-repl/0.1` (#1536): `watch/add`, `watch/list`,
//! `watch/remove` and the `watch/changed` notification.
//!
//! The session owns the watches and evaluates them once for every client.
//! Each change gives a new snapshot with a larger `seq`, the same shape that
//! `watch/list` returns; a client applies a snapshot only when its `seq` is
//! greater than the last one it applied. Only connections that called
//! `watch/list` or `watch/add` receive `watch/changed`, so clients that know
//! only the older methods never see it.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, mpsc};

use flick_core::repl::ProjectRevision;
use serde_json::{Map, Value, json};

use super::handlers::ERR_INVALID_PARAMS;
use crate::lsp::protocol;
use crate::repl::engine::{ReloadOutcome, ReplEngine, StructuredDiag, severity_name};
use crate::repl::watches::{Watch, WatchFailure, WatchOp, WatchReply, WatchStatus};

type Clients = Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>;

/// The published state of the session's watches and who receives it.
#[derive(Default)]
pub(super) struct WatchFeed {
    seq: u64,
    /// The last snapshot published, without its `seq`.
    last: Option<Value>,
    /// What the last rejected save reported, until the revision moves on.
    rejected: Option<(ProjectRevision, Value)>,
    subscribers: BTreeSet<u64>,
}

impl WatchFeed {
    /// Remembers why a reload from the disk watcher was not accepted.
    pub(super) fn note_reload(&mut self, revision: ProjectRevision, outcome: &ReloadOutcome) {
        let rejected = match outcome {
            ReloadOutcome::Error {
                diagnostics,
                message,
                ..
            } => {
                // shortcut: no file or range, the engine does not expose its
                // source map; add them if an editor needs to place these
                let diagnostics: Vec<Value> = diagnostics
                    .iter()
                    .map(|d| {
                        json!({
                            "code": d.code.to_string(),
                            "severity": severity_name(d.severity),
                            "message": d.message,
                        })
                    })
                    .collect();
                json!({ "message": message, "diagnostics": diagnostics })
            }
            ReloadOutcome::NeedsConfirmation { report, .. } => {
                json!({ "message": report, "diagnostics": [] })
            }
            _ => return,
        };
        self.rejected = Some((revision, rejected));
    }

    /// Publishes a new snapshot to the subscribers when the watches, the
    /// revision or the rejected save changed since the last one.
    pub(super) fn publish<E: ReplEngine>(&mut self, engine: &mut E, clients: &Clients) {
        let revision = engine.project_revision();
        if self
            .rejected
            .as_ref()
            .is_some_and(|(at, _)| *at != revision)
        {
            self.rejected = None;
        }
        let watches = match engine.watch(WatchOp::List, Arc::default()) {
            WatchReply::Watches(watches) => watches,
            // a paused session or a backend without watches keeps the last snapshot
            WatchReply::Removed(_) | WatchReply::Refused(_) if self.last.is_some() => return,
            WatchReply::Removed(_) | WatchReply::Refused(_) => Vec::new(),
        };
        let mut body = json!({
            "revision": revision.as_u64(),
            "watches": watches.iter().map(watch_json).collect::<Vec<_>>(),
        });
        if let Some((_, rejected)) = &self.rejected {
            body["rejected"] = rejected.clone();
        }
        if self.last.as_ref() == Some(&body) {
            return;
        }
        self.seq += 1;
        self.last = Some(body);
        let note = protocol::notification("watch/changed", &self.snapshot());
        if let Ok(mut guard) = clients.lock() {
            self.subscribers.retain(|id| guard.contains_key(id));
            for id in &self.subscribers {
                if let Some(tx) = guard.get(id)
                    && tx.send(note.clone()).is_err()
                {
                    guard.remove(id);
                }
            }
        }
    }

    /// The last published snapshot with its `seq`.
    fn snapshot(&self) -> Value {
        let mut snapshot = self.last.clone().unwrap_or_else(|| json!({}));
        snapshot["seq"] = json!(self.seq);
        snapshot
    }

    fn subscribe(&mut self, client: Option<u64>) {
        self.subscribers.extend(client);
    }
}

/// Handles a `watch/*` method, or returns `None` for any other method.
pub(super) fn handle_watch_method<E: ReplEngine>(
    feed: &mut WatchFeed,
    engine: &mut E,
    method: &str,
    params: &Value,
    client: Option<u64>,
    interrupt: &Arc<AtomicBool>,
    clients: &Clients,
) -> Option<Result<Value, (i64, String)>> {
    let reply = match method {
        "watch/list" => {
            feed.subscribe(client);
            feed.publish(engine, clients);
            Ok(feed.snapshot())
        }
        "watch/add" => {
            feed.subscribe(client);
            params
                .get("expr")
                .and_then(Value::as_str)
                .ok_or_else(|| (ERR_INVALID_PARAMS, "`watch/add` requires `expr`".to_owned()))
                .map(|expr| {
                    interrupt.store(false, Ordering::Release);
                    let reply = engine.watch(WatchOp::Add(expr.to_owned()), Arc::clone(interrupt));
                    interrupt.store(false, Ordering::Release);
                    feed.publish(engine, clients);
                    match reply {
                        WatchReply::Watches(added) => json!({
                            "ok": true,
                            "seq": feed.seq,
                            "watch": added.first().map(watch_json),
                        }),
                        WatchReply::Removed(_) => json!({ "ok": false }),
                        WatchReply::Refused(failure) => refusal(&failure, expr),
                    }
                })
        }
        "watch/remove" => params
            .get("id")
            .and_then(Value::as_u64)
            .and_then(|id| u32::try_from(id).ok())
            .ok_or_else(|| {
                (
                    ERR_INVALID_PARAMS,
                    "`watch/remove` requires `id`".to_owned(),
                )
            })
            .map(|id| {
                let reply = engine.watch(WatchOp::Remove(id), Arc::default());
                feed.publish(engine, clients);
                match reply {
                    WatchReply::Removed(id) => {
                        json!({ "ok": true, "seq": feed.seq, "removed": id })
                    }
                    WatchReply::Watches(_) => json!({ "ok": false }),
                    WatchReply::Refused(failure) => {
                        json!({ "ok": false, "message": failure.message })
                    }
                }
            }),
        _ => return None,
    };
    Some(reply)
}

fn refusal(failure: &WatchFailure, expr: &str) -> Value {
    json!({
        "ok": false,
        "message": failure.message,
        "diagnostics": diagnostics_json(&failure.diagnostics, expr),
    })
}

/// One watch as the protocol shows it.
fn watch_json(watch: &Watch) -> Value {
    let mut out = Map::new();
    out.insert("id".into(), json!(watch.id));
    out.insert("expr".into(), json!(watch.expr));
    out.insert("attempted".into(), json!(watch.attempted().as_u64()));
    if let Some(last) = &watch.last {
        out.insert("value".into(), json!(last.value));
        out.insert("type".into(), json!(last.ty));
        out.insert("valueRevision".into(), json!(last.revision.as_u64()));
    }
    let status = match &watch.status {
        WatchStatus::Current => "current",
        WatchStatus::Carried { .. } => "carried",
        WatchStatus::Interrupted { .. } => "interrupted",
        WatchStatus::Kept { reason } => {
            out.insert("message".into(), json!(reason));
            "kept"
        }
        WatchStatus::Failed { failure, .. } => {
            out.insert("message".into(), json!(failure.message));
            let diagnostics = diagnostics_json(&failure.diagnostics, &watch.expr);
            out.insert("diagnostics".into(), json!(diagnostics));
            "failed"
        }
    };
    out.insert("status".into(), json!(status));
    Value::Object(out)
}

/// Diagnostics of a watch expression, with 0-based lines and UTF-16 columns
/// inside `expr`, in the shape `checkBuffer` uses.
fn diagnostics_json(diagnostics: &[StructuredDiag], expr: &str) -> Vec<Value> {
    let len = u32::try_from(expr.len()).unwrap_or(u32::MAX);
    diagnostics
        .iter()
        .map(|d| {
            let range = protocol::range(expr, d.start.min(len), d.end.min(len));
            json!({
                "code": d.code,
                "severity": d.severity,
                "message": d.message,
                "line": range["start"]["line"].as_u64().unwrap_or(0) + 1,
                "column": range["start"]["character"].as_u64().unwrap_or(0) + 1,
                "range": range,
            })
        })
        .collect()
}
