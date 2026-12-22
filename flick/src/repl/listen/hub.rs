//! Shared multi-client REPL session hub and `flick-repl/0.1` JSON-RPC dispatcher (`#1023`).
//!
//! Serializes all engine mutations through one dedicated session thread while
//! handling `interrupt` immediately on client reader threads via a shared atomic flag.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread::{self, JoinHandle};

use serde_json::{Value, json};

use super::handlers::{
    ERR_METHOD_NOT_FOUND, handle_check_buffer, handle_complete, handle_describe, handle_eval,
    handle_eval_buffer, handle_history, handle_inspect, handle_phrase_at, handle_restart,
    handle_set_backend, handle_signature_help, handle_type_at,
};
use super::watches::{WatchFeed, handle_watch_method};
use crate::lsp::protocol;
use crate::repl::engine::{ReloadMode, ReloadOutcome, ReplEngine, WatchReloadHandle};
use crate::repl::watch::ReplWatcher;

pub(super) const ERR_INTERNAL: i64 = -32603;

/// Handle to the shared per-project REPL session executor and client broadcast table.
pub struct SessionHub {
    tx: mpsc::Sender<HubJob>,
    interrupt: Arc<AtomicBool>,
    shutdown_flag: Arc<AtomicBool>,
    clients: Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
    next_client_id: AtomicU64,
    worker: Mutex<Option<JoinHandle<()>>>,
    /// Reloads the session on disk edits under `flick repl --listen --watch`.
    watcher: Mutex<Option<ReplWatcher>>,
}

enum HubJob {
    Request {
        id: Option<Value>,
        method: String,
        params: Value,
        reply_tx: Option<mpsc::Sender<Value>>,
        client: Option<u64>,
    },
    /// A reload the disk watcher asks for, run between client requests.
    Reload {
        mode: ReloadMode,
        reply: mpsc::Sender<ReloadOutcome>,
    },
}

impl SessionHub {
    /// Starts a shared session hub owning `engine` on a dedicated worker
    /// thread; with `watch_roots`, edits under them reload the session.
    pub fn start<E>(mut engine: E, watch_roots: Option<Vec<PathBuf>>) -> Arc<Self>
    where
        E: ReplEngine + Send + 'static,
    {
        let (tx, rx) = mpsc::channel::<HubJob>();
        let interrupt = Arc::new(AtomicBool::new(false));
        let shutdown_flag = Arc::new(AtomicBool::new(false));
        let clients: Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>> =
            Arc::new(Mutex::new(BTreeMap::new()));

        let worker_interrupt = Arc::clone(&interrupt);
        let worker_shutdown = Arc::clone(&shutdown_flag);
        let worker_clients = Arc::clone(&clients);
        let watch_files = watch_roots.is_some();

        let handle = thread::Builder::new()
            .name("flick-repl-hub".to_owned())
            .stack_size(16 * 1024 * 1024)
            .spawn(move || {
                let mut feed = WatchFeed::default();
                while let Ok(job) = rx.recv() {
                    let (id, method, params, reply_tx, client) = match job {
                        HubJob::Reload { mode, reply } => {
                            let outcome = engine.reload(mode);
                            feed.note_reload(engine.project_revision(), &outcome);
                            feed.publish(&mut engine, &worker_clients);
                            let _ = reply.send(outcome);
                            continue;
                        }
                        HubJob::Request {
                            id,
                            method,
                            params,
                            reply_tx,
                            client,
                        } => (id, method, params, reply_tx, client),
                    };
                    let name = normalize_method(&method);
                    let is_shutdown = name == "shutdown";
                    let reply = handle_watch_method(
                        &mut feed,
                        &mut engine,
                        name,
                        &params,
                        client,
                        &worker_interrupt,
                        &worker_clients,
                    )
                    .unwrap_or_else(|| {
                        let reply = dispatch_job(
                            &mut engine,
                            &method,
                            &params,
                            &worker_interrupt,
                            &worker_clients,
                            watch_files,
                        );
                        if changes_session(name) {
                            feed.publish(&mut engine, &worker_clients);
                        }
                        reply
                    });
                    if let (Some(id), Some(rtx)) = (id, reply_tx) {
                        let frame = match reply {
                            Ok(result) => protocol::response(&id, &result),
                            Err((code, msg)) => protocol::error(&id, code, &msg),
                        };
                        let _ = rtx.send(frame);
                    }
                    if is_shutdown {
                        let _ = engine.shutdown();
                        worker_shutdown.store(true, Ordering::Release);
                        break;
                    }
                }
            })
            .expect("spawn flick-repl-hub thread");

        let watcher = watch_roots.map(|roots| {
            let reload_tx = tx.clone();
            let reload: WatchReloadHandle = Arc::new(move |mode| {
                let (reply, outcome) = mpsc::channel();
                let _ = reload_tx.send(HubJob::Reload { mode, reply });
                // a hub that has shut down drops the job and its reply
                outcome.recv().unwrap_or(ReloadOutcome::Unchanged)
            });
            ReplWatcher::spawn(
                roots,
                reload,
                Arc::new(AtomicU64::new(0)),
                Arc::new(|line| eprintln!("{line}")),
            )
        });
        Arc::new(Self {
            tx,
            interrupt,
            shutdown_flag,
            clients,
            next_client_id: AtomicU64::new(1),
            worker: Mutex::new(Some(handle)),
            watcher: Mutex::new(watcher),
        })
    }

    /// Registers a client writer channel to receive notifications and responses.
    pub fn register_client(&self, sender: mpsc::Sender<Value>) -> u64 {
        let id = self.next_client_id.fetch_add(1, Ordering::Relaxed);
        if let Ok(mut guard) = self.clients.lock() {
            guard.insert(id, sender);
        }
        id
    }

    /// Removes a disconnected client from the broadcast table.
    pub fn unregister_client(&self, client_id: u64) {
        if let Ok(mut guard) = self.clients.lock() {
            guard.remove(&client_id);
        }
    }

    /// Returns `true` after a `shutdown` RPC has been processed.
    pub fn is_shutdown(&self) -> bool {
        self.shutdown_flag.load(Ordering::Acquire)
    }

    /// Triggers immediate interruption of any active evaluation.
    pub fn trigger_interrupt(&self) {
        self.interrupt.store(true, Ordering::Release);
    }

    /// Routes one JSON-RPC message received from `client_tx`.
    ///
    /// `interrupt` / `repl/interrupt` is handled immediately without waiting on
    /// a busy `eval` so client B can interrupt a loop started by client A.
    pub fn handle_message(
        &self,
        client: Option<u64>,
        msg: &Value,
        client_tx: &mpsc::Sender<Value>,
    ) -> bool {
        let id = msg.get("id").cloned();
        let Some(method) = msg.get("method").and_then(Value::as_str) else {
            if let Some(id) = id {
                let _ = client_tx.send(protocol::error(&id, -32600, "invalid JSON-RPC request"));
            }
            return false;
        };
        let params = msg.get("params").cloned().unwrap_or_else(|| json!({}));

        if normalize_method(method) == "interrupt" {
            self.trigger_interrupt();
            if let Some(id) = id {
                let _ = client_tx.send(protocol::response(&id, &json!({ "interrupted": true })));
            }
            return false;
        }

        let is_shutdown = normalize_method(method) == "shutdown";
        let job = HubJob::Request {
            id: id.clone(),
            method: method.to_owned(),
            params,
            reply_tx: Some(client_tx.clone()),
            client,
        };
        if self.tx.send(job).is_err() {
            if let Some(id) = id {
                let _ = client_tx.send(protocol::error(
                    &id,
                    ERR_INTERNAL,
                    "REPL session worker has shut down",
                ));
            }
            return true;
        }
        is_shutdown
    }

    /// Shuts down the session worker cleanly and waits for teardown.
    pub fn shutdown_sync(&self) {
        if let Ok(mut guard) = self.watcher.lock() {
            guard.take();
        }
        if !self.is_shutdown() {
            let (reply_tx, reply_rx) = mpsc::channel();
            let _ = self.tx.send(HubJob::Request {
                id: Some(json!(0)),
                method: "shutdown".to_owned(),
                params: json!({}),
                reply_tx: Some(reply_tx),
                client: None,
            });
            let _ = reply_rx.recv();
        }
        if let Ok(mut guard) = self.worker.lock()
            && let Some(handle) = guard.take()
        {
            let _ = handle.join();
        }
    }
}

/// Whether `method` can change the session's watches or its revision.
fn changes_session(method: &str) -> bool {
    matches!(method, "eval" | "evalBuffer" | "restart" | "setBackend")
}

pub(crate) fn normalize_method(method: &str) -> &str {
    method.strip_prefix("repl/").unwrap_or(method)
}

pub(super) fn broadcast(
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
    method: &str,
    params: &Value,
) {
    let note = protocol::notification(method, params);
    if let Ok(mut guard) = clients.lock() {
        guard.retain(|_, tx| tx.send(note.clone()).is_ok());
    }
}

fn dispatch_job<E: ReplEngine>(
    engine: &mut E,
    raw_method: &str,
    params: &Value,
    interrupt: &Arc<AtomicBool>,
    clients: &Arc<Mutex<BTreeMap<u64, mpsc::Sender<Value>>>>,
    watch_files: bool,
) -> Result<Value, (i64, String)> {
    match normalize_method(raw_method) {
        "describe" => Ok(handle_describe(engine, watch_files)),
        "eval" => handle_eval(engine, params, interrupt, clients),
        "evalBuffer" => handle_eval_buffer(engine, params, interrupt, clients),
        "checkBuffer" => handle_check_buffer(engine, params),
        "phraseAt" => handle_phrase_at(params),
        "complete" => handle_complete(engine, params),
        "signatureHelp" => handle_signature_help(engine, params),
        "typeAt" | "hover" => handle_type_at(engine, params),
        "inspect" => handle_inspect(engine, params),
        "restart" => Ok(handle_restart(engine, clients)),
        "setBackend" => handle_set_backend(engine, params, clients),
        "history" => Ok(handle_history(engine, params)),
        "shutdown" => Ok(json!({ "shutdown": true })),
        _ => Err((
            ERR_METHOD_NOT_FOUND,
            format!("Method not found: {raw_method}"),
        )),
    }
}
