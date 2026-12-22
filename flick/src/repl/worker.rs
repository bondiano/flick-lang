//! Guarded REPL worker thread with panic recovery, declaration replay, and
//! per-phrase timeouts.
//!
//! Runs a [`ReplEngine`] on a dedicated thread so panics inside compilation,
//! lowering, evaluation, or pretty-printing never drop the prompt: the worker
//! prints a concise diagnostic report, restarts with a fresh engine, and
//! replays previously accepted declarations and session handlers/layers.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use flick_core::build;
use flick_core::repl::PrintOptions;

use super::compare::ComparePlan;
use super::config::format_duration;
use super::engine::{EngineResponse, ReplEngine};
use super::recovery::{CommittedPhrase, SessionLog};
use super::worker_helpers::{format_panic_report, replay_journal_on_worker};
use super::worker_loop::{WorkerRequest, WorkerTxSlot, worker_main};

/// Stack size for the dedicated REPL worker thread (16 MiB).
const WORKER_STACK_BYTES: usize = 16 * 1024 * 1024;

/// Loads the lowered standard library on a background thread, so the first
/// phrase finds it ready instead of reading or lowering it while the user
/// waits. It is a process-wide `OnceLock`: a phrase that comes first waits
/// for the load in progress instead of starting its own.
pub fn prewarm_builtins() {
    let _ = thread::Builder::new()
        .name("flick-std-prewarm".to_owned())
        .stack_size(WORKER_STACK_BYTES)
        .spawn(|| {
            build::builtin_declarations();
        });
}

/// Grace period after signaling `interrupt` on a timeout so `Scope` finalizers
/// can finish cleanly before detaching a stuck worker.
const INTERRUPT_GRACE_PERIOD: Duration = Duration::from_secs(5);

/// [`ReplEngine`] wrapper isolating execution on a restartable worker thread.
pub struct SessionWorker<E, F>
where
    E: ReplEngine + 'static,
    F: Fn() -> E + Send + Sync + 'static,
{
    factory: Arc<F>,
    pub(super) tx: WorkerTxSlot,
    pub(super) handle: Option<JoinHandle<()>>,
    pub(super) journal: SessionLog,
    pub(super) last_committed: Option<CommittedPhrase>,
    pub(super) print_options: PrintOptions,
    pub(super) max_value_bytes: usize,
    pub(super) timed_out: bool,
    pub(super) timeout: Option<Duration>,
}

impl<E, F> SessionWorker<E, F>
where
    E: ReplEngine + 'static,
    F: Fn() -> E + Send + Sync + 'static,
{
    /// Spawns a guarded worker running engines constructed by `factory`.
    pub fn new(factory: F, print_options: PrintOptions, max_value_bytes: usize) -> Self {
        let mut worker = Self {
            factory: Arc::new(factory),
            tx: Arc::new(Mutex::new(None)),
            handle: None,
            journal: SessionLog::default(),
            last_committed: None,
            print_options,
            max_value_bytes,
            timed_out: false,
            timeout: None,
        };
        worker.spawn_fresh();
        worker
    }

    pub(super) fn current_tx(&self) -> Option<Sender<WorkerRequest>> {
        self.tx.lock().ok().and_then(|g| g.clone())
    }

    fn set_tx(&self, next: Option<Sender<WorkerRequest>>) {
        if let Ok(mut guard) = self.tx.lock() {
            *guard = next;
        }
    }

    pub(super) fn take_tx(&self) -> Option<Sender<WorkerRequest>> {
        self.tx.lock().ok().and_then(|mut g| g.take())
    }

    /// Replaces the internal replay journal (used after restoring a session log
    /// onto a freshly spawned VM worker so subsequent panics keep exact IDs).
    pub fn sync_journal(&mut self, log: SessionLog) {
        self.journal = log;
    }

    fn spawn_fresh(&mut self) {
        let (tx, rx) = mpsc::channel::<WorkerRequest>();
        let factory = Arc::clone(&self.factory);
        let print_options = self.print_options;
        let max_value_bytes = self.max_value_bytes;
        let builder = thread::Builder::new()
            .name("flick-repl-worker".to_owned())
            .stack_size(WORKER_STACK_BYTES);
        let handle = builder
            .spawn(move || worker_main(factory.as_ref(), print_options, max_value_bytes, &rx))
            .expect("spawn flick-repl-worker thread");
        self.set_tx(Some(tx));
        self.handle = Some(handle);
    }

    pub(super) fn restart_and_replay(&mut self) {
        self.set_tx(None);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
        self.spawn_fresh();
        self.replay_journal();
    }

    fn detach_and_restart(&mut self) {
        // Detach the unresponsive thread instead of deadlocking on join.
        self.set_tx(None);
        let _ = self.handle.take();
        self.spawn_fresh();
        self.replay_journal();
    }

    fn replay_journal(&self) {
        if let Some(tx) = self.current_tx() {
            replay_journal_on_worker(&tx, &self.journal);
        }
    }

    pub(super) fn call_query<T>(
        &self,
        build: impl FnOnce(Sender<Result<T, String>>) -> WorkerRequest,
    ) -> Option<T> {
        super::worker_helpers::query_via_slot(&self.tx, build)
    }

    pub(super) fn call_response(
        &mut self,
        label: &str,
        build: impl FnOnce(Sender<Result<EngineResponse, String>>) -> WorkerRequest,
    ) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        self.send_with_timeout(label, build(reply_tx), &reply_rx, None, None)
    }

    pub(super) fn call_timed_response(
        &mut self,
        label: &str,
        interrupt: &Arc<AtomicBool>,
        build: impl FnOnce(Option<Sender<()>>, Sender<Result<EngineResponse, String>>) -> WorkerRequest,
    ) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let (exec_tx, exec_rx) = if self.timeout.is_some() {
            let (tx, rx) = mpsc::channel();
            (Some(tx), Some(rx))
        } else {
            (None, None)
        };
        self.send_with_timeout(
            label,
            build(exec_tx, reply_tx),
            &reply_rx,
            Some(interrupt),
            exec_rx.as_ref(),
        )
    }

    /// Asks the worker for a `:compare` plan; a dead or panicking worker is
    /// restarted and its declarations replayed.
    pub(super) fn call_compare(&mut self, expr: &str) -> Result<ComparePlan, String> {
        let Some(tx) = self.current_tx() else {
            self.restart_and_replay();
            return Err("REPL worker was unavailable and has been restarted".to_owned());
        };
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::PrepareCompare {
            expr: expr.to_owned(),
            reply: reply_tx,
        };
        if tx.send(req).is_err() {
            self.restart_and_replay();
            return Err(format_panic_report(
                expr,
                "worker thread exited unexpectedly",
            ));
        }
        match reply_rx.recv() {
            Ok(Ok(plan)) => plan,
            Ok(Err(panic_msg)) => {
                self.restart_and_replay();
                Err(format_panic_report(expr, &panic_msg))
            }
            Err(_) => {
                self.restart_and_replay();
                Err(format_panic_report(expr, "worker thread panicked"))
            }
        }
    }

    pub(super) fn pull_committed(&self) -> Option<CommittedPhrase> {
        self.call_query(|reply| WorkerRequest::TakeLastCommitted { reply })
            .flatten()
    }

    pub(super) fn send_with_timeout(
        &mut self,
        phrase: &str,
        req: WorkerRequest,
        reply_rx: &Receiver<Result<EngineResponse, String>>,
        interrupt: Option<&Arc<AtomicBool>>,
        exec_started_rx: Option<&Receiver<()>>,
    ) -> EngineResponse {
        self.timed_out = false;
        let Some(tx) = self.current_tx() else {
            self.restart_and_replay();
            return EngineResponse::Error {
                stdout: String::new(),
                message: "REPL worker was unavailable and has been restarted".to_owned(),
            };
        };
        if tx.send(req).is_err() {
            self.restart_and_replay();
            return EngineResponse::Error {
                stdout: String::new(),
                message: format_panic_report(phrase, "worker thread exited unexpectedly"),
            };
        }

        let outcome = match (self.timeout, interrupt) {
            (Some(limit), Some(flag)) => {
                // Only start the timeout clock once runtime execution begins;
                // if `exec_started_rx` closes first, compilation finished or
                // failed without running any VM/backend code.
                let started = exec_started_rx.is_none_or(|rx| rx.recv().is_ok());
                if started {
                    match reply_rx.recv_timeout(limit) {
                        Ok(res) => res,
                        Err(RecvTimeoutError::Timeout) => {
                            flag.store(true, Ordering::Release);
                            return self.finish_timeout(limit, reply_rx);
                        }
                        Err(RecvTimeoutError::Disconnected) => {
                            Err("worker thread panicked".to_owned())
                        }
                    }
                } else {
                    reply_rx
                        .recv()
                        .unwrap_or_else(|_| Err("worker thread panicked".to_owned()))
                }
            }
            _ => reply_rx
                .recv()
                .unwrap_or_else(|_| Err("worker thread panicked".to_owned())),
        };

        match outcome {
            Ok(response) => response,
            Err(panic_msg) => {
                self.restart_and_replay();
                EngineResponse::Error {
                    stdout: String::new(),
                    message: format_panic_report(phrase, &panic_msg),
                }
            }
        }
    }

    fn finish_timeout(
        &mut self,
        limit: Duration,
        reply_rx: &Receiver<Result<EngineResponse, String>>,
    ) -> EngineResponse {
        self.timed_out = true;
        let notice = format!("timed out after {}", format_duration(limit));
        match reply_rx.recv_timeout(INTERRUPT_GRACE_PERIOD) {
            Ok(Ok(
                EngineResponse::Interrupted { stdout }
                | EngineResponse::Output { stdout, .. }
                | EngineResponse::Error { stdout, .. }
                | EngineResponse::TypedError { stdout, .. }
                | EngineResponse::UnhandledEffect { stdout, .. },
            )) => EngineResponse::Error {
                stdout,
                message: notice,
            },
            Ok(Err(panic_msg)) => {
                self.restart_and_replay();
                EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("{notice} (worker panicked during unwind: {panic_msg})"),
                }
            }
            Err(_) => {
                self.detach_and_restart();
                EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("{notice}; session restarted and declarations restored"),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
