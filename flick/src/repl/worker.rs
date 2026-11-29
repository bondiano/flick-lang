//! Guarded REPL worker thread with panic recovery, declaration replay, and
//! per-phrase timeouts.
//!
//! Runs a [`ReplEngine`] on a dedicated thread so panics inside compilation,
//! lowering, evaluation, or pretty-printing never drop the prompt: the worker
//! prints a concise diagnostic report, restarts with a fresh engine, and
//! replays previously accepted declarations and session handlers/layers.

use std::any::Any;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use flick_core::repl::PrintOptions;

use super::config::format_duration;
use super::engine::{EngineResponse, FixPreview, ReplEngine};

/// Stack size for the dedicated REPL worker thread (16 MiB).
const WORKER_STACK_BYTES: usize = 16 * 1024 * 1024;

/// Grace period after signaling `interrupt` on a timeout so `Scope` finalizers
/// can finish cleanly before detaching a stuck worker.
const INTERRUPT_GRACE_PERIOD: Duration = Duration::from_secs(5);

#[derive(Debug, Clone)]
enum JournalEntry {
    Decl(String),
    Handle(String),
    Provide(String),
}

enum WorkerRequest {
    Eval {
        input: String,
        interrupt: Arc<AtomicBool>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Handle {
        expr: String,
        interrupt: Arc<AtomicBool>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Provide {
        expr: String,
        interrupt: Arc<AtomicBool>,
        reply: Sender<Result<EngineResponse, String>>,
    },
    SpawnBg {
        expr: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    ListJobs {
        reply: Sender<Result<Vec<String>, String>>,
    },
    KillJob {
        id: u64,
        reply: Sender<Result<EngineResponse, String>>,
    },
    TypeOf {
        expr: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    KindOf {
        ty: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    InfoOf {
        name: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    Browse {
        module: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    DocOf {
        name: String,
        reply: Sender<Result<EngineResponse, String>>,
    },
    PrepareFix {
        reply: Sender<Result<FixPreview, String>>,
    },
    SetPrintOptions(PrintOptions),
    SetMaxValueBytes(usize),
    Shutdown {
        reply: Sender<Result<(), String>>,
    },
}

/// [`ReplEngine`] wrapper isolating execution on a restartable worker thread.
pub struct SessionWorker<E, F>
where
    E: ReplEngine + 'static,
    F: Fn() -> E + Send + Sync + 'static,
{
    factory: Arc<F>,
    tx: Option<Sender<WorkerRequest>>,
    handle: Option<JoinHandle<()>>,
    journal: Vec<JournalEntry>,
    print_options: PrintOptions,
    max_value_bytes: usize,
    timeout: Option<Duration>,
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
            tx: None,
            handle: None,
            journal: Vec::new(),
            print_options,
            max_value_bytes,
            timeout: None,
        };
        worker.spawn_fresh();
        worker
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
        self.tx = Some(tx);
        self.handle = Some(handle);
    }

    fn restart_and_replay(&mut self) {
        self.tx = None;
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
        self.spawn_fresh();
        self.replay_journal();
    }

    fn detach_and_restart(&mut self) {
        // Detach the unresponsive thread instead of deadlocking on join.
        self.tx = None;
        let _ = self.handle.take();
        self.spawn_fresh();
        self.replay_journal();
    }

    fn replay_journal(&self) {
        let replay = self.journal.clone();
        for entry in replay {
            let interrupt = Arc::new(AtomicBool::new(false));
            let (reply_tx, reply_rx) = mpsc::channel();
            let req = match entry {
                JournalEntry::Decl(input) => WorkerRequest::Eval {
                    input,
                    interrupt,
                    reply: reply_tx,
                },
                JournalEntry::Handle(expr) => WorkerRequest::Handle {
                    expr,
                    interrupt,
                    reply: reply_tx,
                },
                JournalEntry::Provide(expr) => WorkerRequest::Provide {
                    expr,
                    interrupt,
                    reply: reply_tx,
                },
            };
            if let Some(tx) = &self.tx
                && tx.send(req).is_ok()
            {
                let _ = reply_rx.recv();
            }
        }
    }

    fn send_with_timeout(
        &mut self,
        phrase: &str,
        req: WorkerRequest,
        reply_rx: &Receiver<Result<EngineResponse, String>>,
        interrupt: Option<&Arc<AtomicBool>>,
    ) -> EngineResponse {
        let Some(tx) = &self.tx else {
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
            (Some(limit), Some(flag)) => match reply_rx.recv_timeout(limit) {
                Ok(res) => res,
                Err(RecvTimeoutError::Timeout) => {
                    flag.store(true, Ordering::Release);
                    return self.finish_timeout(limit, reply_rx);
                }
                Err(RecvTimeoutError::Disconnected) => Err("worker thread panicked".to_owned()),
            },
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

impl<E, F> ReplEngine for SessionWorker<E, F>
where
    E: ReplEngine + 'static,
    F: Fn() -> E + Send + Sync + 'static,
{
    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::Eval {
            input: input.to_owned(),
            interrupt: Arc::clone(&interrupt),
            reply: reply_tx,
        };
        let response = self.send_with_timeout(input, req, &reply_rx, Some(&interrupt));
        if matches!(response, EngineResponse::Output { result: None, .. }) {
            self.journal.push(JournalEntry::Decl(input.to_owned()));
        }
        response
    }

    fn handle(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::Handle {
            expr: expr.to_owned(),
            interrupt: Arc::clone(&interrupt),
            reply: reply_tx,
        };
        let label = format!(":handle {expr}");
        let response = self.send_with_timeout(&label, req, &reply_rx, Some(&interrupt));
        if matches!(response, EngineResponse::Output { .. }) {
            self.journal.push(JournalEntry::Handle(expr.to_owned()));
        }
        response
    }

    fn provide(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::Provide {
            expr: expr.to_owned(),
            interrupt: Arc::clone(&interrupt),
            reply: reply_tx,
        };
        let label = format!(":provide {expr}");
        let response = self.send_with_timeout(&label, req, &reply_rx, Some(&interrupt));
        if matches!(response, EngineResponse::Output { .. }) {
            self.journal.push(JournalEntry::Provide(expr.to_owned()));
        }
        response
    }

    fn spawn_bg(&mut self, expr: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::SpawnBg {
            expr: expr.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":bg {expr}"), req, &reply_rx, None)
    }

    fn list_jobs(&self) -> Vec<String> {
        let Some(tx) = &self.tx else {
            return Vec::new();
        };
        let (reply_tx, reply_rx) = mpsc::channel();
        if tx
            .send(WorkerRequest::ListJobs { reply: reply_tx })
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

    fn kill_job(&mut self, id: u64) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::KillJob {
            id,
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":kill {id}"), req, &reply_rx, None)
    }

    fn type_of(&mut self, expr: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::TypeOf {
            expr: expr.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":t {expr}"), req, &reply_rx, None)
    }

    fn kind_of(&mut self, ty: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::KindOf {
            ty: ty.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":k {ty}"), req, &reply_rx, None)
    }

    fn info_of(&mut self, name: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::InfoOf {
            name: name.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":i {name}"), req, &reply_rx, None)
    }

    fn browse(&mut self, module: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::Browse {
            module: module.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":browse {module}"), req, &reply_rx, None)
    }

    fn doc_of(&mut self, name: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::DocOf {
            name: name.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":doc {name}"), req, &reply_rx, None)
    }

    fn prepare_fix(&self) -> FixPreview {
        let Some(tx) = &self.tx else {
            return FixPreview::NothingToFix;
        };
        let (reply_tx, reply_rx) = mpsc::channel();
        if tx
            .send(WorkerRequest::PrepareFix { reply: reply_tx })
            .is_err()
        {
            return FixPreview::NothingToFix;
        }
        reply_rx
            .recv()
            .ok()
            .and_then(Result::ok)
            .unwrap_or(FixPreview::NothingToFix)
    }

    fn set_print_options(&mut self, options: PrintOptions) {
        self.print_options = options;
        if let Some(tx) = &self.tx {
            let _ = tx.send(WorkerRequest::SetPrintOptions(options));
        }
    }

    fn set_max_value_bytes(&mut self, max_bytes: usize) {
        self.max_value_bytes = max_bytes;
        if let Some(tx) = &self.tx {
            let _ = tx.send(WorkerRequest::SetMaxValueBytes(max_bytes));
        }
    }

    fn set_timeout(&mut self, timeout: Option<Duration>) {
        self.timeout = timeout;
    }

    fn shutdown(&mut self) -> Result<(), String> {
        let Some(tx) = self.tx.take() else {
            return Ok(());
        };
        let (reply_tx, reply_rx) = mpsc::channel();
        let res = if tx.send(WorkerRequest::Shutdown { reply: reply_tx }).is_ok() {
            reply_rx.recv().unwrap_or(Ok(()))
        } else {
            Ok(())
        };
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
        res
    }
}

fn worker_main<E, F>(
    factory: &F,
    print_options: PrintOptions,
    max_value_bytes: usize,
    rx: &Receiver<WorkerRequest>,
) where
    E: ReplEngine,
    F: Fn() -> E,
{
    let mut engine = factory();
    engine.set_print_options(print_options);
    engine.set_max_value_bytes(max_value_bytes);

    while let Ok(request) = rx.recv() {
        match request {
            WorkerRequest::SetPrintOptions(opts) => engine.set_print_options(opts),
            WorkerRequest::SetMaxValueBytes(max_bytes) => engine.set_max_value_bytes(max_bytes),
            WorkerRequest::Shutdown { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.shutdown()))
                    .unwrap_or_else(|p| Err(panic_message(&p)));
                let _ = reply.send(res);
                return;
            }
            WorkerRequest::ListJobs { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.list_jobs()))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
                    return;
                }
            }
            WorkerRequest::PrepareFix { reply } => {
                let res = catch_unwind(AssertUnwindSafe(|| engine.prepare_fix()))
                    .map_err(|p| panic_message(&p));
                let failed = res.is_err();
                let _ = reply.send(res);
                if failed {
                    return;
                }
            }
            other => {
                let failed = dispatch_guarded(&mut engine, other);
                if failed {
                    return;
                }
            }
        }
    }
}

fn dispatch_guarded<E: ReplEngine>(engine: &mut E, request: WorkerRequest) -> bool {
    let (reply, result) = match request {
        WorkerRequest::Eval {
            input,
            interrupt,
            reply,
        } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.eval(&input, interrupt))),
        ),
        WorkerRequest::Handle {
            expr,
            interrupt,
            reply,
        } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.handle(&expr, interrupt))),
        ),
        WorkerRequest::Provide {
            expr,
            interrupt,
            reply,
        } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.provide(&expr, interrupt))),
        ),
        WorkerRequest::SpawnBg { expr, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.spawn_bg(&expr))),
        ),
        WorkerRequest::KillJob { id, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.kill_job(id))),
        ),
        WorkerRequest::TypeOf { expr, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.type_of(&expr))),
        ),
        WorkerRequest::KindOf { ty, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.kind_of(&ty))),
        ),
        WorkerRequest::InfoOf { name, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.info_of(&name))),
        ),
        WorkerRequest::Browse { module, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.browse(&module))),
        ),
        WorkerRequest::DocOf { name, reply } => (
            reply,
            catch_unwind(AssertUnwindSafe(|| engine.doc_of(&name))),
        ),
        WorkerRequest::SetPrintOptions(_)
        | WorkerRequest::SetMaxValueBytes(_)
        | WorkerRequest::ListJobs { .. }
        | WorkerRequest::PrepareFix { .. }
        | WorkerRequest::Shutdown { .. } => return false,
    };
    let failed = result.is_err();
    let _ = reply.send(result.map_err(|p| panic_message(&p)));
    failed
}

fn panic_message(payload: &Box<dyn Any + Send>) -> String {
    if let Some(msg) = payload.downcast_ref::<&str>() {
        (*msg).to_owned()
    } else if let Some(msg) = payload.downcast_ref::<String>() {
        msg.clone()
    } else {
        "unknown panic payload".to_owned()
    }
}

fn format_panic_report(phrase: &str, panic_msg: &str) -> String {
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

#[cfg(test)]
mod tests;
