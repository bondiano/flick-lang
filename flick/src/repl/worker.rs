//! Guarded REPL worker thread with panic recovery, declaration replay, and
//! per-phrase timeouts.
//!
//! Runs a [`ReplEngine`] on a dedicated thread so panics inside compilation,
//! lowering, evaluation, or pretty-printing never drop the prompt: the worker
//! prints a concise diagnostic report, restarts with a fresh engine, and
//! replays previously accepted declarations and session handlers/layers.

use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use flick_core::repl::{PrintOptions, ReplCompletion, SearchLimit};

use super::compare::ComparePlan;
use super::config::{RedefMode, ReplayEffectsPolicy, format_duration};
use super::engine::{
    CompletionHandle, EngineResponse, FixPreview, ReloadMode, ReloadOutcome, ReplEngine,
    WatchReloadHandle,
};
use super::view::{CodeViewKind, CodeViewOptions};
use super::worker_loop::{
    WorkerRequest, WorkerTxSlot, complete_via_slot, format_panic_report, reload_via_slot,
    worker_main,
};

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

/// [`ReplEngine`] wrapper isolating execution on a restartable worker thread.
pub struct SessionWorker<E, F>
where
    E: ReplEngine + 'static,
    F: Fn() -> E + Send + Sync + 'static,
{
    factory: Arc<F>,
    tx: WorkerTxSlot,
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
            tx: Arc::new(Mutex::new(None)),
            handle: None,
            journal: Vec::new(),
            print_options,
            max_value_bytes,
            timeout: None,
        };
        worker.spawn_fresh();
        worker
    }

    fn current_tx(&self) -> Option<Sender<WorkerRequest>> {
        self.tx.lock().ok().and_then(|g| g.clone())
    }

    fn set_tx(&self, next: Option<Sender<WorkerRequest>>) {
        if let Ok(mut guard) = self.tx.lock() {
            *guard = next;
        }
    }

    fn take_tx(&self) -> Option<Sender<WorkerRequest>> {
        self.tx.lock().ok().and_then(|mut g| g.take())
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

    fn restart_and_replay(&mut self) {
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
            if let Some(tx) = self.current_tx()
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
        let Some(tx) = self.current_tx() else {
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

    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::Search {
            query: query.to_owned(),
            limit,
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":search {query}"), req, &reply_rx, None)
    }

    fn code_view(
        &mut self,
        kind: CodeViewKind,
        expr: &str,
        options: CodeViewOptions,
    ) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::CodeView {
            kind,
            expr: expr.to_owned(),
            options,
            reply: reply_tx,
        };
        self.send_with_timeout(&format!("{} {expr}", kind.command()), req, &reply_rx, None)
    }

    fn prepare_fix(&self) -> FixPreview {
        let Some(tx) = self.current_tx() else {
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

    fn prepare_compare(&mut self, expr: &str) -> Result<ComparePlan, String> {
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

    fn set_print_options(&mut self, options: PrintOptions) {
        self.print_options = options;
        if let Some(tx) = self.current_tx() {
            let _ = tx.send(WorkerRequest::SetPrintOptions(options));
        }
    }

    fn set_max_value_bytes(&mut self, max_bytes: usize) {
        self.max_value_bytes = max_bytes;
        if let Some(tx) = self.current_tx() {
            let _ = tx.send(WorkerRequest::SetMaxValueBytes(max_bytes));
        }
    }

    fn set_timeout(&mut self, timeout: Option<Duration>) {
        self.timeout = timeout;
    }

    fn set_replay_effects(&mut self, policy: ReplayEffectsPolicy) {
        if let Some(tx) = self.current_tx() {
            let _ = tx.send(WorkerRequest::SetReplayEffects(policy));
        }
    }

    fn set_redef_mode(&mut self, mode: RedefMode) {
        if let Some(tx) = self.current_tx() {
            let _ = tx.send(WorkerRequest::SetRedefMode(mode));
        }
    }

    fn complete(&self, input: &str, at: u32, dotted: bool) -> Vec<ReplCompletion> {
        complete_via_slot(&self.tx, input, at, dotted)
    }

    fn completion_handle(&self) -> Option<CompletionHandle> {
        let slot = Arc::clone(&self.tx);
        Some(Arc::new(move |input, at, dotted| {
            complete_via_slot(&slot, input, at, dotted)
        }))
    }

    fn load_file(&mut self, path: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::LoadFile {
            path: path.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":load {path}"), req, &reply_rx, None)
    }

    fn reload(&mut self, mode: ReloadMode) -> ReloadOutcome {
        reload_via_slot(&self.tx, mode)
    }

    fn set_module(&mut self, module: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::SetModule {
            module: module.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":module {module}"), req, &reply_rx, None)
    }

    fn active_module(&self) -> Option<String> {
        let tx = self.current_tx()?;
        let (reply_tx, reply_rx) = mpsc::channel();
        tx.send(WorkerRequest::ActiveModule { reply: reply_tx })
            .ok()?;
        reply_rx.recv().ok()?.ok()?
    }

    fn tracked_watch_paths(&self) -> Vec<PathBuf> {
        let Some(tx) = self.current_tx() else {
            return Vec::new();
        };
        let (reply_tx, reply_rx) = mpsc::channel();
        if tx
            .send(WorkerRequest::TrackedWatchPaths { reply: reply_tx })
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

    fn watch_reload_handle(&self) -> Option<WatchReloadHandle> {
        let slot = Arc::clone(&self.tx);
        Some(Arc::new(move |mode| reload_via_slot(&slot, mode)))
    }

    fn redef(&mut self, decl: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::Redef {
            decl: decl.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":redef {decl}"), req, &reply_rx, None)
    }

    fn migrate(&mut self, cell: &str, expr: &str) -> EngineResponse {
        let (reply_tx, reply_rx) = mpsc::channel();
        let req = WorkerRequest::Migrate {
            cell: cell.to_owned(),
            expr: expr.to_owned(),
            reply: reply_tx,
        };
        self.send_with_timeout(&format!(":migrate {cell}"), req, &reply_rx, None)
    }

    fn take_startup_notice(&mut self) -> Option<String> {
        let tx = self.current_tx()?;
        let (reply_tx, reply_rx) = mpsc::channel();
        tx.send(WorkerRequest::TakeStartupNotice { reply: reply_tx })
            .ok()?;
        reply_rx.recv().ok()?.ok()?
    }

    fn shutdown(&mut self) -> Result<(), String> {
        let Some(tx) = self.take_tx() else {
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

#[cfg(test)]
mod tests;
