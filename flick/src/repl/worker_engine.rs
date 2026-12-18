//! [`ReplEngine`] trait implementation for [`SessionWorker`].

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::mpsc;
use std::time::Duration;

use flick_core::repl::{
    CheckedBuffer, DependencyQuery, PrintOptions, ProjectRevision, ReplCompletion, SearchLimit,
    SessionPhraseKind,
};

#[cfg(feature = "vm")]
use super::bytecode::BytecodeView;
use super::compare::ComparePlan;
use super::config::{RedefMode, ReplayEffectsPolicy};
use super::debug_command::DebugCommand;
use super::engine::{
    CompletionHandle, EngineResponse, FixPreview, ReloadMode, ReloadOutcome, ReplEngine,
    StructuredDiag, WatchReloadHandle,
};
use super::recovery::{CommittedPhrase, SessionLog};
use super::view::{CodeViewKind, CodeViewOptions};
use super::worker::SessionWorker;
use super::worker_helpers::{complete_via_slot, format_panic_report, reload_via_slot};
use super::worker_loop::WorkerRequest;

impl<E, F> ReplEngine for SessionWorker<E, F>
where
    E: ReplEngine + 'static,
    F: Fn() -> E + Send + Sync + 'static,
{
    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.last_committed = None;
        let response = self.call_timed_response(input, &interrupt, |exec_started, reply| {
            WorkerRequest::Eval {
                input: input.to_owned(),
                interrupt: Arc::clone(&interrupt),
                exec_started,
                reply,
            }
        });
        if matches!(response, EngineResponse::Output { .. }) {
            let committed = self.pull_committed().or_else(|| {
                matches!(response, EngineResponse::Output { result: None, .. }).then(|| {
                    CommittedPhrase {
                        kind: SessionPhraseKind::Declaration,
                        source: input.to_owned(),
                        let_bang_binders: Vec::new(),
                    }
                })
            });
            if let Some(phrase) = committed {
                self.journal.record(phrase.clone());
                self.last_committed = Some(phrase);
            }
        }
        response
    }

    fn handle(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.last_committed = None;
        let label = format!(":handle {expr}");
        let response = self.call_timed_response(&label, &interrupt, |exec_started, reply| {
            WorkerRequest::Handle {
                expr: expr.to_owned(),
                interrupt: Arc::clone(&interrupt),
                exec_started,
                reply,
            }
        });
        if matches!(response, EngineResponse::Output { .. }) {
            let phrase = self.pull_committed().unwrap_or_else(|| CommittedPhrase {
                kind: SessionPhraseKind::Handle,
                source: expr.to_owned(),
                let_bang_binders: Vec::new(),
            });
            self.journal.record(phrase.clone());
            self.last_committed = Some(phrase);
        }
        response
    }

    fn provide(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.last_committed = None;
        let label = format!(":provide {expr}");
        let response = self.call_timed_response(&label, &interrupt, |exec_started, reply| {
            WorkerRequest::Provide {
                expr: expr.to_owned(),
                interrupt: Arc::clone(&interrupt),
                exec_started,
                reply,
            }
        });
        if matches!(response, EngineResponse::Output { .. }) {
            let phrase = self.pull_committed().unwrap_or_else(|| CommittedPhrase {
                kind: SessionPhraseKind::Provide,
                source: expr.to_owned(),
                let_bang_binders: Vec::new(),
            });
            self.journal.record(phrase.clone());
            self.last_committed = Some(phrase);
        }
        response
    }

    fn spawn_bg(&mut self, expr: &str) -> EngineResponse {
        self.call_response(&format!(":bg {expr}"), |reply| WorkerRequest::SpawnBg {
            expr: expr.to_owned(),
            reply,
        })
    }

    fn list_jobs(&self) -> Vec<String> {
        self.call_query(|reply| WorkerRequest::ListJobs { reply })
            .unwrap_or_default()
    }

    fn kill_job(&mut self, id: u64) -> EngineResponse {
        self.call_response(&format!(":kill {id}"), |reply| WorkerRequest::KillJob {
            id,
            reply,
        })
    }

    fn type_of(&mut self, expr: &str) -> EngineResponse {
        self.call_response(&format!(":t {expr}"), |reply| WorkerRequest::TypeOf {
            expr: expr.to_owned(),
            reply,
        })
    }

    fn kind_of(&mut self, ty: &str) -> EngineResponse {
        self.call_response(&format!(":k {ty}"), |reply| WorkerRequest::KindOf {
            ty: ty.to_owned(),
            reply,
        })
    }

    fn info_of(&mut self, name: &str) -> EngineResponse {
        self.call_response(&format!(":i {name}"), |reply| WorkerRequest::InfoOf {
            name: name.to_owned(),
            reply,
        })
    }

    fn dependencies(&mut self, query: DependencyQuery, name: &str) -> EngineResponse {
        let label = format!("{} {name}", query.command());
        self.call_response(&label, |reply| WorkerRequest::Dependencies {
            query,
            name: name.to_owned(),
            reply,
        })
    }

    fn browse(&mut self, module: &str) -> EngineResponse {
        self.call_response(&format!(":browse {module}"), |reply| {
            WorkerRequest::Browse {
                module: module.to_owned(),
                reply,
            }
        })
    }

    fn list_scope(&mut self, query: &str) -> EngineResponse {
        self.call_response(&format!(":ls {query}"), |reply| WorkerRequest::ListScope {
            query: query.to_owned(),
            reply,
        })
    }

    fn doc_of(&mut self, name: &str) -> EngineResponse {
        self.call_response(&format!(":doc {name}"), |reply| WorkerRequest::DocOf {
            name: name.to_owned(),
            reply,
        })
    }

    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse {
        self.call_response(&format!(":search {query}"), |reply| WorkerRequest::Search {
            query: query.to_owned(),
            limit,
            reply,
        })
    }

    fn code_view(
        &mut self,
        kind: CodeViewKind,
        expr: &str,
        options: CodeViewOptions,
    ) -> EngineResponse {
        self.call_response(&format!("{} {expr}", kind.command()), |reply| {
            WorkerRequest::CodeView {
                kind,
                expr: expr.to_owned(),
                options,
                reply,
            }
        })
    }

    #[cfg(feature = "vm")]
    fn inspect_bytecode(
        &mut self,
        phrase: &str,
        options: CodeViewOptions,
    ) -> Result<BytecodeView, String> {
        self.call_query(|reply| WorkerRequest::InspectBytecode {
            phrase: phrase.to_owned(),
            options,
            reply,
        })
        .unwrap_or_else(|| {
            Err("could not reach the REPL worker for bytecode inspection".to_owned())
        })
    }

    fn prepare_fix(&self) -> FixPreview {
        self.call_query(|reply| WorkerRequest::PrepareFix { reply })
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

    fn redef_mode(&self) -> RedefMode {
        self.call_query(|reply| WorkerRequest::RedefMode { reply })
            .unwrap_or(RedefMode::Shadow)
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
        self.call_response(&format!(":load {path}"), |reply| WorkerRequest::LoadFile {
            path: path.to_owned(),
            reply,
        })
    }

    fn reload(&mut self, mode: ReloadMode) -> ReloadOutcome {
        reload_via_slot(&self.tx, mode)
    }

    fn project_revision(&self) -> ProjectRevision {
        self.call_query(|reply| WorkerRequest::ProjectRevision { reply })
            .unwrap_or(ProjectRevision::NONE)
    }

    fn check_buffer(&mut self, path: &Path, text: &str) -> Result<CheckedBuffer, String> {
        self.call_query(|reply| WorkerRequest::CheckBuffer {
            path: path.to_path_buf(),
            text: text.to_owned(),
            reply,
        })
        .unwrap_or_else(|| Err("the REPL session worker did not answer".to_owned()))
    }

    fn set_module(&mut self, module: &str) -> EngineResponse {
        self.call_response(&format!(":module {module}"), |reply| {
            WorkerRequest::SetModule {
                module: module.to_owned(),
                reply,
            }
        })
    }

    fn active_module(&self) -> Option<String> {
        self.call_query(|reply| WorkerRequest::ActiveModule { reply })
            .flatten()
    }

    fn debugger(&mut self, command: DebugCommand, interrupt: Arc<AtomicBool>) -> EngineResponse {
        let response = self.call_timed_response(":debugger", &interrupt, |exec_started, reply| {
            WorkerRequest::Debugger {
                command,
                interrupt: Arc::clone(&interrupt),
                exec_started,
                reply,
            }
        });
        // A paused phrase commits when the debugger lets it finish.
        if matches!(response, EngineResponse::Output { .. })
            && let Some(phrase) = self.pull_committed()
        {
            self.journal.record(phrase.clone());
            self.last_committed = Some(phrase);
        }
        response
    }

    fn debug_location(&self) -> Option<String> {
        self.call_query(|reply| WorkerRequest::DebugLocation { reply })
            .flatten()
    }

    fn tracked_watch_paths(&self) -> Vec<PathBuf> {
        self.call_query(|reply| WorkerRequest::TrackedWatchPaths { reply })
            .unwrap_or_default()
    }

    fn watch_reload_handle(&self) -> Option<WatchReloadHandle> {
        let slot = Arc::clone(&self.tx);
        Some(Arc::new(move |mode| reload_via_slot(&slot, mode)))
    }

    fn supports_redef(&self) -> bool {
        self.call_query(|reply| WorkerRequest::SupportsRedef { reply })
            .unwrap_or(false)
    }

    fn redef(&mut self, decl: &str) -> EngineResponse {
        self.last_committed = None;
        let response =
            self.call_response(&format!(":redef {decl}"), |reply| WorkerRequest::Redef {
                decl: decl.to_owned(),
                reply,
            });
        if matches!(response, EngineResponse::Output { .. })
            && let Some(phrase) = self.pull_committed()
        {
            self.journal.record(phrase.clone());
            self.last_committed = Some(phrase);
        }
        response
    }

    fn migrate(&mut self, cell: &str, expr: &str) -> EngineResponse {
        self.last_committed = None;
        let response = self.call_response(&format!(":migrate {cell}"), |reply| {
            WorkerRequest::Migrate {
                cell: cell.to_owned(),
                expr: expr.to_owned(),
                reply,
            }
        });
        if matches!(response, EngineResponse::Output { .. })
            && let Some(phrase) = self.pull_committed()
        {
            self.journal.record(phrase.clone());
            self.last_committed = Some(phrase);
        }
        response
    }

    fn resolve_load_path(&self, path: &Path) -> PathBuf {
        self.call_query(|reply| WorkerRequest::ResolveLoadPath {
            path: path.to_path_buf(),
            reply,
        })
        .unwrap_or_else(|| path.to_path_buf())
    }

    fn take_startup_notice(&mut self) -> Option<String> {
        self.call_query(|reply| WorkerRequest::TakeStartupNotice { reply })
            .flatten()
    }

    fn take_startup_error(&mut self) -> Option<(String, bool)> {
        self.call_query(|reply| WorkerRequest::TakeStartupError { reply })
            .flatten()
    }

    fn take_last_committed_phrase(&mut self) -> Option<CommittedPhrase> {
        self.last_committed.take()
    }

    fn replay_declaration(
        &mut self,
        original_phrase_id: usize,
        source: &str,
    ) -> Result<bool, String> {
        self.call_query(|reply| WorkerRequest::ReplayDeclaration {
            original_phrase_id,
            source: source.to_owned(),
            reply,
        })
        .unwrap_or_else(|| Err("REPL worker unavailable during replay".to_owned()))
    }

    fn restore_lost_let_bang(
        &mut self,
        original_phrase_id: usize,
        source: &str,
        reasons: &BTreeMap<String, String>,
    ) -> Result<(), String> {
        self.call_query(|reply| WorkerRequest::RestoreLostLetBang {
            original_phrase_id,
            source: source.to_owned(),
            reasons: reasons.clone(),
            reply,
        })
        .unwrap_or_else(|| Err("REPL worker unavailable during lost-binding restore".to_owned()))
    }

    fn lost_binding_names(&self) -> Vec<String> {
        self.call_query(|reply| WorkerRequest::LostBindingNames { reply })
            .unwrap_or_default()
    }

    fn measure_time(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.call_timed_response(
            &format!(":time {args}"),
            &interrupt,
            |exec_started, reply| WorkerRequest::MeasureTime {
                args: args.to_owned(),
                interrupt: Arc::clone(&interrupt),
                exec_started,
                reply,
            },
        )
    }

    fn run_tests(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.call_response(&format!(":test {args}"), Some(&interrupt), |reply| {
            WorkerRequest::RunTests {
                args: args.to_owned(),
                interrupt: Arc::clone(&interrupt),
                reply,
            }
        })
    }

    fn measure_alloc(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.call_timed_response(
            &format!(":alloc {args}"),
            &interrupt,
            |exec_started, reply| WorkerRequest::MeasureAlloc {
                args: args.to_owned(),
                interrupt: Arc::clone(&interrupt),
                exec_started,
                reply,
            },
        )
    }

    fn measure_profile(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.call_timed_response(
            &format!(":profile {args}"),
            &interrupt,
            |exec_started, reply| WorkerRequest::MeasureProfile {
                args: args.to_owned(),
                interrupt: Arc::clone(&interrupt),
                exec_started,
                reply,
            },
        )
    }

    fn render_saved_module(&mut self, module_name: &str) -> Result<String, String> {
        self.call_query(|reply| WorkerRequest::RenderSavedModule {
            module_name: module_name.to_owned(),
            reply,
        })
        .unwrap_or_else(|| Err("REPL worker unavailable".to_owned()))
    }

    fn phrase_source(&self, phrase_id: Option<usize>) -> Option<String> {
        self.call_query(|reply| WorkerRequest::PhraseSource { phrase_id, reply })
            .flatten()
    }

    fn save_image(&mut self, path: &Path) -> EngineResponse {
        self.call_response(&format!(":image save {}", path.display()), |reply| {
            WorkerRequest::SaveImage {
                path: path.to_path_buf(),
                reply,
            }
        })
    }

    fn load_image(&mut self, path: &Path) -> EngineResponse {
        let response = self.call_response(&format!(":image load {}", path.display()), |reply| {
            WorkerRequest::LoadImage {
                path: path.to_path_buf(),
                reply,
            }
        });
        if matches!(response, EngineResponse::Output { .. })
            && let Some(log) = self.session_log_snapshot()
        {
            self.sync_journal(log);
        }
        response
    }

    fn last_diagnostics(&self) -> Vec<StructuredDiag> {
        self.call_query(|reply| WorkerRequest::LastDiagnostics { reply })
            .unwrap_or_default()
    }

    fn complete_pending(&self, input: &str, at: u32) -> Vec<ReplCompletion> {
        self.call_query(|reply| WorkerRequest::CompletePending {
            input: input.to_owned(),
            at,
            reply,
        })
        .unwrap_or_default()
    }

    fn hover_pending(&self, input: &str, at: u32) -> Option<(String, (u32, u32))> {
        self.call_query(|reply| WorkerRequest::HoverPending {
            input: input.to_owned(),
            at,
            reply,
        })
        .flatten()
    }

    fn session_history(&self) -> Vec<(usize, String)> {
        self.call_query(|reply| WorkerRequest::SessionHistory { reply })
            .unwrap_or_default()
    }

    fn session_log_snapshot(&self) -> Option<SessionLog> {
        self.call_query(|reply| WorkerRequest::SessionLogSnapshot { reply })
            .flatten()
    }

    #[cfg(feature = "vm")]
    fn debug_action(&mut self, action: super::tui::DebugAction) -> super::tui::DebugReply {
        self.call_query(|reply| WorkerRequest::Debug { action, reply })
            .unwrap_or_else(|| Err("could not reach the VM debugger worker".to_owned()))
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
