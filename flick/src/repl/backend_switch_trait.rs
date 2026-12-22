//! [`ReplEngine`] trait implementation for [`SwitchingReplEngine`].

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_core::ide::Help;
use flick_core::repl::{
    CheckedBuffer, DependencyQuery, DocSection, PrintOptions, ProjectRevision, PromoteCommand,
    Promoted, ReplCompletion, SearchLimit, SearchOutcome, SessionPhraseKind,
};
#[cfg(feature = "vm")]
use flick_vm::runtime::Runtime;

use super::backend_catalog::{discover_backends, format_backend_table};
use super::backend_switch::{ActiveEngine, SwitchingReplEngine};
#[cfg(feature = "vm")]
use super::bytecode::BytecodeView;
use super::compare::{CompareConfig, ComparePlan, run_compare};
use super::config::{RedefMode, ReplayEffectsPolicy};
use super::debug_command::DebugCommand;
use super::engine::{
    CompletionHandle, EngineResponse, FixPreview, PhraseTiming, ReloadMode, ReloadOutcome,
    ReplEngine, SignatureHandle, StructuredDiag, WatchReloadHandle,
};
use super::view::{CodeViewKind, CodeViewOptions};
use super::watches::{WatchOp, WatchReply};

impl ReplEngine for SwitchingReplEngine {
    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.run_tracked(|engine| engine.eval(input, interrupt))
    }

    fn handle(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.run_tracked(|engine| engine.handle(expr, interrupt))
    }

    fn provide(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.run_tracked(|engine| engine.provide(expr, interrupt))
    }

    fn spawn_bg(&mut self, expr: &str) -> EngineResponse {
        self.active_mut().spawn_bg(expr)
    }

    fn list_jobs(&self) -> Vec<String> {
        self.active_ref().list_jobs()
    }

    fn kill_job(&mut self, id: u64) -> EngineResponse {
        self.active_mut().kill_job(id)
    }

    fn type_of(&mut self, expr: &str) -> EngineResponse {
        self.active_mut().type_of(expr)
    }

    fn kind_of(&mut self, ty: &str) -> EngineResponse {
        self.active_mut().kind_of(ty)
    }

    fn info_of(&mut self, name: &str) -> EngineResponse {
        self.active_mut().info_of(name)
    }

    fn dependencies(&mut self, query: DependencyQuery, name: &str) -> EngineResponse {
        self.active_mut().dependencies(query, name)
    }

    fn browse(&mut self, module: &str) -> EngineResponse {
        self.active_mut().browse(module)
    }

    fn list_scope(&mut self, query: &str) -> EngineResponse {
        self.active_mut().list_scope(query)
    }

    fn search_outcome(
        &mut self,
        query: &str,
        limit: SearchLimit,
    ) -> Result<SearchOutcome, EngineResponse> {
        self.active_mut().search_outcome(query, limit)
    }

    fn doc_sections(&mut self, name: &str) -> Option<Vec<DocSection>> {
        self.active_mut().doc_sections(name)
    }

    fn doc_of(&mut self, name: &str) -> EngineResponse {
        self.active_mut().doc_of(name)
    }

    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse {
        self.active_mut().search(query, limit)
    }

    fn code_view(
        &mut self,
        kind: CodeViewKind,
        expr: &str,
        options: CodeViewOptions,
    ) -> EngineResponse {
        self.active_mut().code_view(kind, expr, options)
    }

    #[cfg(feature = "vm")]
    fn inspect_bytecode(
        &mut self,
        phrase: &str,
        options: CodeViewOptions,
    ) -> Result<BytecodeView, String> {
        self.active_mut().inspect_bytecode(phrase, options)
    }

    fn prepare_fix(&self) -> FixPreview {
        self.active_ref().prepare_fix()
    }

    fn set_print_options(&mut self, options: PrintOptions) {
        self.print_options = options;
        self.active_mut().set_print_options(options);
    }

    fn set_max_value_bytes(&mut self, max_bytes: usize) {
        self.max_value_bytes = max_bytes;
        self.active_mut().set_max_value_bytes(max_bytes);
    }

    fn timed_out(&self) -> bool {
        self.active_ref().timed_out()
    }

    fn set_timeout(&mut self, timeout: Option<Duration>) {
        self.timeout = timeout;
        self.active_mut().set_timeout(timeout);
    }

    fn defers_timeout_until_execution(&self) -> bool {
        self.active_ref().defers_timeout_until_execution()
    }

    fn set_replay_effects(&mut self, policy: ReplayEffectsPolicy) {
        self.replay_effects = policy;
        self.active_mut().set_replay_effects(policy);
    }

    fn set_redef_mode(&mut self, mode: RedefMode) {
        self.redef_mode = mode;
        self.active_mut().set_redef_mode(mode);
    }

    fn redef_mode(&self) -> RedefMode {
        self.redef_mode
    }

    fn replay_notices(&self) -> &[String] {
        &self.combined_notices
    }

    fn last_timing(&self) -> Option<PhraseTiming> {
        self.active_ref().last_timing()
    }

    fn backend_name(&self) -> &str {
        &self.active_name
    }

    fn list_backends(&self) -> String {
        let (mode, version) = self.active_mode_and_version();
        let entries = discover_backends(
            &self.active_name,
            mode,
            version,
            self.project_context.as_ref(),
        );
        format_backend_table(&entries)
    }

    fn interrupt_note(&self) -> Option<&str> {
        self.last_interrupt_note
            .as_deref()
            .or_else(|| self.active_ref().interrupt_note())
    }

    fn prepare_compare(&mut self, expr: &str) -> Result<ComparePlan, String> {
        self.active_mut().prepare_compare(expr)
    }

    fn compare(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        if self.active_ref().debug_location().is_some() {
            return EngineResponse::Error {
                stdout: String::new(),
                message: super::engine_types::PAUSED_SESSION_REFUSAL.to_owned(),
            };
        }
        let config = CompareConfig {
            #[cfg(feature = "vm")]
            runtime: match &self.vm_context_error {
                Some(err) => Err(err.clone()),
                None => Ok(self
                    .project_context
                    .as_ref()
                    .map_or_else(Runtime::compiled, |ctx| ctx.runtime)),
            },
            print_options: self.print_options,
            max_value_bytes: self.max_value_bytes,
            timeout: self.timeout,
            project_context: self.project_context.clone(),
        };
        let active: &mut dyn ReplEngine = match &mut self.active {
            #[cfg(feature = "vm")]
            ActiveEngine::Vm(vm) => vm.as_mut(),
            ActiveEngine::Backend(backend) => backend.as_mut(),
        };
        run_compare(active, &mut self.resolver, args, &config, &interrupt)
    }

    fn switch_backend(&mut self, name: &str) -> EngineResponse {
        if self.active_ref().debug_location().is_some() {
            return EngineResponse::Error {
                stdout: String::new(),
                message: super::engine_types::PAUSED_SESSION_REFUSAL.to_owned(),
            };
        }
        self.combined_notices.clear();
        let name = name.trim();
        match self.open_and_restore(name, "switched backend to", false) {
            Ok((fresh, summary, mut warnings)) => {
                warnings.extend(dropped_breakpoints(self.active_mut()));
                let _ = self.active_mut().shutdown();
                self.active = fresh;
                name.clone_into(&mut self.active_name);
                self.sync_handles();
                self.combined_notices = warnings;
                EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(summary),
                }
            }
            Err(message) => EngineResponse::Error {
                stdout: String::new(),
                message,
            },
        }
    }

    fn restart(&mut self) -> EngineResponse {
        if self.active_ref().debug_location().is_some() {
            return EngineResponse::Error {
                stdout: String::new(),
                message: super::engine_types::PAUSED_SESSION_REFUSAL.to_owned(),
            };
        }
        self.combined_notices.clear();
        let name = self.active_name.clone();
        let dropped = dropped_breakpoints(self.active_mut());
        let _ = self.active_mut().shutdown();
        match self.open_and_restore(&name, "restarted", true) {
            Ok((fresh, summary, mut warnings)) => {
                warnings.extend(dropped);
                self.active = fresh;
                self.sync_handles();
                self.combined_notices = warnings;
                EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(summary),
                }
            }
            Err(message) => EngineResponse::Error {
                stdout: String::new(),
                message,
            },
        }
    }

    fn complete(&self, input: &str, at: u32, dotted: bool) -> Vec<ReplCompletion> {
        self.active_ref().complete(input, at, dotted)
    }

    fn signature_handle(&self) -> Option<SignatureHandle> {
        let slot = Arc::clone(&self.signature_slot);
        Some(Arc::new(move |input, at| {
            let handle = slot.lock().ok()?.clone()?;
            handle(input, at)
        }))
    }

    fn completion_handle(&self) -> Option<CompletionHandle> {
        let slot = Arc::clone(&self.completion_slot);
        Some(Arc::new(move |input, at, dotted| {
            let handle = slot.lock().ok().and_then(|g| g.clone());
            match handle {
                Some(h) => h(input, at, dotted),
                None => Vec::new(),
            }
        }))
    }

    fn load_file(&mut self, path: &str) -> EngineResponse {
        self.active_mut().load_file(path)
    }

    fn reload(&mut self, mode: ReloadMode) -> ReloadOutcome {
        #[cfg(feature = "vm")]
        if self.is_pinned() {
            return self.repin();
        }
        self.active_mut().reload(mode)
    }

    #[cfg(feature = "vm")]
    fn pin(&mut self, args: &str) -> EngineResponse {
        self.pin_command(args)
    }

    #[cfg(feature = "vm")]
    fn pinned_header(&self) -> Vec<String> {
        (self.project_context.as_ref()).map_or_else(Vec::new, |context| context.pinning.header())
    }

    fn project_revision(&self) -> ProjectRevision {
        self.active_ref().project_revision()
    }

    fn check_buffer(&mut self, path: &Path, text: &str) -> Result<CheckedBuffer, String> {
        self.active_mut().check_buffer(path, text)
    }

    fn set_module(&mut self, module: &str) -> EngineResponse {
        self.active_mut().set_module(module)
    }

    fn active_module(&self) -> Option<String> {
        self.active_ref().active_module()
    }

    fn tracked_watch_paths(&self) -> Vec<PathBuf> {
        self.active_ref().tracked_watch_paths()
    }

    fn watch(&mut self, op: WatchOp, interrupt: Arc<AtomicBool>) -> WatchReply {
        self.active_mut().watch(op, interrupt)
    }

    fn watch_reload_handle(&self) -> Option<WatchReloadHandle> {
        let slot = Arc::clone(&self.watch_slot);
        Some(Arc::new(move |mode| {
            let handle = slot.lock().ok().and_then(|g| g.clone());
            match handle {
                Some(h) => h(mode),
                None => ReloadOutcome::Error {
                    diagnostics: Vec::new(),
                    message: "`:reload` is not supported by the active backend".to_owned(),
                    already_reported: false,
                },
            }
        }))
    }

    fn supports_redef(&self) -> bool {
        self.active_ref().supports_redef()
    }

    fn redef(&mut self, decl: &str) -> EngineResponse {
        self.run_tracked(|engine| engine.redef(decl))
    }

    fn migrate(&mut self, cell: &str, expr: &str) -> EngineResponse {
        self.run_tracked(|engine| engine.migrate(cell, expr))
    }

    fn resolve_load_path(&self, path: &Path) -> PathBuf {
        let active = self.active_ref().resolve_load_path(path);
        if active.exists() {
            return active;
        }
        if let Some(ctx) = self.project_context.as_ref() {
            return ctx.resolve_relative_path(path, None);
        }
        active
    }

    fn take_startup_notice(&mut self) -> Option<String> {
        self.active_mut().take_startup_notice()
    }

    fn take_startup_error(&mut self) -> Option<(String, bool)> {
        self.active_mut().take_startup_error()
    }

    fn rerun(&mut self, phrase_id: usize, interrupt: Arc<AtomicBool>) -> EngineResponse {
        if let Some(entry) = self.log.get(phrase_id).cloned() {
            return match entry.kind {
                SessionPhraseKind::Handle => self.handle(&entry.source, interrupt),
                SessionPhraseKind::Provide => self.provide(&entry.source, interrupt),
                SessionPhraseKind::Redef => self.redef(&entry.source),
                SessionPhraseKind::Import
                | SessionPhraseKind::Declaration
                | SessionPhraseKind::LetBang
                | SessionPhraseKind::Expression => self.eval(&entry.source, interrupt),
            };
        }
        if let Some(source) = self.active_ref().phrase_source(Some(phrase_id)) {
            return self.eval(&source, interrupt);
        }
        EngineResponse::Error {
            stdout: String::new(),
            message: format!("no phrase {phrase_id} in session history"),
        }
    }

    fn measure_time(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.run_tracked(|e| e.measure_time(args, interrupt))
    }

    fn run_tests(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.run_tracked(|e| e.run_tests(args, interrupt))
    }

    fn measure_alloc(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.run_tracked(|e| e.measure_alloc(args, interrupt))
    }

    fn measure_profile(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.run_tracked(|e| e.measure_profile(args, interrupt))
    }

    fn render_saved_module(&mut self, module_name: &str) -> Result<String, String> {
        self.active_mut().render_saved_module(module_name)
    }

    fn promote(&mut self, command: PromoteCommand) -> Result<Promoted, String> {
        self.active_mut().promote(command)
    }

    fn phrase_source(&self, phrase_id: Option<usize>) -> Option<String> {
        match phrase_id {
            Some(id) => self.log.get(id).map(|e| e.source.clone()),
            None => self.log.entries().last().map(|e| e.source.clone()),
        }
        .or_else(|| self.active_ref().phrase_source(phrase_id))
    }

    fn save_image(&mut self, path: &Path) -> EngineResponse {
        self.active_mut().save_image(path)
    }

    fn load_image(&mut self, path: &Path) -> EngineResponse {
        self.combined_notices.clear();
        let response = self.active_mut().load_image(path);
        if matches!(response, EngineResponse::Output { .. })
            && let Some(log) = self.active_ref().session_log_snapshot()
        {
            self.log = log;
        }
        response
    }

    fn last_diagnostics(&self) -> Vec<StructuredDiag> {
        self.active_ref().last_diagnostics()
    }

    fn lost_binding_names(&self) -> Vec<String> {
        self.active_ref().lost_binding_names()
    }

    fn signature_help_pending(&self, input: &str, at: u32) -> Option<Help> {
        self.active_ref().signature_help_pending(input, at)
    }

    fn hover_pending(&self, input: &str, at: u32) -> Option<(String, (u32, u32))> {
        self.active_ref().hover_pending(input, at)
    }

    fn session_history(&self) -> Vec<(usize, String)> {
        if self.log.entries().is_empty() {
            self.active_ref().session_history()
        } else {
            self.log
                .entries()
                .iter()
                .map(|e| (e.id, e.source.clone()))
                .collect()
        }
    }

    fn session_log_snapshot(&self) -> Option<super::recovery::SessionLog> {
        Some(self.log.clone())
    }

    #[cfg(feature = "vm")]
    fn debug_action(&mut self, action: super::tui::DebugAction) -> super::tui::DebugReply {
        self.active_mut().debug_action(action)
    }

    fn debugger(&mut self, command: DebugCommand, interrupt: Arc<AtomicBool>) -> EngineResponse {
        // A resumed phrase that finishes commits, as an evaluated one does.
        self.run_tracked(|engine| engine.debugger(command, interrupt))
    }

    fn debug_location(&self) -> Option<String> {
        self.active_ref().debug_location()
    }

    fn shutdown(&mut self) -> Result<(), String> {
        self.active_mut().shutdown()
    }
}

/// The notice for the breakpoints an engine that is replaced drops: a new
/// engine starts without any.
fn dropped_breakpoints(engine: &mut dyn ReplEngine) -> Option<String> {
    let listed = engine.debugger(DebugCommand::Breaks, Arc::new(AtomicBool::new(false)));
    match listed {
        EngineResponse::Output {
            result: Some(list), ..
        } if list != "no breakpoints" => Some(format!("dropped the breakpoints:\n{list}")),
        _ => None,
    }
}
