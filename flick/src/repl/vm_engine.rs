//! In-process VM [`ReplEngine`] backed by `flick_core::repl::Session` and
//! `flick_vm::session::VmSession`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::{
    HandlerStyle, PrintOptions, PrintableValue, ReplCompletion, SearchLimit, Session,
    SessionPhraseKind,
};
use flick_core::types::show_signature;
use flick_vm::session::{EvalOutcome, HandlerKind, VmSession};

use super::bytecode::BytecodeView;
use super::compare::ComparePlan;
use super::compare::history::CompareHistory;
use super::config::{RedefMode, ReplayEffectsPolicy};
use super::engine::{
    EngineResponse, FixPreview, ReloadMode, ReloadOutcome, ReplEngine, StructuredDiag,
    extract_structured_diags,
};
use super::output::{DEFAULT_MAX_VALUE_BYTES, map_vm_outcome};
use super::recovery::CommittedPhrase;
use super::view::{CodeViewKind, CodeViewOptions, render_code_view};
use super::vm_engine_compare::VmPhrasePlan;
use super::vm_errors;
use super::vm_project::VmProjectState;
use crate::vm::lower;

/// Live VM REPL engine combining incremental checking with persistent VM execution.
pub struct VmReplEngine {
    pub(super) session: Session,
    pub(super) vm: VmSession,
    pub(super) print_options: PrintOptions,
    pub(super) max_value_bytes: usize,
    pub(super) compare_history: CompareHistory,
    pub(super) last_printable: Option<PrintableValue>,
    pub(super) project_state: VmProjectState,
    pub(super) last_committed: Option<CommittedPhrase>,
    pub(super) last_diagnostics: Vec<StructuredDiag>,
    pub(super) debug_task: Option<super::vm_debug::DebugTask>,
}

impl Default for VmReplEngine {
    fn default() -> Self {
        Self::new()
    }
}

impl VmReplEngine {
    pub fn new() -> Self {
        Self::with_print_options(PrintOptions::plain())
    }

    pub fn with_print_options(print_options: PrintOptions) -> Self {
        Self {
            session: Session::with_target("vm"),
            vm: VmSession::new(),
            print_options,
            max_value_bytes: DEFAULT_MAX_VALUE_BYTES,
            compare_history: CompareHistory::default(),
            last_printable: None,
            project_state: VmProjectState::default(),
            last_committed: None,
            last_diagnostics: Vec::new(),
            debug_task: None,
        }
    }

    pub(super) const fn max_value_bytes_val(&self) -> usize {
        self.max_value_bytes
    }

    #[cfg(test)]
    pub(super) fn vm_session_mut(&mut self) -> &mut VmSession {
        &mut self.vm
    }
}

impl ReplEngine for VmReplEngine {
    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.last_printable = None;
        self.last_committed = None;
        self.last_diagnostics.clear();
        if self.project_state.redef_mode == RedefMode::Hotswap
            && self.session.is_existing_value_redef(input)
        {
            return self.redef_impl(input);
        }
        let plan = match self.session.enter(input) {
            Ok(accepted) => VmPhrasePlan::from_accepted(accepted),
            Err(diagnostics) => {
                self.last_diagnostics = extract_structured_diags(&diagnostics);
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: self.render_diagnostics(&diagnostics),
                };
            }
        };

        if let Some(err_resp) = self.check_vm_lost_binding(&plan.compilation, &plan.module) {
            return err_resp;
        }
        if let Some(lb) = plan.let_bang {
            let resp = self.eval_let_bang(
                &plan.module,
                &lb,
                &plan.compilation,
                plan.is_task,
                plan.err_type,
                &interrupt,
            );
            if matches!(resp, EngineResponse::Output { .. }) {
                self.register_repl_exports(&plan.module, &plan.phrase_names, &plan.phrase_iface);
                self.project_state
                    .let_bang_sources
                    .insert(plan.module.clone(), input.to_owned());
                self.record_vm_let_bang(plan.module, input, &plan.type_ctx, plan.let_bang_binders);
            }
            resp
        } else if plan.expression {
            self.eval_vm_expression(plan, input, interrupt)
        } else {
            self.eval_vm_declarations(plan, input, &interrupt)
        }
    }

    fn handle(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.last_committed = None;
        let accepted = match self.session.enter_handle(expr) {
            Ok(accepted) => accepted,
            Err(diagnostics) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: self.render_diagnostics(&diagnostics),
                };
            }
        };
        let module = accepted.phrase.module.clone();
        let entry = MemoryName::new(&module, &accepted.global_name);
        let handled_effects = accepted.handled_effects.clone();
        let kind = match accepted.style {
            HandlerStyle::Thunk { returns_task } => HandlerKind::Thunk { returns_task },
            HandlerStyle::Task { returns_task } => HandlerKind::Task { returns_task },
        };
        let compilation = accepted.compilation;
        if let Some(err_resp) = self.check_vm_lost_binding(&compilation, &module) {
            return err_resp;
        }
        let lowered = match lower::lower(&compilation, slice::from_ref(&entry), false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        let outcome = self.vm.install_handler(
            &lowered.program,
            &entry,
            lowered.root.as_ref(),
            kind,
            handled_effects.clone(),
            Some(interrupt),
        );
        match outcome {
            EvalOutcome::Declaration { stdout } => {
                self.compare_history.record_handle(module, expr.to_owned());
                self.record_vm_committed(SessionPhraseKind::Handle, expr);
                let names: Vec<&str> = handled_effects
                    .iter()
                    .map(|e| e.rsplit('.').next().unwrap_or(e.as_str()))
                    .collect();
                let label = if names.is_empty() {
                    "installed handler".to_owned()
                } else {
                    format!("handling {}", names.join(", "))
                };
                EngineResponse::Output {
                    stdout,
                    result: Some(label),
                }
            }
            other => {
                self.session.rollback_last();
                map_vm_outcome(other)
            }
        }
    }

    fn provide(&mut self, expr: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.last_committed = None;
        let accepted = match self.session.enter_provide(expr) {
            Ok(accepted) => accepted,
            Err(diagnostics) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: self.render_diagnostics(&diagnostics),
                };
            }
        };
        let module = accepted.phrase.module.clone();
        let entry = MemoryName::new(&module, &accepted.global_name);
        let provided_services = accepted.provided_services.clone();
        let compilation = accepted.compilation;
        if let Some(err_resp) = self.check_vm_lost_binding(&compilation, &module) {
            return err_resp;
        }
        let lowered = match lower::lower(&compilation, slice::from_ref(&entry), false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        let outcome = self.vm.install_layer(
            &lowered.program,
            &entry,
            lowered.root.as_ref(),
            provided_services.clone(),
            Some(interrupt),
        );
        match outcome {
            EvalOutcome::Declaration { stdout } => {
                self.compare_history.record_provide(module, expr.to_owned());
                self.record_vm_committed(SessionPhraseKind::Provide, expr);
                let names: Vec<&str> = provided_services
                    .iter()
                    .map(|s| s.rsplit('.').next().unwrap_or(s.as_str()))
                    .collect();
                let label = if names.is_empty() {
                    "provided layer".to_owned()
                } else {
                    format!("provided {}", names.join(", "))
                };
                EngineResponse::Output {
                    stdout,
                    result: Some(label),
                }
            }
            other => {
                self.session.rollback_last();
                map_vm_outcome(other)
            }
        }
    }

    fn spawn_bg(&mut self, expr: &str) -> EngineResponse {
        let accepted = match self.session.enter_bg(expr) {
            Ok(accepted) => accepted,
            Err(diagnostics) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: self.render_diagnostics(&diagnostics),
                };
            }
        };
        let module = accepted.phrase.module.clone();
        let entry = MemoryName::new(&module, &accepted.global_name);
        let compilation = accepted.compilation;
        if let Some(err_resp) = self.check_vm_lost_binding(&compilation, &module) {
            return err_resp;
        }
        let lowered = match lower::lower(&compilation, slice::from_ref(&entry), false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        let summary = expr.lines().next().unwrap_or(expr).trim().to_owned();
        match self
            .vm
            .spawn_bg(&lowered.program, &entry, lowered.root.as_ref(), summary)
        {
            Ok(id) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(format!("[{id}] started")),
            },
            Err(message) => {
                self.session.rollback_last();
                EngineResponse::Error {
                    stdout: String::new(),
                    message,
                }
            }
        }
    }

    fn list_jobs(&self) -> Vec<String> {
        self.vm
            .list_jobs()
            .into_iter()
            .map(|job| format!("[{}] {} {}", job.id, job.status.label(), job.label))
            .collect()
    }

    fn kill_job(&mut self, id: u64) -> EngineResponse {
        match self.vm.kill_job(id) {
            Ok(outcome) => {
                if let Some(leak) = outcome.leak_error {
                    return EngineResponse::Error {
                        stdout: outcome.stdout,
                        message: format!("job {id} teardown leak: {leak}"),
                    };
                }
                EngineResponse::Output {
                    stdout: outcome.stdout,
                    result: Some(format!("[{}] {}", outcome.id, outcome.status.label())),
                }
            }
            Err(message) => EngineResponse::Error {
                stdout: String::new(),
                message,
            },
        }
    }

    fn type_of(&mut self, expr: &str) -> EngineResponse {
        match self.session.type_of_expr(expr) {
            Ok(ty) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(show_signature(&ty)),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn kind_of(&mut self, ty: &str) -> EngineResponse {
        match self.session.kind_of_type(ty) {
            Ok(kind) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(kind.to_string()),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn info_of(&mut self, name: &str) -> EngineResponse {
        match self.session.info_of(name) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn browse(&mut self, module: &str) -> EngineResponse {
        match self.session.browse_module(module) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn list_scope(&mut self, query: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(self.session.list_scope(query)),
        }
    }

    fn doc_of(&mut self, name: &str) -> EngineResponse {
        let options = self.print_options;
        match self.session.doc_of(name, &options) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse {
        match self.session.search_formatted(query, limit) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn code_view(
        &mut self,
        kind: CodeViewKind,
        expr: &str,
        options: CodeViewOptions,
    ) -> EngineResponse {
        render_code_view(
            &mut self.session,
            kind,
            expr,
            options,
            false,
            self.print_options.color,
        )
    }

    fn inspect_bytecode(
        &mut self,
        phrase: &str,
        options: CodeViewOptions,
    ) -> Result<BytecodeView, String> {
        BytecodeView::compile(&mut self.session, phrase, options, self.print_options.color)
    }

    fn prepare_fix(&self) -> FixPreview {
        vm_errors::prepare_fix(&self.session, self.print_options.color)
    }

    fn set_print_options(&mut self, options: PrintOptions) {
        self.print_options = options;
    }

    fn set_max_value_bytes(&mut self, max_bytes: usize) {
        self.max_value_bytes = max_bytes;
    }

    fn prepare_compare(&mut self, expr: &str) -> Result<ComparePlan, String> {
        self.prepare_vm_compare(expr)
    }

    fn take_last_printable(&mut self) -> Option<PrintableValue> {
        self.take_vm_last_printable()
    }

    fn complete(&self, input: &str, at: u32, dotted: bool) -> Vec<ReplCompletion> {
        self.session.complete_pending(input, at, dotted)
    }

    fn set_replay_effects(&mut self, policy: ReplayEffectsPolicy) {
        self.project_state.replay_effects = policy;
    }

    fn set_redef_mode(&mut self, mode: RedefMode) {
        self.set_redef_mode_impl(mode);
    }

    fn redef_mode(&self) -> RedefMode {
        self.redef_mode_impl()
    }

    fn replay_notices(&self) -> &[String] {
        &self.project_state.replay_notices
    }

    fn load_file(&mut self, path: &str) -> EngineResponse {
        self.load_file_impl(path)
    }

    fn reload(&mut self, mode: ReloadMode) -> ReloadOutcome {
        self.reload_impl(mode)
    }

    fn set_module(&mut self, module: &str) -> EngineResponse {
        self.set_module_impl(module)
    }

    fn active_module(&self) -> Option<String> {
        self.session.active_module().map(str::to_owned)
    }

    fn tracked_watch_paths(&self) -> Vec<PathBuf> {
        self.session.tracked_file_paths()
    }

    fn redef(&mut self, decl: &str) -> EngineResponse {
        self.redef_impl(decl)
    }

    fn migrate(&mut self, cell: &str, expr: &str) -> EngineResponse {
        self.migrate_impl(cell, expr)
    }

    fn take_startup_notice(&mut self) -> Option<String> {
        self.project_state.startup_notice.take()
    }

    fn take_last_committed_phrase(&mut self) -> Option<CommittedPhrase> {
        self.last_committed.take()
    }

    fn replay_declaration(
        &mut self,
        original_phrase_id: usize,
        source: &str,
    ) -> Result<bool, String> {
        self.replay_vm_declaration(original_phrase_id, source)
    }

    fn restore_lost_let_bang(
        &mut self,
        original_phrase_id: usize,
        source: &str,
        reasons: &BTreeMap<String, String>,
    ) -> Result<(), String> {
        self.restore_vm_lost_let_bang(original_phrase_id, source, reasons)
    }

    fn lost_binding_names(&self) -> Vec<String> {
        self.vm_lost_binding_names()
    }

    fn measure_time(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.vm_measure_time(args, &interrupt)
    }

    fn measure_alloc(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.vm_measure_alloc(args, interrupt)
    }

    fn measure_profile(&mut self, args: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.vm_measure_profile(args, interrupt)
    }

    fn render_saved_module(&mut self, module_name: &str) -> Result<String, String> {
        self.vm_render_saved_module(module_name)
    }

    fn phrase_source(&self, phrase_id: Option<usize>) -> Option<String> {
        self.vm_phrase_source(phrase_id)
    }

    fn save_image(&mut self, path: &Path) -> EngineResponse {
        self.vm_save_image(path)
    }

    fn load_image(&mut self, path: &Path) -> EngineResponse {
        self.vm_load_image(path)
    }

    fn last_diagnostics(&self) -> Vec<StructuredDiag> {
        self.last_diagnostics.clone()
    }

    fn complete_pending(&self, input: &str, at: u32) -> Vec<ReplCompletion> {
        let dotted = input[..(at as usize).min(input.len())].ends_with('.');
        self.session.complete_pending(input, at, dotted)
    }

    fn hover_pending(&self, input: &str, at: u32) -> Option<(String, (u32, u32))> {
        self.session.hover_pending(input, at)
    }

    fn session_history(&self) -> Vec<(usize, String)> {
        self.session
            .phrase_log()
            .iter()
            .map(|p| (p.id, p.source.clone()))
            .collect()
    }

    fn debug_action(&mut self, action: super::tui::DebugAction) -> super::tui::DebugReply {
        self.vm_debug_action(action)
    }

    fn shutdown(&mut self) -> Result<(), String> {
        self.vm.shutdown()
    }
}
