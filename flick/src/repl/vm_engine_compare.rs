//! `let!` execution, recovery hooks, and `:compare` history/plan helpers for [`VmReplEngine`].

use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::iface::{Export, Interface};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::Compilation;
use flick_core::repl::{Accepted, LetBang, PrintableValue, SessionPhraseKind, TypePrintContext};
use flick_core::types::{Type, show_type};
use flick_vm::repl_host::{ExpressionRequest, LetBangRequest};
use flick_vm::session::{EvalOutcome, PrintableEvalOutcome};

use super::compare::ComparePlan;
use super::compare::history::{
    CAPTURE_LIMITS, LetBangBinder, build_compare_plan, let_bang_binders_from_accepted,
};
use super::engine::{EngineResponse, ReplEngine, notify_execution_start};
use super::output::{accelerate_list_range, format_repl_value, map_vm_outcome};
use super::recovery::{CommittedPhrase, build_cached_binders};
use super::vm_engine::VmReplEngine;
use super::vm_errors;
use crate::vm::lower;

/// Owned execution metadata extracted from [`Accepted`] so `Session` borrows end
/// before checking lost bindings or driving `ReplHost`.
pub(crate) struct VmPhrasePlan {
    pub module: String,
    pub compilation: Compilation,
    pub expression: bool,
    pub is_task: bool,
    pub display_ty: Option<Type>,
    pub err_type: Option<Type>,
    pub show_fn: Option<String>,
    pub type_ctx: TypePrintContext,
    pub let_bang: Option<LetBang>,
    pub let_bang_binders: Vec<LetBangBinder>,
    pub decl_entries: Vec<MemoryName>,
    pub phrase_names: Vec<Export>,
    pub phrase_iface: Interface,
}

impl VmPhrasePlan {
    pub(crate) fn from_accepted(accepted: Accepted<'_>) -> Self {
        let module = accepted.phrase.module.clone();
        let let_bang_binders = accepted.let_bang.as_ref().map_or_else(Vec::new, |plan| {
            let_bang_binders_from_accepted(&accepted, &plan.binders)
        });
        let decl_entries = accepted.phrase.value_globals();
        let phrase_names = accepted.phrase.names.clone();
        let phrase_iface = accepted.phrase.interface.clone();
        let type_ctx = accepted.type_print_context();
        let display_ty = if accepted.is_task {
            accepted
                .ok_type
                .clone()
                .or_else(|| accepted.value_type.clone())
        } else {
            accepted.value_type.clone()
        };
        Self {
            module,
            compilation: accepted.compilation,
            expression: accepted.expression,
            is_task: accepted.is_task,
            display_ty,
            err_type: accepted.err_type,
            show_fn: accepted.show_fn,
            type_ctx,
            let_bang: accepted.let_bang,
            let_bang_binders,
            decl_entries,
            phrase_names,
            phrase_iface,
        }
    }
}

impl VmReplEngine {
    pub(super) fn eval_vm_expression(
        &mut self,
        plan: VmPhrasePlan,
        input: &str,
        interrupt: Arc<AtomicBool>,
    ) -> EngineResponse {
        if self.host.debugging() {
            return self.eval_debugged(plan, input, &interrupt);
        }
        let entry = MemoryName::new(&plan.module, "it");
        let show_entry = plan
            .show_fn
            .as_deref()
            .map(|name| MemoryName::new(&plan.module, name));
        let mut lower_entries = vec![entry.clone()];
        if let Some(show_name) = show_entry.as_ref() {
            lower_entries.push(show_name.clone());
        }
        let mut lowered = match lower::lower(&plan.compilation, &lower_entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);
        notify_execution_start();
        let outcome = self.host.eval_expression(
            &ExpressionRequest {
                program: &lowered.program,
                entry: &entry,
                show_entry: show_entry.as_ref(),
                value_type: plan.display_ty.as_ref(),
                type_ctx: &plan.type_ctx,
                limits: &self.print_options.limits,
                root: lowered.root.as_ref(),
                await_task: plan.is_task,
            },
            Some(interrupt),
        );
        let resp = self.finish_printable_outcome(outcome, plan.display_ty.as_ref(), plan.err_type);
        if matches!(resp, EngineResponse::Output { .. }) {
            self.record_vm_committed(SessionPhraseKind::Expression, input);
        }
        resp
    }

    pub(super) fn eval_vm_declarations(
        &mut self,
        plan: VmPhrasePlan,
        input: &str,
        interrupt: &Arc<AtomicBool>,
    ) -> EngineResponse {
        let decl_kind = self
            .session
            .phrase_log()
            .last()
            .map_or(SessionPhraseKind::Declaration, |p| p.kind);
        if plan.decl_entries.is_empty() {
            self.host.register_module_interface(plan.phrase_iface);
            self.compare_history
                .record_decl(plan.module, input.to_owned());
            self.record_vm_committed(decl_kind, input);
            return EngineResponse::Output {
                stdout: String::new(),
                result: None,
            };
        }
        if self.host.debugging() {
            return self.eval_debugged_declarations(plan, decl_kind, input, interrupt);
        }
        let mut lowered = match lower::lower(&plan.compilation, &plan.decl_entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);
        notify_execution_start();
        let outcome = self.host.eval_declarations(
            &lowered.program,
            &plan.module,
            &plan.decl_entries,
            lowered.root.as_ref(),
            Some(interrupt),
        );
        let resp = self.finish_declaration_outcome(outcome);
        if matches!(resp, EngineResponse::Output { .. }) {
            self.register_repl_exports(&plan.module, &plan.phrase_names, &plan.phrase_iface);
            self.compare_history
                .record_decl(plan.module, input.to_owned());
            self.record_vm_committed(decl_kind, input);
        }
        resp
    }

    pub(super) fn finish_printable_outcome(
        &mut self,
        outcome: PrintableEvalOutcome,
        display_ty: Option<&Type>,
        err_type: Option<Type>,
    ) -> EngineResponse {
        match outcome {
            PrintableEvalOutcome::Value { value, stdout } => {
                let result = format_repl_value(
                    &value,
                    display_ty,
                    &self.print_options,
                    self.max_value_bytes_val(),
                );
                self.last_printable = Some(value);
                EngineResponse::Output {
                    stdout,
                    result: Some(result),
                }
            }
            PrintableEvalOutcome::Other(EvalOutcome::TypedError { rendered, stdout }) => {
                self.session.rollback_last();
                let message = match err_type {
                    Some(ty) => format!("{rendered} : {}", show_type(&ty)),
                    None => rendered,
                };
                EngineResponse::TypedError { stdout, message }
            }
            PrintableEvalOutcome::Other(other) => {
                let resp = map_vm_outcome(other, &self.session);
                self.session.rollback_last();
                resp
            }
        }
    }

    pub(super) fn finish_declaration_outcome(&mut self, outcome: EvalOutcome) -> EngineResponse {
        match outcome {
            EvalOutcome::Declaration { stdout } => EngineResponse::Output {
                stdout,
                result: None,
            },
            other => {
                let resp = map_vm_outcome(other, &self.session);
                self.session.rollback_last();
                resp
            }
        }
    }

    pub(super) fn eval_vm_let_bang(
        &mut self,
        plan: VmPhrasePlan,
        lb: &LetBang,
        input: &str,
        interrupt: &Arc<AtomicBool>,
    ) -> EngineResponse {
        if self.host.debugging() {
            return self.eval_debugged_let_bang(plan, lb, input, interrupt);
        }
        let resp = self.eval_let_bang(
            &plan.module,
            lb,
            &plan.compilation,
            plan.is_task,
            plan.err_type,
            interrupt,
        );
        if matches!(resp, EngineResponse::Output { .. }) {
            self.register_repl_exports(&plan.module, &plan.phrase_names, &plan.phrase_iface);
            self.project_state
                .let_bang_sources
                .insert(plan.module.clone(), input.to_owned());
            self.record_vm_let_bang(plan.module, input, &plan.type_ctx, plan.let_bang_binders);
        }
        resp
    }

    pub(super) fn eval_let_bang(
        &mut self,
        module: &str,
        plan: &LetBang,
        compilation: &Compilation,
        is_task: bool,
        err_type: Option<Type>,
        interrupt: &Arc<AtomicBool>,
    ) -> EngineResponse {
        let rhs_entry = MemoryName::new(module, &plan.rhs_binding);
        let val_entry = MemoryName::new(module, &plan.val_binding);
        let binder_entries: Vec<MemoryName> = plan
            .binders
            .iter()
            .map(|name| MemoryName::new(module, name))
            .collect();
        let mut lower_entries = Vec::with_capacity(1 + binder_entries.len());
        lower_entries.push(rhs_entry.clone());
        lower_entries.extend(binder_entries.iter().cloned());
        let mut lowered = match lower::lower(compilation, &lower_entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        accelerate_list_range(&mut lowered.program);
        notify_execution_start();
        let outcome = self.host.eval_let_bang(
            &LetBangRequest {
                program: &lowered.program,
                module,
                rhs_entry: &rhs_entry,
                val_entry: &val_entry,
                binders: &binder_entries,
                root: lowered.root.as_ref(),
                await_task: is_task,
            },
            Some(interrupt),
        );
        self.finish_let_bang_outcome(outcome, err_type)
    }

    pub(super) fn finish_let_bang_outcome(
        &mut self,
        outcome: EvalOutcome,
        err_type: Option<Type>,
    ) -> EngineResponse {
        match outcome {
            EvalOutcome::Declaration { stdout } => EngineResponse::Output {
                stdout,
                result: None,
            },
            EvalOutcome::TypedError { rendered, stdout } => {
                self.session.rollback_last();
                let message = match err_type {
                    Some(ty) => format!("{rendered} : {}", show_type(&ty)),
                    None => rendered,
                };
                EngineResponse::TypedError { stdout, message }
            }
            other => {
                let resp = map_vm_outcome(other, &self.session);
                self.session.rollback_last();
                resp
            }
        }
    }

    pub(super) fn record_vm_let_bang(
        &mut self,
        module: String,
        source: &str,
        type_ctx: &TypePrintContext,
        mut binders: Vec<LetBangBinder>,
    ) {
        for binder in &mut binders {
            let mem_name = MemoryName::new(&module, &binder.name);
            binder.value = self.host.extract_global_printable(
                &mem_name,
                binder.ty.as_ref(),
                type_ctx,
                &CAPTURE_LIMITS,
            );
        }
        let snapshots: Vec<(String, Option<PrintableValue>)> = binders
            .iter()
            .map(|b| (b.name.clone(), b.value.clone()))
            .collect();
        self.session.set_let_bang_snapshots(&module, snapshots);
        let cached = build_cached_binders(&binders, type_ctx);
        self.compare_history.record_let_bang(module, binders);
        self.last_committed = Some(CommittedPhrase {
            kind: SessionPhraseKind::LetBang,
            source: source.to_owned(),
            let_bang_binders: cached,
        });
    }

    pub(super) fn check_vm_lost_binding(
        &mut self,
        compilation: &Compilation,
        module: &str,
    ) -> Option<EngineResponse> {
        let lost = self.session.check_uses_lost_binding(compilation, module)?;
        self.session.rollback_last();
        Some(EngineResponse::Error {
            stdout: String::new(),
            message: lost.diagnostic_message(),
        })
    }

    pub(super) fn record_vm_committed(&mut self, kind: SessionPhraseKind, source: &str) {
        self.last_committed = Some(CommittedPhrase {
            kind,
            source: source.to_owned(),
            let_bang_binders: Vec::new(),
        });
    }

    pub(super) fn replay_vm_declaration(
        &mut self,
        original_phrase_id: usize,
        source: &str,
    ) -> Result<bool, String> {
        let plan = match self.session.enter(source) {
            Ok(accepted) => VmPhrasePlan::from_accepted(accepted),
            Err(d) => {
                return Err(vm_errors::render_diagnostics(
                    &self.session,
                    &d,
                    self.print_options.color,
                ));
            }
        };
        if let Some(lost) = self
            .session
            .check_uses_lost_binding(&plan.compilation, &plan.module)
        {
            self.session.rollback_last();
            self.session
                .enter_lost_declaration(original_phrase_id, source, &lost)
                .map_err(|d| {
                    vm_errors::render_diagnostics(&self.session, &d, self.print_options.color)
                })?;
            return Ok(false);
        }
        if plan.decl_entries.is_empty() {
            self.compare_history
                .record_decl(plan.module, source.to_owned());
            return Ok(true);
        }
        let mut lowered = match lower::lower(&plan.compilation, &plan.decl_entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return Err(format!("VM lowering failed: {err}"));
            }
        };
        accelerate_list_range(&mut lowered.program);
        let interrupt = Arc::new(AtomicBool::new(false));
        let outcome = self.host.eval_declarations(
            &lowered.program,
            &plan.module,
            &plan.decl_entries,
            lowered.root.as_ref(),
            Some(&interrupt),
        );
        match outcome {
            EvalOutcome::Declaration { .. } => {
                self.compare_history
                    .record_decl(plan.module, source.to_owned());
                Ok(true)
            }
            other => {
                let resp = map_vm_outcome(other, &self.session);
                self.session.rollback_last();
                match resp {
                    EngineResponse::TypedError { message, .. }
                    | EngineResponse::Error { message, .. } => Err(message),
                    EngineResponse::UnhandledEffect { hint, .. } => Err(hint),
                    EngineResponse::Interrupted { .. } => Err("interrupted".to_owned()),
                    EngineResponse::Output { .. } => Ok(true),
                }
            }
        }
    }

    pub(super) fn restore_vm_lost_let_bang(
        &mut self,
        original_phrase_id: usize,
        source: &str,
        reasons: &BTreeMap<String, String>,
    ) -> Result<(), String> {
        self.session
            .enter_lost_let_bang(original_phrase_id, source, reasons)
            .map(|_| ())
            .map_err(|d| vm_errors::render_diagnostics(&self.session, &d, self.print_options.color))
    }

    pub(super) fn vm_lost_binding_names(&self) -> Vec<String> {
        self.session
            .lost_bindings()
            .values()
            .filter(|lost| lost.origin_name.is_none())
            .map(|lost| lost.name.clone())
            .collect()
    }

    pub(super) fn prepare_vm_compare(&mut self, expr: &str) -> Result<ComparePlan, String> {
        if self.host.is_paused() {
            return Err(super::vm_breakpoints::PAUSED.to_owned());
        }
        build_compare_plan(
            &mut self.session,
            &mut self.compare_history,
            expr,
            self.print_options.color,
            |_, _, _, _| None,
        )
    }

    pub(super) fn take_vm_last_printable(&mut self) -> Option<PrintableValue> {
        self.last_printable.take()
    }
}

#[allow(dead_code)]
fn _assert_vm_is_repl_engine(_: &dyn ReplEngine) {}
