//! `let!` execution and `:compare` history/plan helpers for [`VmReplEngine`].

use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::Compilation;
use flick_core::repl::{LetBang, PrintableValue, TypePrintContext};
use flick_core::types::{Type, show_type};
use flick_vm::session::{EvalOutcome, PrintableEvalOutcome};

use super::compare::ComparePlan;
use super::compare::history::{CAPTURE_LIMITS, LetBangBinder, build_compare_plan};
use super::engine::EngineResponse;
use super::output::{format_repl_value, map_vm_outcome};
use super::vm_engine::VmReplEngine;
use crate::vm::lower;

impl VmReplEngine {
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
        let lowered = match lower::lower(compilation, &lower_entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: format!("VM lowering failed: {err}"),
                };
            }
        };
        let outcome = self.vm.eval_let_bang(
            &lowered.program,
            module,
            &rhs_entry,
            &val_entry,
            &binder_entries,
            lowered.root.as_ref(),
            is_task,
            Some(interrupt),
        );
        self.finish_let_bang_outcome(outcome, err_type)
    }

    fn finish_let_bang_outcome(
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
                self.session.rollback_last();
                map_vm_outcome(other)
            }
        }
    }

    pub(super) fn record_vm_let_bang(
        &mut self,
        module: String,
        type_ctx: &TypePrintContext,
        mut binders: Vec<LetBangBinder>,
    ) {
        for binder in &mut binders {
            let mem_name = MemoryName::new(&module, &binder.name);
            binder.value = self.vm.extract_global_printable(
                &mem_name,
                binder.ty.as_ref(),
                type_ctx,
                &CAPTURE_LIMITS,
            );
        }
        self.compare_history.record_let_bang(module, binders);
    }

    pub(super) fn prepare_vm_compare(&mut self, expr: &str) -> Result<ComparePlan, String> {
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
                self.session.rollback_last();
                map_vm_outcome(other)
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
                self.session.rollback_last();
                map_vm_outcome(other)
            }
        }
    }
}
