//! CLI driver for a debugged phrase paused on [`flick_vm::repl_host::ReplHost`]
//! and in-frame expression evaluation.

use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::{LetBang, SessionPhraseKind};
use flick_core::types::Type;
use flick_vm::repl_host::{
    DEFAULT_DEBUG_SLICE, DebugSourceInfo, DebugSourceInput, FrameEvalRequest, ReplHostStep,
    StartDeclarations, StartExpression, StartLetBang,
};
use flick_vm::session::{EvalOutcome, PrintableEvalOutcome};

use super::engine::EngineResponse;
use super::output::{accelerate_list_range, format_repl_value, map_vm_outcome};
use super::vm_breakpoints::{PausedKind, PausedPhrase, error};
use super::vm_engine::VmReplEngine;
use super::vm_engine_compare::VmPhrasePlan;
use crate::vm::lower;

impl VmReplEngine {
    /// Synchronizes compiler source tables into [`flick_vm::repl_host::ReplHost`]
    /// so line stepping and stop/stack reports show `<repl:N>` and `.fl` lines.
    pub(super) fn sync_debug_sources(&mut self) {
        let sources: Vec<DebugSourceInfo> = self
            .session
            .debug_sources()
            .map(|source| DebugSourceInfo {
                file: source.file,
                path: source.path.to_owned(),
                starts: source.starts.to_vec(),
                input: source.input.map(|(file, runs)| DebugSourceInput {
                    file,
                    runs: runs.to_vec(),
                }),
            })
            .collect();
        self.host.set_debug_sources(sources);
    }

    /// Runs an expression phrase through [`flick_vm::repl_host::ReplHost`]'s
    /// cooperative stepper so breakpoints and `:break error` can pause it.
    pub(super) fn eval_debugged(
        &mut self,
        plan: VmPhrasePlan,
        input: &str,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        let entry = MemoryName::new(&plan.module, "it");
        let show_entry = plan
            .show_fn
            .as_deref()
            .map(|name| MemoryName::new(&plan.module, name));
        let mut entries = vec![entry.clone()];
        entries.extend(show_entry.clone());
        let mut lowered = match lower::lower(&plan.compilation, &entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return error(format!("VM lowering failed: {err}"));
            }
        };
        accelerate_list_range(&mut lowered.program);
        self.sync_debug_sources();
        let started = self.host.start_expression(StartExpression {
            program: &lowered.program,
            entry: &entry,
            show_entry,
            value_type: plan.display_ty.clone(),
            type_ctx: plan.type_ctx.clone(),
            limits: self.print_options.limits,
            root: lowered.root.as_ref(),
            await_task: plan.is_task,
        });
        if let Err(outcome) = started {
            let outcome = PrintableEvalOutcome::Other(outcome);
            return self.finish_printable_outcome(outcome, plan.display_ty.as_ref(), plan.err_type);
        }
        self.paused_phrase = Some(PausedPhrase {
            input: input.to_owned(),
            type_ctx: plan.type_ctx,
            kind: PausedKind::Expression {
                display_ty: plan.display_ty,
                err_type: plan.err_type,
            },
        });
        self.drive_active_phrase(interrupt)
    }

    /// Runs a declaration phrase through [`flick_vm::repl_host::ReplHost`]'s
    /// cooperative stepper so breakpoints and `:break error` pause inside `let`
    /// initializers.
    pub(super) fn eval_debugged_declarations(
        &mut self,
        plan: VmPhrasePlan,
        decl_kind: SessionPhraseKind,
        input: &str,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        let mut lowered = match lower::lower(&plan.compilation, &plan.decl_entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return error(format!("VM lowering failed: {err}"));
            }
        };
        accelerate_list_range(&mut lowered.program);
        self.sync_debug_sources();
        let started = self.host.start_declarations(StartDeclarations {
            program: &lowered.program,
            module: plan.module.clone(),
            entries: &plan.decl_entries,
            root: lowered.root.as_ref(),
        });
        match started {
            Err(outcome) => self.finish_declaration_outcome(outcome),
            Ok(false) => {
                self.register_repl_exports(&plan.module, &plan.phrase_names, &plan.phrase_iface);
                self.compare_history
                    .record_decl(plan.module, input.to_owned());
                self.record_vm_committed(decl_kind, input);
                EngineResponse::Output {
                    stdout: String::new(),
                    result: None,
                }
            }
            Ok(true) => {
                self.paused_phrase = Some(PausedPhrase {
                    input: input.to_owned(),
                    type_ctx: plan.type_ctx,
                    kind: PausedKind::Declarations {
                        module: plan.module,
                        decl_kind,
                        phrase_names: plan.phrase_names,
                        phrase_iface: plan.phrase_iface,
                    },
                });
                self.drive_active_phrase(interrupt)
            }
        }
    }

    /// Runs a `let!` binding through [`flick_vm::repl_host::ReplHost`]'s
    /// cooperative stepper so breakpoints and `:break error` pause inside the
    /// RHS evaluation/task.
    pub(super) fn eval_debugged_let_bang(
        &mut self,
        plan: VmPhrasePlan,
        lb: &LetBang,
        input: &str,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        let rhs_entry = MemoryName::new(&plan.module, &lb.rhs_binding);
        let val_entry = MemoryName::new(&plan.module, &lb.val_binding);
        let binder_entries: Vec<MemoryName> = lb
            .binders
            .iter()
            .map(|name| MemoryName::new(&plan.module, name))
            .collect();
        let mut lower_entries = Vec::with_capacity(1 + binder_entries.len());
        lower_entries.push(rhs_entry.clone());
        lower_entries.extend(binder_entries.iter().cloned());
        let mut lowered = match lower::lower(&plan.compilation, &lower_entries, false) {
            Ok(lowered) => lowered,
            Err(err) => {
                self.session.rollback_last();
                return error(format!("VM lowering failed: {err}"));
            }
        };
        accelerate_list_range(&mut lowered.program);
        self.sync_debug_sources();
        let started = self.host.start_let_bang(StartLetBang {
            program: &lowered.program,
            module: plan.module.clone(),
            rhs_entry: &rhs_entry,
            val_entry,
            binders: binder_entries,
            root: lowered.root.as_ref(),
            await_task: plan.is_task,
            limits: self.print_options.limits,
        });
        if let Err(outcome) = started {
            return self.finish_let_bang_outcome(outcome, plan.err_type);
        }
        self.paused_phrase = Some(PausedPhrase {
            input: input.to_owned(),
            type_ctx: plan.type_ctx,
            kind: PausedKind::LetBang {
                module: plan.module,
                err_type: plan.err_type,
                phrase_names: plan.phrase_names,
                phrase_iface: plan.phrase_iface,
                binders: plan.let_bang_binders,
            },
        });
        self.drive_active_phrase(interrupt)
    }

    pub(super) fn drive_active_phrase(&mut self, interrupt: &AtomicBool) -> EngineResponse {
        match self
            .host
            .run_active_until_stop(DEFAULT_DEBUG_SLICE, interrupt)
        {
            ReplHostStep::Stopped(stop) => EngineResponse::Output {
                stdout: stop.stdout,
                result: Some(stop.report),
            },
            ReplHostStep::Value { value, stdout } => {
                self.finish_paused(PrintableEvalOutcome::Value { value, stdout })
            }
            ReplHostStep::LetBang { stdout, .. } => {
                self.finish_paused(PrintableEvalOutcome::Other(EvalOutcome::Declaration {
                    stdout,
                }))
            }
            ReplHostStep::Outcome(outcome) => {
                self.finish_paused(PrintableEvalOutcome::Other(outcome))
            }
            ReplHostStep::NoActivePhrase => error("no phrase is paused"),
            ReplHostStep::Yielded { .. } => {
                unreachable!("run_active_until_stop never returns Yielded")
            }
        }
    }

    fn finish_paused(&mut self, outcome: PrintableEvalOutcome) -> EngineResponse {
        let Some(paused) = self.paused_phrase.take() else {
            return error("no phrase is paused");
        };
        match paused.kind {
            PausedKind::Expression {
                display_ty,
                err_type,
            } => {
                let response =
                    self.finish_printable_outcome(outcome, display_ty.as_ref(), err_type);
                if matches!(response, EngineResponse::Output { .. }) {
                    self.record_vm_committed(SessionPhraseKind::Expression, &paused.input);
                }
                response
            }
            PausedKind::Declarations {
                module,
                decl_kind,
                phrase_names,
                phrase_iface,
            } => {
                let eval_outcome = match outcome {
                    PrintableEvalOutcome::Other(other) => other,
                    PrintableEvalOutcome::Value { stdout, .. } => {
                        EvalOutcome::Declaration { stdout }
                    }
                };
                let response = self.finish_declaration_outcome(eval_outcome);
                if matches!(response, EngineResponse::Output { .. }) {
                    self.register_repl_exports(&module, &phrase_names, &phrase_iface);
                    self.compare_history.record_decl(module, paused.input.clone());
                    self.record_vm_committed(decl_kind, &paused.input);
                }
                response
            }
            PausedKind::LetBang {
                module,
                err_type,
                phrase_names,
                phrase_iface,
                binders,
            } => {
                let eval_outcome = match outcome {
                    PrintableEvalOutcome::Other(other) => other,
                    PrintableEvalOutcome::Value { stdout, .. } => {
                        EvalOutcome::Declaration { stdout }
                    }
                };
                let response = self.finish_let_bang_outcome(eval_outcome, err_type);
                if matches!(response, EngineResponse::Output { .. }) {
                    self.register_repl_exports(&module, &phrase_names, &phrase_iface);
                    self.project_state
                        .let_bang_sources
                        .insert(module.clone(), paused.input.clone());
                    self.record_vm_let_bang(module, &paused.input, &paused.type_ctx, binders);
                }
                response
            }
        }
    }

    /// `:abort`: the phrase ends, its scopes finalized once.
    pub(super) fn abort_paused_phrase(&mut self) -> EngineResponse {
        if self.paused_phrase.take().is_none() {
            return error("no phrase is paused");
        }
        let outcome = self.host.abandon();
        self.session.rollback_last();
        map_vm_outcome(outcome)
    }

    /// A phrase at a stop, given the selected frame's values as read-only
    /// parameters of a function the VM applies to copies of them.
    pub(super) fn eval_in_frame(
        &mut self,
        input: &str,
        interrupt: Arc<AtomicBool>,
    ) -> EngineResponse {
        self.last_diagnostics.clear();
        // The types a frame shows may name a type out of scope at the prompt,
        // such as a loaded module's: then the phrase checks with inferred ones.
        let (prefix, suffix, names) = match self.host.debug_frame_wrapper(true) {
            Ok(triple) => triple,
            Err(message) => return error(message),
        };
        let checked = match self.session.check_frame_expression(&prefix, input, &suffix) {
            Ok(checked) => checked,
            Err(diagnostics) => {
                let (plain_prefix, plain_suffix, _) = match self.host.debug_frame_wrapper(false) {
                    Ok(triple) => triple,
                    Err(message) => return error(message),
                };
                if plain_prefix != prefix || plain_suffix != suffix {
                    match self
                        .session
                        .check_frame_expression(&plain_prefix, input, &plain_suffix)
                    {
                        Ok(checked) => checked,
                        Err(_) => {
                            self.last_diagnostics =
                                super::engine::extract_structured_diags(&diagnostics);
                            return error(self.render_diagnostics(&diagnostics));
                        }
                    }
                } else {
                    self.last_diagnostics = super::engine::extract_structured_diags(&diagnostics);
                    return error(self.render_diagnostics(&diagnostics));
                }
            }
        };
        let entry = MemoryName::new(&checked.module, "it");
        let lowered = match lower::lower(&checked.compilation, slice::from_ref(&entry), false) {
            Ok(lowered) => lowered,
            Err(err) => return error(format!("VM lowering failed: {err}")),
        };
        let result_ty = checked.value_type.and_then(result_type);
        let type_ctx = self
            .paused_phrase
            .as_ref()
            .map_or_default(|p| p.type_ctx.clone());
        let outcome = self.host.eval_in_active_frame(
            &FrameEvalRequest {
                program: &lowered.program,
                entry: &entry,
                names: &names,
                value_type: result_ty.as_ref(),
                type_ctx: &type_ctx,
                limits: &self.print_options.limits,
            },
            Some(interrupt),
        );
        match outcome {
            PrintableEvalOutcome::Value { value, stdout } => EngineResponse::Output {
                stdout,
                result: Some(format_repl_value(
                    &value,
                    result_ty.as_ref(),
                    &self.print_options,
                    self.max_value_bytes_val(),
                )),
            },
            PrintableEvalOutcome::Other(outcome) => map_vm_outcome(outcome),
        }
    }
}

/// What a function type returns, under its quantifiers and bounds.
fn result_type(ty: Type) -> Option<Type> {
    match ty {
        Type::Fun { result, .. } => Some(*result),
        Type::Forall { body, .. } | Type::Bounded { ty: body, .. } => result_type(*body),
        _ => None,
    }
}
