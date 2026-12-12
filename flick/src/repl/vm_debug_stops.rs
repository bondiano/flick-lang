//! CLI driver for a debugged phrase paused on [`flick_vm::repl_host::ReplHost`]
//! and in-frame expression evaluation.

use std::slice;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::SessionPhraseKind;
use flick_core::types::Type;
use flick_vm::repl_host::{
    DEFAULT_DEBUG_SLICE, DebugSourceInfo, DebugSourceInput, FrameEvalRequest, ReplHostStep,
    StartExpression,
};
use flick_vm::session::{EvalOutcome, PrintableEvalOutcome};

use super::engine::EngineResponse;
use super::output::{accelerate_list_range, format_repl_value, map_vm_outcome};
use super::vm_breakpoints::{PausedPhrase, error};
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
            display_ty: plan.display_ty,
            err_type: plan.err_type,
            type_ctx: plan.type_ctx,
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
        let response =
            self.finish_printable_outcome(outcome, paused.display_ty.as_ref(), paused.err_type);
        if matches!(response, EngineResponse::Output { .. }) {
            self.record_vm_committed(SessionPhraseKind::Expression, &paused.input);
        }
        response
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
        // The types a frame shows may name a type out of scope at the prompt,
        // such as a loaded module's: then the phrase checks with inferred ones.
        let (source, names) = match self.host.debug_frame_function(input, true) {
            Ok(pair) => pair,
            Err(message) => return error(message),
        };
        let checked = match self.session.check_view(&source, None) {
            Ok(checked) => checked,
            Err(diagnostics) => {
                let (plain, _) = match self.host.debug_frame_function(input, false) {
                    Ok(pair) => pair,
                    Err(message) => return error(message),
                };
                match self.session.check_view(&plain, None) {
                    Ok(checked) if plain != source => checked,
                    _ => return error(self.render_diagnostics(&diagnostics)),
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
