//! A phrase paused at a debugger stop: running it on, the stop report,
//! the stack and frames, and phrases evaluated in a frame.

use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::SessionPhraseKind;
use flick_core::types::Type;
use flick_vm::debug::report::{self, Place};
use flick_vm::debug::{DebugFrame, DebugSnapshot, StepMode, StopReason};
use flick_vm::session::{EvalOutcome, PrintableEvalOutcome, ReplStepOutcome};

use super::engine::EngineResponse;
use super::output::{accelerate_list_range, format_repl_value, map_vm_outcome};
use super::vm_breakpoints::{Paused, error, output};
use super::vm_engine::VmReplEngine;
use super::vm_engine_compare::VmPhrasePlan;
use crate::vm::lower;

/// Steps per slice of a debugged phrase, between interrupt checks.
const SLICE: u64 = 10_000;

/// Drops the output a stop already showed from an outcome's output.
fn drop_shown(outcome: &mut EvalOutcome, shown: usize) {
    let (EvalOutcome::Value { stdout, .. }
    | EvalOutcome::Declaration { stdout }
    | EvalOutcome::TypedError { stdout, .. }
    | EvalOutcome::UnhandledEffect { stdout, .. }
    | EvalOutcome::Interrupted { stdout }
    | EvalOutcome::CapabilityDenied { stdout, .. }
    | EvalOutcome::LimitExceeded { stdout, .. }
    | EvalOutcome::Fault { stdout, .. }) = outcome;
    stdout.drain(..shown.min(stdout.len()));
}

impl VmReplEngine {
    /// Runs an expression phrase as the cooperative evaluation a stop pauses.
    pub(super) fn eval_debugged(
        &mut self,
        plan: VmPhrasePlan,
        input: &str,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        let entry = MemoryName::new(&plan.module, "it");
        let show_entry = (plan.show_fn.as_deref()).map(|name| MemoryName::new(&plan.module, name));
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
        // Spans of every file read so far step by their lines.
        let lines: Vec<(u32, Vec<u32>)> = (self.session.debug_sources())
            .map(|source| (source.file, source.starts.to_vec()))
            .collect();
        for (file, starts) in lines {
            self.vm.set_source_lines(file, starts);
        }
        let started = self.vm.start_eval_repl_phrase(
            &lowered.program,
            &entry,
            show_entry.as_ref(),
            lowered.root.as_ref(),
            plan.is_task,
        );
        if let Err(outcome) = started {
            let outcome = PrintableEvalOutcome::Other(outcome);
            return self.finish_printable_outcome(outcome, plan.display_ty.as_ref(), plan.err_type);
        }
        self.debugger.frame = 0;
        self.debugger.paused = Some(Paused {
            input: input.to_owned(),
            show_entry,
            display_ty: plan.display_ty,
            err_type: plan.err_type,
            type_ctx: plan.type_ctx,
            printed: 0,
            location: None,
        });
        self.resume_phrase(StepMode::Continue, interrupt)
    }

    pub(super) fn resume_phrase(
        &mut self,
        mode: StepMode,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        let Some(paused) = self.debugger.paused.as_ref() else {
            return error("no phrase is paused");
        };
        let show_entry = paused.show_entry.clone();
        let display_ty = paused.display_ty.clone();
        let type_ctx = paused.type_ctx.clone();
        // What `:finish` prints the returned value as.
        let result_ty = (mode == StepMode::Out)
            .then(|| self.vm.active_debug_snapshot(0))
            .flatten()
            .and_then(|snapshot| {
                let frame = snapshot.frames.into_iter().find(|f| !f.helper)?;
                frame.result
            });
        self.vm.debug_active_eval(mode);
        let limits = self.print_options.limits;
        loop {
            if interrupt.load(Ordering::Acquire) {
                return self.abort_phrase();
            }
            let stepped = self.vm.step_repl_phrase_typed(
                SLICE,
                show_entry.as_ref(),
                display_ty.as_ref(),
                &type_ctx,
                &limits,
            );
            let outcome = match stepped {
                ReplStepOutcome::Yielded { .. } => match self.vm.active_stop().cloned() {
                    Some(stop) => return self.report_stop(&stop, result_ty.as_deref()),
                    None => continue,
                },
                ReplStepOutcome::Value { value, stdout } => {
                    PrintableEvalOutcome::Value { value, stdout }
                }
                ReplStepOutcome::LetBang { stdout, .. } => {
                    PrintableEvalOutcome::Other(EvalOutcome::Declaration { stdout })
                }
                ReplStepOutcome::Other(outcome) => PrintableEvalOutcome::Other(outcome),
            };
            return self.finish_paused(outcome);
        }
    }

    fn finish_paused(&mut self, mut outcome: PrintableEvalOutcome) -> EngineResponse {
        let paused = self.debugger.paused.take().expect("a paused phrase");
        match &mut outcome {
            PrintableEvalOutcome::Value { stdout, .. } => {
                stdout.drain(..paused.printed.min(stdout.len()));
            }
            PrintableEvalOutcome::Other(other) => drop_shown(other, paused.printed),
        }
        let response =
            self.finish_printable_outcome(outcome, paused.display_ty.as_ref(), paused.err_type);
        if matches!(response, EngineResponse::Output { .. }) {
            self.record_vm_committed(SessionPhraseKind::Expression, &paused.input);
        }
        response
    }

    /// `:abort`: the phrase ends, its scopes finalized once.
    pub(super) fn abort_phrase(&mut self) -> EngineResponse {
        let Some(paused) = self.debugger.paused.take() else {
            return error("no phrase is paused");
        };
        let mut outcome = self.vm.abandon();
        drop_shown(&mut outcome, paused.printed);
        self.session.rollback_last();
        map_vm_outcome(outcome)
    }

    /// `path:line` of a frame, from the session's sources.
    fn place(&self, frame: &DebugFrame) -> Option<Place> {
        let span = frame.span?;
        let (path, line) = self.session.resolve_span_location(span.file, span.start)?;
        report::shown_place(path, line)
    }

    fn report_stop(&mut self, stop: &StopReason, result_ty: Option<&str>) -> EngineResponse {
        let Some(snapshot) = self.vm.active_debug_snapshot(0) else {
            return error("the phrase is not paused");
        };
        self.debugger.frame = 0;
        let stdout = self.vm.active_stdout().unwrap_or_default().to_owned();
        let paused = self.debugger.paused.as_mut().expect("a paused phrase");
        let shown = stdout.get(paused.printed..).unwrap_or_default().to_owned();
        paused.printed = stdout.len();
        let place = snapshot.frames.first().and_then(|frame| self.place(frame));
        let location = (snapshot.frames.first()).map(|f| report::location(f, place.as_ref()));
        let breakpoint = match stop {
            StopReason::Breakpoint(vm) => self.debugger.breakpoints.number(*vm),
            _ => 0,
        };
        let text = report::stop_report(stop, breakpoint, &snapshot, place.as_ref(), result_ty);
        if let Some(paused) = self.debugger.paused.as_mut() {
            paused.location = location;
        }
        EngineResponse::Output {
            stdout: shown,
            result: Some(text),
        }
    }

    fn paused_snapshot(&self) -> Result<DebugSnapshot, EngineResponse> {
        if self.debugger.paused.is_none() {
            return Err(error("no phrase is paused"));
        }
        (self.vm.active_debug_snapshot(self.debugger.frame))
            .ok_or_else(|| error("the phrase is not paused"))
    }

    pub(super) fn show_stack(&self, with_handlers: bool) -> EngineResponse {
        let snapshot = match self.paused_snapshot() {
            Ok(snapshot) => snapshot,
            Err(response) => return response,
        };
        let place = |frame: &DebugFrame| self.place(frame);
        output(report::stack(
            &snapshot,
            self.debugger.frame,
            with_handlers,
            place,
        ))
    }

    pub(super) fn select_frame(&mut self, frame: usize) -> EngineResponse {
        let snapshot = match self.paused_snapshot() {
            Ok(snapshot) => snapshot,
            Err(response) => return response,
        };
        let Some(selected) = snapshot.frames.get(frame) else {
            return error(format!("no frame {frame}"));
        };
        self.debugger.frame = frame;
        output(report::frame_report(
            frame,
            selected,
            self.place(selected).as_ref(),
        ))
    }

    pub(super) fn show_locals(&self) -> EngineResponse {
        let snapshot = match self.paused_snapshot() {
            Ok(snapshot) => snapshot,
            Err(response) => return response,
        };
        let Some(frame) = snapshot.frames.get(self.debugger.frame) else {
            return error("no frame is selected");
        };
        output(report::locals(frame))
    }

    /// A phrase at a stop, given the selected frame's values as read-only
    /// parameters of a function the VM applies to copies of them.
    pub(super) fn eval_in_frame(
        &mut self,
        input: &str,
        interrupt: Arc<AtomicBool>,
    ) -> EngineResponse {
        let snapshot = match self.paused_snapshot() {
            Ok(snapshot) => snapshot,
            Err(response) => return response,
        };
        let Some(frame) = snapshot.frames.get(self.debugger.frame) else {
            return error("no frame is selected");
        };
        // The types a frame shows may name a type out of scope at the prompt,
        // such as a loaded module's: then the phrase checks with inferred ones.
        let (source, names) = report::frame_function(frame, input, true);
        let checked = match self.session.check_view(&source, None) {
            Ok(checked) => checked,
            Err(diagnostics) => {
                let (plain, _) = report::frame_function(frame, input, false);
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
        let type_ctx = (self.debugger.paused.as_ref()).map_or_default(|p| p.type_ctx.clone());
        let outcome = self.vm.eval_in_active_frame(
            &lowered.program,
            &entry,
            self.debugger.frame,
            &names,
            result_ty.as_ref(),
            &type_ctx,
            &self.print_options.limits,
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
