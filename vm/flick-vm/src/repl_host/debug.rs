//! Shared REPL debugger state, breakpoint management, stop reporting, frame
//! navigation, and in-frame evaluation on [`ReplHost`].

use std::collections::BTreeMap;
use std::mem;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::{MemorySpan, Name, Program};
use flick_core::repl::debug_command::{BreakTarget, DebugCommand, Resume};
use flick_core::repl::{PrintLimits, TypePrintContext};
use flick_core::types::Type;

use crate::debug::repl::{ReplBreakpoints, arm};
use crate::debug::report::{self, Place};
use crate::debug::{BreakpointSpec, DebugFrame, DebugSnapshot, MachineStep, StepMode, StopReason};
use crate::session::{EvalOutcome, PrintableEvalOutcome, VmSession};

use super::ReplHost;

const NOT_PAUSED: &str = "no phrase is paused";

/// Source mapping for a generated phrase module back to its original phrase
/// input file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugSourceInput {
    /// Source file id of the original REPL phrase input (`<repl:N>`).
    pub file: u32,
    /// Copied spans as `(module_offset, input_offset, length)`.
    pub runs: Vec<(u32, u32, u32)>,
}

/// Source file metadata supplied to [`ReplHost::set_debug_sources`] for line
/// stepping and span-to-place resolution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebugSourceInfo {
    /// Compiler source file id.
    pub file: u32,
    /// Display path (such as `<repl:1>` or `src/Main.fl`).
    pub path: String,
    /// Ascending byte offsets where each line starts.
    pub starts: Vec<u32>,
    /// Optional phrase-module input mapping back to `<repl:N>`.
    pub input: Option<DebugSourceInput>,
}

/// Formatted report returned when a cooperative phrase pauses at a debugger stop.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StopReport {
    /// Multi-line stop report rendered via [`crate::debug::report::stop_report`].
    pub report: String,
    /// Prompt location (`Module.fn:42`) for the stopped top frame.
    pub location: Option<String>,
    /// The step of a machine that the stop is at.
    pub step: Option<Box<MachineStep>>,
    /// Incremental stdout emitted by the phrase since the previous stop.
    pub stdout: String,
}

/// Outcome of executing a [`DebugCommand`] on [`ReplHost`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DebugCommandReply {
    /// Command produced formatted output text (`:break`, `:breaks`, `:delete`,
    /// `:stack`, `:frame`, `:locals`).
    Output(String),
    /// Resumed execution (`:continue`, `:step`, `:next`, `:finish`).
    ///
    /// The active evaluation is already armed with the requested [`StepMode`];
    /// cooperative callers now drive [`ReplHost::step_phrase`] and synchronous
    /// callers drive [`ReplHost::run_active_until_stop`].
    Resume,
    /// Requested `:abort` of the paused phrase.
    Abort,
    /// Command failed with a user-facing error message.
    Error(String),
}

/// Inputs for evaluating a compiled expression in the currently selected
/// paused frame via [`ReplHost::eval_in_active_frame`].
pub struct FrameEvalRequest<'a> {
    pub program: &'a Program,
    pub entry: &'a Name,
    pub names: &'a [String],
    pub value_type: Option<&'a Type>,
    pub type_ctx: &'a TypePrintContext,
    pub limits: &'a PrintLimits,
}

/// Breakpoints, source map, and paused-phrase cursor owned by [`ReplHost`].
#[derive(Debug, Default)]
pub struct ReplHostDebugger {
    breakpoints: ReplBreakpoints,
    sources: BTreeMap<u32, DebugSourceInfo>,
    frame: usize,
    printed: usize,
    location: Option<String>,
    finish_ty: Option<String>,
}

impl ReplHostDebugger {
    /// Resets per-phrase paused state before starting a new cooperative phrase.
    pub(super) fn begin_phrase(&mut self) {
        self.clear_phrase();
    }

    /// Clears paused-phrase state without touching registered breakpoints or
    /// source tables.
    pub(super) fn clear_phrase(&mut self) {
        self.frame = 0;
        self.printed = 0;
        self.location = None;
        self.finish_ty = None;
    }

    /// Clears all breakpoints, sources, and paused state (used on image load),
    /// returning the number of dropped breakpoints.
    pub(super) fn clear_all(&mut self) -> usize {
        let prev = mem::take(self);
        prev.breakpoints.into_count()
    }

    /// Drains stdout bytes already emitted at earlier stops and clears paused
    /// phrase state.
    pub(super) fn finish_stdout(&mut self, stdout: &mut String) {
        let printed = mem::take(&mut self.printed);
        stdout.drain(..printed.min(stdout.len()));
        self.frame = 0;
        self.location = None;
        self.finish_ty = None;
    }

    /// Drains stdout bytes already emitted at earlier stops from `outcome` and
    /// clears paused phrase state.
    pub(super) fn finish_outcome(&mut self, outcome: &mut EvalOutcome) {
        let printed = mem::take(&mut self.printed);
        drop_shown(outcome, printed);
        self.frame = 0;
        self.location = None;
        self.finish_ty = None;
    }

    /// Records a debugger stop and builds its formatted [`StopReport`].
    pub(crate) fn record_stop(
        &mut self,
        stop: &StopReason,
        snapshot: &DebugSnapshot,
        stdout: &str,
    ) -> StopReport {
        self.frame = 0;
        let shown = stdout.get(self.printed..).unwrap_or_default().to_owned();
        self.printed = stdout.len();
        let top = snapshot.frames.first();
        let place = top.and_then(|frame| self.place(frame));
        self.location = top.map(|frame| report::location(frame, place.as_ref()));
        let number = match stop {
            StopReason::Breakpoint(vm) | StopReason::Machine { breakpoint: vm, .. } => {
                self.breakpoints.number(*vm)
            }
            StopReason::Step | StopReason::Failure { .. } => 0,
        };
        let finish_ty = self.finish_ty.take();
        let place = |span| self.place_of(span);
        let text = report::stop_report(stop, number, snapshot, place, finish_ty.as_deref());
        StopReport {
            report: text,
            location: self.location.clone(),
            step: match stop {
                StopReason::Machine { step, .. } => Some(step.clone()),
                _ => None,
            },
            stdout: shown,
        }
    }

    /// Sets the breakpoint `spec` that `target` resolves to.
    pub(crate) fn add(
        &mut self,
        session: &mut VmSession,
        target: BreakTarget,
        spec: Result<Option<BreakpointSpec>, String>,
    ) -> Result<String, String> {
        self.breakpoints.add(session, target, spec?)
    }

    pub(crate) fn delete(&mut self, session: &mut VmSession, id: u32) -> Result<String, String> {
        self.breakpoints.delete(session, id)
    }

    /// Leaves the stop, whose innermost frame `top` reads, and returns the
    /// mode in which the evaluation goes on.
    pub(crate) fn leave(
        &mut self,
        resume: Resume,
        top: impl FnOnce() -> Option<DebugSnapshot>,
    ) -> StepMode {
        let mode = match resume {
            Resume::Continue => StepMode::Continue,
            Resume::Step => StepMode::Into,
            Resume::Next => StepMode::Over,
            Resume::Finish => StepMode::Out,
        };
        self.finish_ty = (mode == StepMode::Out)
            .then(top)
            .flatten()
            .and_then(|snapshot| snapshot.frames.into_iter().find(|f| !f.helper)?.result);
        mode
    }

    /// What `:stack`, `:frame` or `:locals` prints of the paused `snapshot`.
    pub(crate) fn view(
        &mut self,
        command: &DebugCommand,
        snapshot: &DebugSnapshot,
    ) -> Result<String, String> {
        let frame = |index: usize| (snapshot.frames.get(index)).ok_or(format!("no frame {index}"));
        match command {
            DebugCommand::Stack { handlers } => {
                let place = |frame: &DebugFrame| self.place(frame);
                Ok(report::stack(snapshot, self.frame, *handlers, place))
            }
            DebugCommand::Frame(index) => {
                let shown = frame(*index)?;
                self.frame = *index;
                Ok(report::frame_report(
                    *index,
                    shown,
                    self.place(shown).as_ref(),
                ))
            }
            _ => frame(self.frame).map(report::locals),
        }
    }

    pub(crate) fn set_sources(
        &mut self,
        session: &mut VmSession,
        sources: impl IntoIterator<Item = DebugSourceInfo>,
    ) {
        for source in sources {
            session.set_source_lines(source.file, source.starts.clone());
            self.sources.insert(source.file, source);
        }
    }

    fn place(&self, frame: &DebugFrame) -> Option<Place> {
        self.place_of(frame.span?)
    }

    fn place_of(&self, span: MemorySpan) -> Option<Place> {
        let source = self.sources.get(&span.file)?;
        let Some(input) = &source.input else {
            return report::shown_place(source.path.clone(), line_of(&source.starts, span.start));
        };
        let phrase = self.sources.get(&input.file)?;
        let run = input.runs.iter().find(|&&(at, _, len)| {
            span.start >= at
                && (span.start < at + len || (span.start == span.end && span.start == at + len))
        });
        // A generated line, which no run covers, shows as the phrase's second.
        let line = run.map_or(1, |&(at, from, _)| {
            line_of(&phrase.starts, from + span.start - at)
        });
        report::shown_place(phrase.path.clone(), line)
    }
}

/// What the control of an attached program needs besides.
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
impl ReplHostDebugger {
    pub(crate) fn breakpoints(&self) -> &ReplBreakpoints {
        &self.breakpoints
    }

    /// Ends every breakpoint, in `session` too.
    pub(crate) fn clear(&mut self, session: &mut VmSession) {
        for breakpoint in self.breakpoints.take() {
            if let Some(id) = breakpoint.vm {
                session.remove_breakpoint(id);
            } else {
                session.set_break_on_failure(false);
            }
        }
        self.clear_phrase();
    }

    /// The selected frame, innermost first.
    pub(crate) const fn frame(&self) -> usize {
        self.frame
    }

    /// Where the last stop was.
    pub(crate) fn location(&self) -> Option<&str> {
        self.location.as_deref()
    }
}

trait BreakpointCountExt {
    fn into_count(self) -> usize;
}

impl BreakpointCountExt for ReplBreakpoints {
    fn into_count(mut self) -> usize {
        self.take().len()
    }
}

/// Resolves a pre-qualified [`BreakTarget`] (where function names are already
/// `Module.name` and no source files are loaded, as in the browser REPL).
pub fn resolve_qualified_break_target(
    target: &BreakTarget,
) -> Result<Option<BreakpointSpec>, String> {
    match target {
        BreakTarget::Error => Ok(None),
        BreakTarget::Function(name) => {
            let (module, function) = name.rsplit_once('.').unwrap_or(("", name));
            Ok(Some(BreakpointSpec::Function(Name::new(module, function))))
        }
        BreakTarget::Operation { effect, op } => Ok(Some(BreakpointSpec::Operation {
            effect: effect.clone(),
            op: op.clone(),
        })),
        BreakTarget::Line { file, .. } => Err(format!("no loaded module was read from `{file}`")),
        BreakTarget::Machine { module, refused } => Ok(Some(BreakpointSpec::Machine {
            module: module.clone(),
            refused: *refused,
        })),
    }
}

impl ReplHost {
    /// Registers source files for line stepping and frame location formatting.
    pub fn set_debug_sources(&mut self, sources: impl IntoIterator<Item = DebugSourceInfo>) {
        self.debugger.set_sources(&mut self.session, sources);
    }

    /// Returns `true` when any breakpoint or break-on-failure is armed.
    #[must_use]
    pub fn debugging(&self) -> bool {
        !self.session.breakpoints().is_empty() || self.session.break_on_failure()
    }

    /// Returns `true` when a cooperative phrase is currently paused at a stop.
    #[must_use]
    pub fn is_paused(&self) -> bool {
        self.session.active_stop().is_some()
    }

    /// Returns the `Module.fn:42` prompt location while a phrase is paused.
    #[must_use]
    pub fn debug_location(&self) -> Option<&str> {
        self.debugger.location.as_deref()
    }

    /// Returns the currently selected stack frame index (innermost first).
    #[must_use]
    pub const fn selected_frame(&self) -> usize {
        self.debugger.frame
    }

    /// Executes a parsed REPL [`DebugCommand`], using `resolve_target` to map
    /// `:break` targets to VM [`BreakpointSpec`]s.
    pub fn debug_command(
        &mut self,
        command: DebugCommand,
        resolve_target: impl FnOnce(
            &mut VmSession,
            &BreakTarget,
        ) -> Result<Option<BreakpointSpec>, String>,
    ) -> DebugCommandReply {
        let paused = self.is_paused();
        match command {
            DebugCommand::Pause => DebugCommandReply::Error(
                "`:pause` stops a program that `flick repl --attach` controls".to_owned(),
            ),
            DebugCommand::Resume(_) | DebugCommand::Abort if !paused => {
                DebugCommandReply::Error(NOT_PAUSED.to_owned())
            }
            DebugCommand::Resume(resume) => {
                self.arm_resume(resume);
                DebugCommandReply::Resume
            }
            DebugCommand::Abort => DebugCommandReply::Abort,
            DebugCommand::Break(target) => {
                let spec = resolve_target(&mut self.session, &target);
                reply_from_result(self.debugger.add(&mut self.session, target, spec))
            }
            DebugCommand::Breaks => DebugCommandReply::Output(self.debugger.breakpoints.list()),
            DebugCommand::Delete(id) => {
                reply_from_result(self.debugger.delete(&mut self.session, id))
            }
            DebugCommand::Stack { .. } | DebugCommand::Frame(_) | DebugCommand::Locals => {
                let snapshot = self.session.active_debug_snapshot(self.debugger.frame);
                reply_from_result(
                    snapshot
                        .ok_or_else(|| NOT_PAUSED.to_owned())
                        .and_then(|snapshot| self.debugger.view(&command, &snapshot)),
                )
            }
        }
    }

    /// Arms the paused cooperative evaluation to resume with `resume`.
    pub fn arm_resume(&mut self, resume: Resume) {
        let session = &self.session;
        let mode = (self.debugger).leave(resume, || session.active_debug_snapshot(0));
        self.session.debug_active_eval(mode);
    }

    /// Formats `input` as a function taking the selected paused frame's locals,
    /// returning `(source, local_names)`.
    pub fn debug_frame_function(
        &self,
        input: &str,
        annotate: bool,
    ) -> Result<(String, Vec<String>), String> {
        let (prefix, suffix, names) = self.debug_frame_wrapper(annotate)?;
        Ok((format!("{prefix}{input}{suffix}"), names))
    }

    /// Returns `(prefix, suffix, local_names)` for wrapping an expression in a
    /// function taking the selected paused frame's locals.
    pub fn debug_frame_wrapper(
        &self,
        annotate: bool,
    ) -> Result<(String, String, Vec<String>), String> {
        let snapshot = self
            .session
            .active_debug_snapshot(self.debugger.frame)
            .ok_or_else(|| NOT_PAUSED.to_owned())?;
        let frame = snapshot
            .frames
            .get(self.debugger.frame)
            .ok_or_else(|| "no frame is selected".to_owned())?;
        Ok(report::frame_wrapper(frame, annotate))
    }

    /// Evaluates a compiled frame function against copies of the selected
    /// paused frame's local values.
    pub fn eval_in_active_frame(
        &mut self,
        req: &FrameEvalRequest<'_>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> PrintableEvalOutcome {
        self.session.eval_in_active_frame(
            req.program,
            req.entry,
            self.debugger.frame,
            req.names,
            req.value_type,
            req.type_ctx,
            req.limits,
            interrupt,
        )
    }

    /// Takes the REPL breakpoints with their VM ids cleared so they can be
    /// carried across a full reload and re-armed with [`Self::rearm_breakpoints`].
    pub fn take_carried_breakpoints(&mut self) -> ReplBreakpoints {
        mem::take(&mut self.debugger.breakpoints).carried()
    }

    /// Installs carried breakpoints into this host before calling
    /// [`Self::rearm_breakpoints`].
    pub fn set_breakpoints(&mut self, breakpoints: ReplBreakpoints) {
        self.debugger.breakpoints = breakpoints;
    }

    /// Re-arms every tracked breakpoint against reloaded code, returning
    /// notices for any breakpoints whose target no longer exists.
    pub fn rearm_breakpoints(
        &mut self,
        mut resolve_target: impl FnMut(
            &mut VmSession,
            &BreakTarget,
        ) -> Result<Option<BreakpointSpec>, String>,
    ) -> Vec<String> {
        if self.debugger.breakpoints.is_empty() {
            return Vec::new();
        }
        let mut dropped = Vec::new();
        for mut breakpoint in self.debugger.breakpoints.take() {
            if let Some(vm) = breakpoint.vm {
                self.session.remove_breakpoint(vm);
            }
            let armed = resolve_target(&mut self.session, &breakpoint.target)
                .and_then(|spec| arm(&mut self.session, &breakpoint.target, spec));
            match armed {
                Ok((vm, label)) => {
                    breakpoint.vm = vm;
                    breakpoint.label = label;
                    self.debugger.breakpoints.restore(breakpoint);
                }
                Err(why) => dropped.push(format!(
                    "dropped breakpoint {} {}: {why}",
                    breakpoint.id, breakpoint.label
                )),
            }
        }
        dropped
    }
}

fn reply_from_result(result: Result<String, String>) -> DebugCommandReply {
    match result {
        Ok(text) => DebugCommandReply::Output(text),
        Err(msg) => DebugCommandReply::Error(msg),
    }
}

/// The 0-based line of `starts` that holds byte `offset`.
fn line_of(starts: &[u32], offset: u32) -> u32 {
    let line = starts
        .partition_point(|&start| start <= offset)
        .saturating_sub(1);
    u32::try_from(line).unwrap_or(u32::MAX)
}

/// Drops stdout bytes already shown at earlier debugger stops from `outcome`.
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
