//! Debugger entry points over the live session: breakpoints, stepping and
//! snapshots of a paused evaluation on any tier.

use std::collections::BTreeSet;
use std::sync::Arc;

use flick_core::ir::memory::{DebugFunctionKind, Name, Program};

use crate::debug::{
    Armed, Breakpoint, BreakpointId, BreakpointSpec, DebugRun, Decider, SourceLines, StepMode,
    StopReason,
};

use super::step::ActiveEval;
use super::stepper::SuspendedTask;
use super::{
    DebugSnapshot, EvalOutcome, ExecutionTier, HotSwapError, StepEvalOutcome, StepTaskId, VmSession,
};

/// The breakpoints and failure mode of a session, which every debugged
/// evaluation stops on.
#[derive(Debug, Default)]
pub(crate) struct Debugger {
    breakpoints: Vec<Breakpoint>,
    next_id: BreakpointId,
    break_on_failure: bool,
    lines: Arc<SourceLines>,
}

/// Where a debugged evaluation is after [`VmSession::debug_step`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DebugOutcome {
    /// Paused before an instruction, or on a raised failure.
    Stopped(StopReason),
    /// The step budget ran out first; it can be inspected and continued.
    Running,
    Finished(EvalOutcome),
}

impl Debugger {
    pub(super) fn is_armed(&self) -> bool {
        !self.breakpoints.is_empty() || self.break_on_failure
    }

    /// The line of `file` that contains byte `offset`, 1-based.
    fn line_of(starts: &[u32], offset: u32) -> u32 {
        u32::try_from(starts.partition_point(|&start| start <= offset)).unwrap_or(u32::MAX)
    }

    /// The bytes of line `line` (1-based) of a file with line `starts`.
    fn line_range(starts: &[u32], line: u32) -> Option<(u32, u32)> {
        let index = usize::try_from(line.checked_sub(1)?).ok()?;
        let start = *starts.get(index)?;
        Some((start, starts.get(index + 1).copied().unwrap_or(u32::MAX)))
    }

    /// The first line at or after `line` with code of `module` to stop on.
    fn resolve_line(
        &self,
        program: &Program,
        module: &str,
        file: u32,
        line: u32,
    ) -> Result<u32, String> {
        let starts = self
            .lines
            .get(&file)
            .ok_or_else(|| format!("no source lines are known for file {file}"))?;
        let (start, _) =
            Self::line_range(starts, line).ok_or_else(|| format!("{module} has no line {line}"))?;
        let codes: BTreeSet<_> = module_codes(program, module).collect();
        program
            .op_spans
            .iter()
            .filter(|((code, _), span)| {
                span.file == file && span.start >= start && codes.contains(code)
            })
            .map(|(_, span)| span.start)
            .min()
            .map(|first| Self::line_of(starts, first))
            .ok_or_else(|| format!("{module} has no code at or after line {line}"))
    }

    fn arm(&self, program: &Program) -> Vec<Armed> {
        self.breakpoints
            .iter()
            .filter_map(|breakpoint| {
                let id = breakpoint.id;
                Some(match &breakpoint.spec {
                    BreakpointSpec::Function(name) => Armed::Function {
                        id,
                        codes: entry_codes(program, name).collect(),
                    },
                    BreakpointSpec::Line { module, file, .. } => {
                        let starts = self.lines.get(file)?;
                        let (start, end) = Self::line_range(starts, breakpoint.line?)?;
                        Armed::Line {
                            id,
                            codes: module_codes(program, module).collect(),
                            file: *file,
                            start,
                            end,
                        }
                    }
                    BreakpointSpec::Operation { effect, op } => Armed::Operation {
                        id,
                        effect: effect.clone(),
                        op: op.clone(),
                    },
                    BreakpointSpec::Machine { module, refused } => Armed::Machine {
                        id,
                        module: module.clone(),
                        decider: Decider::of(program, module).ok()?,
                        refused: *refused,
                    },
                })
            })
            .collect()
    }
}

/// The codes of the functions of `module`.
fn module_codes<'p>(program: &'p Program, module: &'p str) -> impl Iterator<Item = u32> + 'p {
    program
        .debug
        .functions
        .iter()
        .filter(move |(_, function)| function.name.module == module)
        .map(|(&code, _)| code)
}

/// The codes of the function global `name` binds.
fn entry_codes<'p>(program: &'p Program, name: &'p Name) -> impl Iterator<Item = u32> + 'p {
    program
        .debug
        .functions
        .iter()
        .filter(move |(_, function)| {
            function.kind == DebugFunctionKind::Entry && &function.name == name
        })
        .map(|(&code, _)| code)
}

impl VmSession {
    /// Tells the debugger where the lines of source `file` start (byte
    /// offsets, ascending), for line breakpoints and stepping by line.
    pub fn set_source_lines(&mut self, file: u32, line_starts: Vec<u32>) {
        Arc::make_mut(&mut self.debugger.lines).insert(file, line_starts.into());
    }

    /// Sets a breakpoint every debugged evaluation of this session stops on.
    ///
    /// # Errors
    /// A function breakpoint names no function of the loaded program, a line
    /// breakpoint's file has no code at or after the line, or the loaded
    /// program has no code that decides the steps of the machine.
    pub fn add_breakpoint(&mut self, spec: BreakpointSpec) -> Result<Breakpoint, String> {
        let program = self.program.program();
        let line = match &spec {
            BreakpointSpec::Function(name) => {
                if entry_codes(program, name).next().is_none() {
                    return Err(format!("no function `{}.{}`", name.module, name.name));
                }
                None
            }
            BreakpointSpec::Line { module, file, line } => {
                Some(self.debugger.resolve_line(program, module, *file, *line)?)
            }
            BreakpointSpec::Operation { .. } => None,
            BreakpointSpec::Machine { module, .. } => {
                Decider::of(program, module)?;
                None
            }
        };
        self.debugger.next_id += 1;
        let breakpoint = Breakpoint {
            id: self.debugger.next_id,
            spec,
            line,
        };
        self.debugger.breakpoints.push(breakpoint.clone());
        Ok(breakpoint)
    }

    /// Removes a breakpoint; `false` when there is none with `id`.
    pub fn remove_breakpoint(&mut self, id: BreakpointId) -> bool {
        let before = self.debugger.breakpoints.len();
        self.debugger.breakpoints.retain(|b| b.id != id);
        self.debugger.breakpoints.len() != before
    }

    #[must_use]
    pub fn breakpoints(&self) -> &[Breakpoint] {
        &self.debugger.breakpoints
    }

    /// Makes debugged evaluations stop on a raised typed error or defect.
    pub fn set_break_on_failure(&mut self, enabled: bool) {
        self.debugger.break_on_failure = enabled;
    }

    #[must_use]
    pub fn break_on_failure(&self) -> bool {
        self.debugger.break_on_failure
    }

    /// A debugger for a run continuing in `mode`, or `None` when it has
    /// nothing to stop on, so the run takes the loop without checks.
    pub(crate) fn debug_run_for(
        &self,
        run: Option<Box<DebugRun>>,
        mode: StepMode,
    ) -> Option<Box<DebugRun>> {
        let armed = self.debugger.arm(self.program.program());
        // A run paused at a stop stays attached for one more batch: the
        // instruction it stopped before has paid its step.
        let paused = run.as_deref().is_some_and(|run| run.stop().is_some());
        if armed.is_empty()
            && mode == StepMode::Continue
            && !self.debugger.break_on_failure
            && !paused
        {
            return None;
        }
        let mut run = run.unwrap_or_default();
        run.arm(
            armed,
            self.debugger.break_on_failure,
            Arc::clone(&self.debugger.lines),
        );
        run.resume(mode);
        Some(run)
    }

    /// Links a fresh debugger module and suspends evaluation of `entry` on
    /// `tier` before its first instruction. With native code it enters native
    /// regions where no breakpoint or step needs bytecode. Call
    /// [`Self::close_debug_eval`] even after completion.
    pub fn start_debug_eval(
        &mut self,
        incoming: &Program,
        entry: &Name,
        tier: ExecutionTier,
    ) -> Result<StepTaskId, HotSwapError> {
        if self.loaded_modules().contains(&entry.module) {
            return Err(HotSwapError::Vm(format!(
                "debugger module is already loaded: {}",
                entry.module
            )));
        }
        let result = self
            .load_stepped(incoming, entry)
            .and_then(|()| self.start_step_with(entry, tier, Vec::new(), true));
        if result.is_err() && self.loaded_modules().contains(&entry.module) {
            self.close_debug_eval(None, &entry.module)?;
        }
        result
    }

    /// Continues stepped task `id` in `mode` for up to `budget` steps,
    /// stopping on this session's breakpoints and failure mode.
    pub fn debug_step(
        &mut self,
        id: StepTaskId,
        mode: StepMode,
        budget: usize,
    ) -> Result<DebugOutcome, HotSwapError> {
        let mut task = self
            .step_tasks
            .remove(&id)
            .ok_or(HotSwapError::UnknownTask(id))?;
        if let Some(slot) = task.debug_slot() {
            *slot = self.debug_run_for(slot.take(), mode);
        }
        self.step_tasks.insert(id, task);
        match self.step_eval(id, budget)? {
            StepEvalOutcome::Finished(outcome) => Ok(DebugOutcome::Finished(outcome)),
            StepEvalOutcome::Running { .. } => {
                let stop = (self.step_tasks.get_mut(&id))
                    .and_then(SuspendedTask::debug_slot)
                    .and_then(|slot| slot.as_deref().and_then(DebugRun::stop).cloned());
                Ok(stop.map_or(DebugOutcome::Running, DebugOutcome::Stopped))
            }
        }
    }

    /// Makes the active cooperative evaluation continue in `mode` on its next
    /// [`Self::step`] or [`Self::step_repl_phrase`], stopping on this
    /// session's breakpoints and failure mode. `false` without one.
    pub fn debug_active_eval(&mut self, mode: StepMode) -> bool {
        let Some(ActiveEval::Reference(mut state)) = self.active_eval.take() else {
            return false;
        };
        state.debug = self.debug_run_for(state.debug.take(), mode);
        self.active_eval = Some(ActiveEval::Reference(state));
        true
    }

    /// The stop the active cooperative evaluation is paused on, if any.
    #[must_use]
    pub fn active_stop(&self) -> Option<&StopReason> {
        let Some(ActiveEval::Reference(state)) = self.active_eval.as_ref() else {
            return None;
        };
        state.debug.as_deref()?.stop()
    }

    /// Reads the selected frame of the active cooperative evaluation.
    #[must_use]
    pub fn active_debug_snapshot(&self, frame: usize) -> Option<DebugSnapshot> {
        let Some(ActiveEval::Reference(state)) = self.active_eval.as_ref() else {
            return None;
        };
        let limited = self.sandbox.limits.fuel.is_some();
        Some(state.debug_snapshot(&self.heap, self.program.program(), frame, limited))
    }

    /// Reads the selected frame of a paused evaluation without stepping it
    /// or owning its values.
    pub fn debug_snapshot(
        &self,
        id: StepTaskId,
        frame: usize,
    ) -> Result<DebugSnapshot, HotSwapError> {
        let program = self.program.program();
        let limited = self.sandbox.limits.fuel.is_some();
        match self.step_tasks.get(&id) {
            Some(SuspendedTask::Engine(task)) => {
                Ok(task.debug_snapshot(&self.heap, &program.debug, frame, limited))
            }
            Some(SuspendedTask::Reference(task)) => task
                .debug_snapshot(&self.heap, program, frame, limited)
                .ok_or_else(|| HotSwapError::Vm("the Reference task has finished".to_owned())),
            None => Err(HotSwapError::UnknownTask(id)),
        }
    }

    /// Drops a paused debugger evaluation, if any, and unlinks its temporary
    /// module. As with ordinary evaluation, already-performed effects persist.
    pub fn close_debug_eval(
        &mut self,
        id: Option<StepTaskId>,
        module: &str,
    ) -> Result<(), HotSwapError> {
        let cancelled = id.map_or(Ok(()), |id| self.cancel_step_eval(id));
        let unlinked = self
            .unload_module(module)
            .map_err(|error| HotSwapError::Vm(error.to_string()));
        cancelled.and(unlinked.map(|_| ()))
    }
}
