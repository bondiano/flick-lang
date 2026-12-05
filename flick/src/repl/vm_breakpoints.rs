//! The REPL's breakpoints and debugger commands on the VM engine: its side
//! of `flick_vm::debug`. While any breakpoint is set, an expression phrase
//! runs as the session's cooperative evaluation, which a stop pauses until
//! a command lets it go on (`vm_debug_stops.rs`).

use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::TypePrintContext;
use flick_core::types::Type;
use flick_vm::debug::repl::{ReplBreakpoints, arm};
use flick_vm::debug::{BreakpointSpec, StepMode};

use super::debug_command::{BreakTarget, DebugCommand, Resume};
use super::engine::{EngineResponse, ReloadOutcome};
use super::vm_engine::VmReplEngine;

/// The REPL's breakpoints and the phrase a stop paused.
#[derive(Default)]
pub(super) struct ReplDebugger {
    pub(super) breakpoints: ReplBreakpoints,
    pub(super) paused: Option<Paused>,
    /// The frame `:frame` selected, innermost first.
    pub(super) frame: usize,
}

impl ReplDebugger {
    /// The breakpoints, without a paused phrase or VM ids, for a new session.
    pub(super) fn carried(self) -> Self {
        Self {
            breakpoints: self.breakpoints.carried(),
            ..Self::default()
        }
    }
}

/// What finishing a paused phrase needs.
pub(super) struct Paused {
    pub(super) input: String,
    pub(super) show_entry: Option<MemoryName>,
    pub(super) display_ty: Option<Type>,
    pub(super) err_type: Option<Type>,
    pub(super) type_ctx: TypePrintContext,
    /// Program output already shown at stops.
    pub(super) printed: usize,
    /// `Module.fn:42`, for the prompt.
    pub(super) location: Option<String>,
}

pub(super) fn error(message: impl Into<String>) -> EngineResponse {
    EngineResponse::Error {
        stdout: String::new(),
        message: message.into(),
    }
}

pub(super) fn output(result: String) -> EngineResponse {
    EngineResponse::Output {
        stdout: String::new(),
        result: Some(result),
    }
}

/// What a command that changes the session answers while a phrase is
/// paused: the paused evaluation holds the session's globals.
pub(super) const PAUSED: &str = "a phrase is paused: `:continue` or `:abort` it first";

fn answer(result: Result<String, String>) -> EngineResponse {
    result.map_or_else(error, output)
}

impl VmReplEngine {
    /// Whether phrases run where breakpoints can stop them.
    pub(super) fn debugging(&self) -> bool {
        !self.vm.breakpoints().is_empty() || self.vm.break_on_failure()
    }

    /// The refusal of a command that changes the session, while paused.
    pub(super) fn refuse_while_paused(&self) -> Option<EngineResponse> {
        self.debugger.paused.is_some().then(|| error(PAUSED))
    }

    /// Forgets the breakpoints for a session an image replaced, whose
    /// functions are not the ones they named. Returns the notice, if any.
    pub(super) fn drop_breakpoints(&mut self) -> Option<String> {
        let count = self.debugger.breakpoints.take().len();
        self.debugger = ReplDebugger::default();
        (count > 0)
            .then(|| format!("dropped {count} breakpoint(s): the image starts a new session"))
    }

    pub(super) fn debug_prompt(&self) -> Option<String> {
        self.debugger.paused.as_ref()?.location.clone()
    }

    pub(super) fn debug_command(
        &mut self,
        command: DebugCommand,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        match command {
            DebugCommand::Break(target) => {
                let added = (self.resolve_target(&target))
                    .and_then(|spec| self.debugger.breakpoints.add(&mut self.vm, target, spec));
                answer(added)
            }
            DebugCommand::Breaks => output(self.debugger.breakpoints.list()),
            DebugCommand::Delete(id) => answer(self.debugger.breakpoints.delete(&mut self.vm, id)),
            DebugCommand::Resume(resume) => {
                let mode = match resume {
                    Resume::Continue => StepMode::Continue,
                    Resume::Step => StepMode::Into,
                    Resume::Next => StepMode::Over,
                    Resume::Finish => StepMode::Out,
                };
                self.resume_phrase(mode, interrupt)
            }
            DebugCommand::Stack { handlers } => self.show_stack(handlers),
            DebugCommand::Frame(frame) => self.select_frame(frame),
            DebugCommand::Locals => self.show_locals(),
            DebugCommand::Abort => self.abort_phrase(),
        }
    }

    /// The breakpoint `target` names in the session, `None` for `:break
    /// error`.
    fn resolve_target(&mut self, target: &BreakTarget) -> Result<Option<BreakpointSpec>, String> {
        Ok(Some(match target {
            BreakTarget::Error => return Ok(None),
            BreakTarget::Function(name) => {
                let (module, function) = match name.rsplit_once('.') {
                    Some((module, function)) => (module.to_owned(), function),
                    None => (
                        (self.session.value_module(name))
                            .ok_or_else(|| format!("no function `{name}` in scope"))?,
                        name.as_str(),
                    ),
                };
                BreakpointSpec::Function(MemoryName::new(&module, function))
            }
            BreakTarget::Line { file, line } => {
                let (module, id, starts) = (self.session.loaded_source(file))
                    .ok_or_else(|| format!("no loaded module was read from `{file}`"))?;
                self.vm.set_source_lines(id, starts);
                BreakpointSpec::Line {
                    module,
                    file: id,
                    line: *line,
                }
            }
            BreakTarget::Operation { effect, op } => BreakpointSpec::Operation {
                effect: effect.clone(),
                op: op.clone(),
            },
        }))
    }

    /// Sets the breakpoints again in reloaded code, naming those whose
    /// function or line no longer exists.
    pub(super) fn rearm_after_reload(&mut self, outcome: ReloadOutcome) -> ReloadOutcome {
        if self.debugger.breakpoints.is_empty()
            || !matches!(
                outcome,
                ReloadOutcome::HotSwapped { .. } | ReloadOutcome::FullReloaded { .. }
            )
        {
            return outcome;
        }
        let mut dropped = Vec::new();
        for mut breakpoint in self.debugger.breakpoints.take() {
            if let Some(vm) = breakpoint.vm {
                self.vm.remove_breakpoint(vm);
            }
            let armed = (self.resolve_target(&breakpoint.target))
                .and_then(|spec| arm(&mut self.vm, &breakpoint.target, spec));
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
        match outcome {
            ReloadOutcome::HotSwapped { mut summary } => {
                for line in dropped {
                    summary.push('\n');
                    summary.push_str(&line);
                }
                ReloadOutcome::HotSwapped { summary }
            }
            ReloadOutcome::FullReloaded {
                summary,
                mut notices,
            } => {
                notices.extend(dropped);
                ReloadOutcome::FullReloaded { summary, notices }
            }
            other => other,
        }
    }
}
