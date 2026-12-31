//! Debugger commands of an attached REPL, which control the running program:
//! a stop pauses all of it.

use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};
use std::{mem, thread};

use flick_vm::attach::{AttachDebugReply, AttachDebugRequest, AttachRunState, ERR_NO_CONTROL};

use super::client::CallError;
use super::engine::AttachReplEngine;
use crate::repl::config::format_duration;
use crate::repl::debug_command::{BreakTarget, DebugCommand, Resume};
use crate::repl::engine::EngineResponse;
use crate::repl::vm_breakpoints::output;

/// How often the client asks whether the program has stopped.
const STOP_POLL: Duration = Duration::from_millis(50);

/// What the REPL knows of the program it controls, which goes on between two
/// commands.
#[derive(Default)]
pub(super) struct Control {
    /// Where the program is paused, for the prompt.
    pub(super) location: Option<String>,
    /// The user has read the report of the stop.
    shown: bool,
}

impl AttachReplEngine {
    /// Runs a debugger command in the attached program. The first one takes
    /// control of it; one that lets the program run on waits for its next
    /// stop, until `interrupt`.
    pub(super) fn control_program(
        &mut self,
        command: DebugCommand,
        interrupt: &AtomicBool,
    ) -> EngineResponse {
        let mut lines = Vec::new();
        let message = match self.controlled(command, interrupt, &mut lines) {
            Ok(()) => return output(lines.join("\n")),
            Err(CallError::Closed(_)) => {
                self.control = None;
                "the program has ended".to_owned()
            }
            Err(CallError::Refused { code, message }) => {
                if code == Some(ERR_NO_CONTROL) {
                    self.control = None;
                }
                message
            }
            Err(CallError::Failed(message)) => message,
        };
        // What was done before it failed is said too.
        let stdout = lines.into_iter().map(|line| line + "\n").collect();
        EngineResponse::Error { stdout, message }
    }

    /// Adds what to print to `lines`.
    fn controlled(
        &mut self,
        command: DebugCommand,
        interrupt: &AtomicBool,
        lines: &mut Vec<String>,
    ) -> Result<(), CallError> {
        self.take_control(lines)?;
        let command = self.qualified(command)?;
        let resumes = matches!(command, DebugCommand::Resume(_));
        if resumes && !self.control.as_ref().is_some_and(|control| control.shown) {
            // A stop that the user has not seen is shown, not left. It may
            // come at any time, so no such command goes to the program.
            let reply = self.client.debug_state()?;
            let stopped = matches!(reply.state, AttachRunState::Paused { .. });
            lines.extend(self.told(reply));
            return if stopped {
                Ok(())
            } else if command == DebugCommand::Resume(Resume::Continue) {
                self.next_stop(interrupt, lines)
            } else {
                Err(CallError::Failed("the program is not paused".to_owned()))
            };
        }
        let waits = resumes || command == DebugCommand::Pause;
        let reply = (self.client).debug_command(&AttachDebugRequest { command })?;
        let stopped = matches!(reply.state, AttachRunState::Paused { .. });
        lines.extend(self.told(reply));
        if waits && !stopped {
            self.next_stop(interrupt, lines)?;
        }
        Ok(())
    }

    /// Claims control when this REPL has none, and says what that means.
    fn take_control(&mut self, lines: &mut Vec<String>) -> Result<(), CallError> {
        if self.control.is_none() {
            let claimed = self.client.claim_control()?;
            self.control = Some(Control::default());
            lines.push(format!(
                "this REPL now controls the program: a stop pauses all of it, and it runs on by \
                 itself after {} s without a command",
                claimed.pause_seconds
            ));
        }
        Ok(())
    }

    /// `command` with the names of this session's scope written in full.
    fn qualified(&self, command: DebugCommand) -> Result<DebugCommand, CallError> {
        let target = match command {
            DebugCommand::Break(BreakTarget::Function(name)) if !name.contains('.') => {
                let module = (self.session.value_module(&name))
                    .ok_or_else(|| format!("no function `{name}` in scope"))
                    .map_err(CallError::Failed)?;
                BreakTarget::Function(format!("{module}.{name}"))
            }
            DebugCommand::Break(BreakTarget::Machine { module, refused }) => BreakTarget::Machine {
                module: self.session.resolve_module_name(&module),
                refused,
            },
            other => return Ok(other),
        };
        Ok(DebugCommand::Break(target))
    }

    fn next_stop(
        &mut self,
        interrupt: &AtomicBool,
        lines: &mut Vec<String>,
    ) -> Result<(), CallError> {
        const RUNS_ON: &str = "the program runs on; `:pause` stops it";
        let since = Instant::now();
        loop {
            let reply = match self.client.debug_state() {
                Err(CallError::Closed(_)) => {
                    self.control = None;
                    lines.push("the program has ended".to_owned());
                    return Ok(());
                }
                reply => reply?,
            };
            if matches!(reply.state, AttachRunState::Paused { .. }) {
                lines.extend(self.told(reply));
                return Ok(());
            }
            if interrupt.swap(false, Ordering::AcqRel) {
                lines.push(RUNS_ON.to_owned());
                return Ok(());
            }
            if let Some(limit) = (self.client.limit).filter(|&limit| since.elapsed() >= limit) {
                let limit = format_duration(limit);
                let late = format!("no stop came in {limit}; {RUNS_ON}");
                return Err(CallError::Failed(late));
            }
            thread::sleep(STOP_POLL);
        }
    }

    /// Keeps the state of `reply` and returns what to print of it: the output
    /// of the command and a stop that the user has not read of.
    fn told(&mut self, reply: AttachDebugReply) -> Vec<String> {
        let control = self.control.get_or_insert_default();
        let report = match reply.state {
            AttachRunState::Running => {
                *control = Control::default();
                None
            }
            AttachRunState::Paused {
                report, location, ..
            } => {
                control.location = location;
                let known = mem::replace(&mut control.shown, true);
                (!known || reply.output.is_none()).then_some(report)
            }
        };
        reply.output.into_iter().chain(report).collect()
    }
}
