//! Debugger commands of an attached REPL, which control the running program:
//! a stop pauses all of it.

use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;
use std::{mem, thread};

use flick_vm::attach::{AttachDebugReply, AttachDebugRequest, AttachRunState, ERR_NO_CONTROL};

use super::client::CallError;
use super::engine::AttachReplEngine;
use crate::repl::debug_command::{BreakTarget, DebugCommand, Resume};
use crate::repl::engine::EngineResponse;
use crate::repl::vm_breakpoints::{error, output};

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
        match self.controlled(command, interrupt) {
            Ok(lines) => output(lines.join("\n")),
            Err(CallError::Closed(_)) => {
                self.control = None;
                error("the program has ended")
            }
            Err(CallError::Refused { code, message }) => {
                if code == Some(ERR_NO_CONTROL) {
                    self.control = None;
                }
                error(message)
            }
            Err(CallError::Failed(message)) => error(message),
        }
    }

    fn controlled(
        &mut self,
        command: DebugCommand,
        interrupt: &AtomicBool,
    ) -> Result<Vec<String>, CallError> {
        let mut lines = self.take_control()?;
        let command = self.qualified(command)?;
        let resumes = matches!(command, DebugCommand::Resume(_));
        if resumes && !self.control.as_ref().is_some_and(|control| control.shown) {
            // A stop since the last answer is shown, not left.
            let reply = self.client.debug_state()?;
            let stopped = matches!(reply.state, AttachRunState::Paused { .. });
            if stopped || command == DebugCommand::Resume(Resume::Continue) {
                lines.extend(self.told(reply));
                if !stopped {
                    lines.extend(self.next_stop(interrupt)?);
                }
                return Ok(lines);
            }
        }
        let reply = (self.client).debug_command(&AttachDebugRequest { command })?;
        lines.extend(self.told(reply));
        if resumes {
            lines.extend(self.next_stop(interrupt)?);
        }
        Ok(lines)
    }

    /// Claims control when this REPL has none, and says what that means.
    fn take_control(&mut self) -> Result<Vec<String>, CallError> {
        if self.control.is_some() {
            return Ok(Vec::new());
        }
        let claimed = self.client.claim_control()?;
        self.control = Some(Control::default());
        Ok(vec![format!(
            "this REPL now controls the program: a stop pauses all of it, and it runs on by \
             itself after {} s without a command",
            claimed.pause_seconds
        )])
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

    fn next_stop(&mut self, interrupt: &AtomicBool) -> Result<Vec<String>, CallError> {
        loop {
            let reply = match self.client.debug_state() {
                Err(CallError::Closed(_)) => {
                    self.control = None;
                    return Ok(vec!["the program has ended".to_owned()]);
                }
                reply => reply?,
            };
            if matches!(reply.state, AttachRunState::Paused { .. }) {
                return Ok(self.told(reply));
            }
            if interrupt.swap(false, Ordering::AcqRel) {
                return Ok(vec!["the program runs on; `:pause` stops it".to_owned()]);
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
