//! A REPL's numbered breakpoints over a session's: `:break`, `:breaks` and
//! `:delete` read alike in the terminal and the browser REPL. Each REPL
//! resolves what a target names before it is set.

use std::mem;

use flick_core::repl::debug_command::BreakTarget;

use super::{BreakpointId, BreakpointSpec};
use crate::session::VmSession;

/// A breakpoint as a REPL numbers and shows it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplBreakpoint {
    pub id: u32,
    pub target: BreakTarget,
    /// The session's breakpoint, `None` for `:break error`.
    pub vm: Option<BreakpointId>,
    pub label: String,
}

/// A REPL's breakpoints, numbered from 1 in the order they were set.
#[derive(Debug, Default)]
pub struct ReplBreakpoints {
    entries: Vec<ReplBreakpoint>,
    next_id: u32,
}

/// Sets `target` in `session` as `spec`, the breakpoint it resolves to, or
/// as break-on-failure for `:break error`. Returns the session's
/// breakpoint and how the REPL shows it.
///
/// # Errors
/// The session has no code where `spec` stops.
pub fn arm(
    session: &mut VmSession,
    target: &BreakTarget,
    spec: Option<BreakpointSpec>,
) -> Result<(Option<BreakpointId>, String), String> {
    let Some(spec) = spec else {
        session.set_break_on_failure(true);
        return Ok((None, "on a raised error or defect".to_owned()));
    };
    let breakpoint = session.add_breakpoint(spec)?;
    let label = match (&breakpoint.spec, target) {
        (BreakpointSpec::Function(name), _) => format!("at {}.{}", name.module, name.name),
        (BreakpointSpec::Line { .. }, BreakTarget::Line { file, line }) => {
            let at = breakpoint.line.unwrap_or(*line);
            let moved = if at == *line {
                String::new()
            } else {
                format!(" (line {line} has no code)")
            };
            format!("at {file}:{at}{moved}")
        }
        (BreakpointSpec::Operation { effect, op }, _) => format!("on {effect}.{op}"),
        (BreakpointSpec::Line { file, line, .. }, _) => format!("at file {file}:{line}"),
        (BreakpointSpec::Machine { module, refused }, _) => {
            let what = if *refused { "refusals" } else { "steps" };
            format!("on {what} of machine {module}")
        }
    };
    Ok((Some(breakpoint.id), label))
}

impl ReplBreakpoints {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Sets `target` (see [`arm`]) and numbers it. Returns what `:break`
    /// prints.
    ///
    /// # Errors
    /// The session has no code where `spec` stops.
    pub fn add(
        &mut self,
        session: &mut VmSession,
        target: BreakTarget,
        spec: Option<BreakpointSpec>,
    ) -> Result<String, String> {
        let (vm, label) = arm(session, &target, spec)?;
        self.next_id += 1;
        let id = self.next_id;
        let shown = format!("breakpoint {id} {label}");
        self.entries.push(ReplBreakpoint {
            id,
            target,
            vm,
            label,
        });
        Ok(shown)
    }

    /// What `:breaks` prints.
    #[must_use]
    pub fn list(&self) -> String {
        if self.entries.is_empty() {
            return "no breakpoints".to_owned();
        }
        let lines: Vec<String> = (self.entries.iter())
            .map(|b| format!("{}  {}", b.id, b.label))
            .collect();
        lines.join("\n")
    }

    /// Removes breakpoint `id` from the REPL and `session`; break-on-failure
    /// stays while another `:break error` asks for it.
    ///
    /// # Errors
    /// No breakpoint has number `id`.
    pub fn delete(&mut self, session: &mut VmSession, id: u32) -> Result<String, String> {
        let at = (self.entries.iter().position(|b| b.id == id))
            .ok_or_else(|| format!("no breakpoint {id}"))?;
        let removed = self.entries.remove(at);
        if let Some(vm) = removed.vm {
            session.remove_breakpoint(vm);
        } else {
            let other = (self.entries.iter()).any(|b| b.target == BreakTarget::Error);
            session.set_break_on_failure(other);
        }
        Ok(format!("deleted breakpoint {id}"))
    }

    /// The REPL's number of the session's breakpoint `vm`, 0 for none.
    #[must_use]
    pub fn number(&self, vm: BreakpointId) -> u32 {
        (self.entries.iter())
            .find(|b| b.vm == Some(vm))
            .map_or(0, |b| b.id)
    }

    /// Takes the breakpoints out, to set again in reloaded code with
    /// [`Self::restore`]; their numbers stay taken.
    pub fn take(&mut self) -> Vec<ReplBreakpoint> {
        mem::take(&mut self.entries)
    }

    pub fn restore(&mut self, breakpoint: ReplBreakpoint) {
        self.entries.push(breakpoint);
    }

    /// The breakpoints for a new session, which has none of their ids.
    #[must_use]
    pub fn carried(mut self) -> Self {
        for breakpoint in &mut self.entries {
            breakpoint.vm = None;
        }
        self
    }
}
