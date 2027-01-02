//! The tier-neutral debugger core: breakpoints, stepping and the stops
//! both bytecode tiers report through `VmSession`.
//!
//! A tier consults a [`DebugRun`] before each instruction only while one is
//! attached to the task it runs, which it reads once per batch of steps: a
//! run without breakpoints, stepping or break-on-failure attaches none.

mod frames;
mod machine;
pub mod report;
mod run;

use std::iter;

use flick_core::ir::memory::{MemorySpan, Name};

use crate::causes::{CauseToken, StoredReason};
use crate::heap::{Error, Heap};

pub use frames::{DebugContinuation, DebugFrame, DebugHandler, DebugSnapshot, DebugValue};
pub use frames::{FrameNames, preview};
pub use machine::{
    Decision, FrameValue, InputKind, MachineCode, MachineState, MachineStep, machines,
};
pub use run::{Armed, DebugRun, Site, SourceLines};

/// A breakpoint's identity in its session.
pub type BreakpointId = u32;

/// Where a breakpoint stops.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BreakpointSpec {
    /// On entry to the function a global binds, such as `Main.fact`.
    Function(Name),
    /// Before the first instruction of a source line (1-based) of `file`,
    /// the source of `module`, whose line starts the session knows from
    /// `VmSession::set_source_lines`. Files of separately
    /// compiled modules may share an id, so the line is `module`'s alone.
    Line {
        module: String,
        file: u32,
        line: u32,
    },
    /// Before a `perform` of operation `op` of `effect`, such as
    /// `Host.Console` and `stdout_line`; `Console` names it too.
    Operation { effect: String, op: String },
    /// Before each step of the `machine` block in `module` is decided, and
    /// when it has been; `refused` only when the step was refused.
    Machine { module: String, refused: bool },
}

/// A breakpoint set in a session.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Breakpoint {
    pub id: BreakpointId,
    pub spec: BreakpointSpec,
    /// For a line breakpoint, the line it stops on: the requested one, or
    /// the nearest later line with code when the requested one has none.
    pub line: Option<u32>,
}

/// How a paused evaluation continues.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum StepMode {
    /// Until a breakpoint, a failure with break-on-failure, or the end.
    #[default]
    Continue,
    /// Until the next source line, in this function or one it calls.
    Into,
    /// Until the next line of this function or of a caller. A `perform`
    /// it steps over stops in the handler arm, which runs the operation.
    Over,
    /// Until this function returns to its caller.
    Out,
}

/// Why an evaluation paused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StopReason {
    Breakpoint(BreakpointId),
    /// A step requested by [`StepMode`] completed.
    Step,
    /// A typed error (`defect: false`) or a defect was raised, before any
    /// scope finalizer ran for it.
    Failure {
        defect: bool,
    },
    /// A step of a machine is about to be decided, or has been.
    Machine {
        breakpoint: BreakpointId,
        step: Box<MachineStep>,
    },
}

/// The span `frames` report for the frame at `pc`: that instruction's, or
/// the next one's that has a span.
pub fn next_span(spans: &[Option<MemorySpan>], pc: usize) -> Option<MemorySpan> {
    spans.get(pc..)?.iter().flatten().next().copied()
}

/// How a type reads to a user: `Int` for `Prelude.Int`.
#[must_use]
pub fn show_type(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut word = String::new();
    for ch in text.chars().chain(iter::once(' ')) {
        if ch.is_alphanumeric() || ch == '_' || ch == '.' {
            word.push(ch);
            continue;
        }
        let short = match word.rsplit_once('.') {
            Some((module, name)) if module.chars().next().is_some_and(char::is_uppercase) => name,
            _ => &word,
        };
        out.push_str(short);
        word.clear();
        out.push(ch);
    }
    out.pop();
    out
}

/// Whether a failure is a defect (`Some(true)`) or a typed error
/// (`Some(false)`); `None` for an interruption, which is not raised.
pub fn raised_defect(heap: &Heap, cause: &CauseToken) -> Result<Option<bool>, Error> {
    let reasons = heap.cause_data(cause)?;
    let has = |defect: bool| {
        reasons.iter().any(|reason| match reason {
            StoredReason::Die(_) => defect,
            StoredReason::Fail(_) => !defect,
            StoredReason::Interrupt { .. } => false,
        })
    };
    Ok(if has(true) {
        Some(true)
    } else {
        has(false).then_some(false)
    })
}
