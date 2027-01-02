//! The tier-neutral debugger core re-exported from [`flick_vm_core::debug`],
//! plus interactive REPL debugger formatting in [`repl`].

pub mod repl;

pub use flick_vm_core::debug::{
    Armed, Breakpoint, BreakpointId, BreakpointSpec, DebugContinuation, DebugFrame, DebugHandler,
    DebugRun, DebugSnapshot, DebugValue, Decision, FrameNames, FrameValue, InputKind, MachineCode,
    MachineState, MachineStep, Site, SourceLines, StepMode, StopReason, machines, next_span,
    preview, raised_defect, report, show_type,
};
