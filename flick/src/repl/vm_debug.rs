//! Driver for one transient debugger expression in the live VM worker.

use std::slice;

use flick_core::ir::memory::Name;
use flick_vm::session::{ExecutionTier, StepEvalOutcome, StepTaskId};

use super::output::map_vm_outcome;
use super::tui::{DebugAction, DebugReply, DebugState};
use super::vm_engine::VmReplEngine;
use crate::vm::lower;

pub(super) struct DebugTask {
    id: StepTaskId,
    module: String,
}

impl VmReplEngine {
    pub(super) fn vm_debug_action(&mut self, action: DebugAction) -> DebugReply {
        match action {
            DebugAction::Start(expr) => self.start_debug_expression(&expr),
            DebugAction::Inspect(frame) => self.inspect_debug_frame(frame),
            DebugAction::Advance(steps) => self.advance_debug_expression(steps),
            DebugAction::Close => {
                if let Some(task) = self.debug_task.take() {
                    self.host
                        .session_mut()
                        .close_debug_eval(Some(task.id), &task.module)
                        .map_err(|error| error.to_string())?;
                }
                Ok(DebugState::Closed)
            }
        }
    }

    fn start_debug_expression(&mut self, expr: &str) -> DebugReply {
        if self.host.is_paused() {
            return Err(super::vm_breakpoints::PAUSED.to_owned());
        }
        if self.debug_task.is_some() {
            return Err("a debugger expression is already active".to_owned());
        }
        let checked = self.session.check_view(expr, None).map_err(|diagnostics| {
            super::vm_errors::render_diagnostics(
                &self.session,
                &diagnostics,
                self.print_options.color,
            )
        })?;
        if !checked.expression {
            return Err("pass a Flick expression to the debugger".to_owned());
        }
        if checked.is_task {
            return Err("the bytecode debugger cannot await Eff tasks".to_owned());
        }
        if let Some(lost) = self
            .session
            .check_uses_lost_binding(&checked.compilation, &checked.module)
        {
            return Err(lost.diagnostic_message());
        }
        let entry = Name::new(&checked.module, "it");
        let lowered = lower::lower(&checked.compilation, slice::from_ref(&entry), false)?;
        let id = self
            .host
            .session_mut()
            .start_debug_eval(&lowered.program, &entry, ExecutionTier::Engine)
            .map_err(|error| error.to_string())?;
        self.debug_task = Some(DebugTask {
            id,
            module: checked.module,
        });
        self.inspect_debug_frame(0)
    }

    fn inspect_debug_frame(&self, frame: usize) -> DebugReply {
        let task = self.debug_task.as_ref().ok_or("no paused VM expression")?;
        self.host
            .session()
            .debug_snapshot(task.id, frame)
            .map(DebugState::Paused)
            .map_err(|error| error.to_string())
    }

    fn advance_debug_expression(&mut self, steps: usize) -> DebugReply {
        let task = self.debug_task.as_ref().ok_or("no paused VM expression")?;
        let outcome = self
            .host
            .session_mut()
            .step_eval(task.id, steps)
            .map_err(|error| error.to_string())?;
        match outcome {
            StepEvalOutcome::Running { .. } => self.inspect_debug_frame(0),
            StepEvalOutcome::Finished(outcome) => {
                let task = self.debug_task.take().ok_or("no paused VM expression")?;
                self.host
                    .session_mut()
                    .close_debug_eval(None, &task.module)
                    .map_err(|error| error.to_string())?;
                Ok(DebugState::Finished(map_vm_outcome(outcome, &self.session)))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repl::engine::{EngineResponse, ReplEngine};
    use std::sync::Arc;
    use std::sync::atomic::AtomicBool;

    #[test]
    fn debugger_steps_live_binding_and_removes_transient_module() {
        let mut engine = VmReplEngine::new();
        let interrupt = Arc::new(AtomicBool::new(false));
        let setup = engine.eval("let x = 20", Arc::clone(&interrupt));
        assert!(matches!(setup, EngineResponse::Output { .. }), "{setup:?}");

        let paused = engine.debug_action(DebugAction::Start("x + 22".to_owned()));
        let Ok(DebugState::Paused(before)) = paused else {
            panic!("debugger must start paused: {paused:?}");
        };
        assert_eq!(before.frames[0].next_pc, 0);
        assert!(
            before
                .instructions
                .iter()
                .any(|(_, op)| op.contains("global"))
        );
        let advanced = engine.debug_action(DebugAction::Advance(1));
        let Ok(DebugState::Paused(after)) = advanced else {
            panic!("one bytecode instruction must leave more work: {advanced:?}");
        };
        assert_ne!(before, after);
        assert!(!after.registers.is_empty());
        let final_state = engine.debug_action(DebugAction::Advance(500));
        assert!(matches!(
            final_state,
            Ok(DebugState::Finished(EngineResponse::Output { result: Some(value), .. })) if value == "42"
        ));
        assert!(!engine.host.loaded_modules().contains("Repl.View"));

        let restarted = engine.debug_action(DebugAction::Start("x + 1".to_owned()));
        assert!(
            matches!(restarted, Ok(DebugState::Paused(_))),
            "{restarted:?}"
        );
        assert!(matches!(
            engine.debug_action(DebugAction::Close),
            Ok(DebugState::Closed)
        ));
        assert!(!engine.host.loaded_modules().contains("Repl.View"));
        assert!(matches!(
            engine.eval("x", interrupt),
            EngineResponse::Output { result: Some(value), .. } if value == "20 : Int"
        ));
        engine
            .shutdown()
            .expect("the debugger leaves no owned VM roots");
    }
}
