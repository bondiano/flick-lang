//! Staged hot-swap initializer execution, rollback, and verified Engine bytecode preparation.

use std::collections::BTreeSet;

use flick_core::ir::memory::{CodeId, Name, Program};

use crate::engine::opcode::Prepared;
use crate::engine::session as engine_session;
use crate::reference::{ProgramOutcome, SessionRunSpec, Value, execute_session_step};
use crate::sandbox::verify_bytecode;

use super::hotswap_types::HotSwapError;
use super::program::SessionProgram;
use super::program_swap::StagedProgramSwap;
use super::{EvalOutcome, VmSession};

impl VmSession {
    pub(crate) fn describe_failed_outcome(&mut self, outcome: ProgramOutcome) -> String {
        match self.classify_non_value_outcome(outcome, String::new()) {
            EvalOutcome::TypedError { rendered, .. } => format!("raised error `{rendered}`"),
            EvalOutcome::UnhandledEffect { effect, op, .. } => {
                format!("unhandled effect `{effect}.{op}`")
            }
            EvalOutcome::Interrupted { .. } => "interrupted".to_owned(),
            EvalOutcome::CapabilityDenied {
                capability,
                binding,
                ..
            } => format!("capability `{capability}` denied for `{binding}`"),
            EvalOutcome::LimitExceeded { message, .. } | EvalOutcome::Fault { message, .. } => {
                message
            }
            EvalOutcome::Value { .. } | EvalOutcome::Declaration { .. } => {
                "unexpected outcome".to_owned()
            }
        }
    }

    pub(super) fn rollback_staged_swap_and_globals(&mut self, staged: &StagedProgramSwap) {
        for gname in &staged.added_globals {
            if let Some(val) = self.persistent.globals.remove(gname) {
                let _ = self.heap.drop_value(val);
            }
        }
        self.program.rollback_staged_swap(staged);
    }

    pub(super) fn initialize_staged_swaps(
        &mut self,
        staged: &StagedProgramSwap,
        targets: &[Name],
    ) -> Result<Vec<(Name, Value)>, HotSwapError> {
        let mut results: Vec<(Name, Value)> = Vec::with_capacity(targets.len());
        for (target, temp_name) in targets.iter().zip(&staged.temp_globals) {
            let spec = SessionRunSpec {
                entry: temp_name,
                await_task: false,
                root_layer: self.root_layer.as_ref(),
                provided_layers: &[],
                handlers: &[],
                fuel: self.fuel,
                host_mode: self.host_mode,
                program_args: &self.program_args,
                external_interrupt: None,
                synthetic_codes: SessionProgram::synthetic_codes(),
                sandbox: &self.sandbox,
            };
            let report = execute_session_step(
                &mut self.heap,
                self.program.program(),
                self.execution,
                &mut self.persistent,
                &spec,
                self.host_callbacks.as_deref_mut(),
            );
            if let Some(cached) = self.persistent.globals.remove(temp_name) {
                let _ = self.heap.drop_value(cached);
            }
            match report.outcome {
                ProgramOutcome::Returned(val) => results.push((target.clone(), val)),
                other => {
                    let reason = self.describe_failed_outcome(other);
                    self.drop_staged_swap_values(results);
                    return Err(HotSwapError::InitializationFailed {
                        target: target.clone(),
                        reason,
                    });
                }
            }
        }
        Ok(results)
    }

    pub(super) fn drop_staged_swap_values(&mut self, staged: Vec<(Name, Value)>) {
        let vals: Vec<Value> = staged.into_iter().map(|(_, v)| v).collect();
        let _ = self.heap.drop_values(vals);
    }
}

/// Prepares and structurally verifies an Engine [`Prepared`] image (`#992`).
pub(super) fn prepare_verified_engine(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
) -> Result<Prepared, HotSwapError> {
    let prepared = engine_session::prepare_session(program, entry, root, extra_codes)
        .map_err(|e| HotSwapError::InvalidIr(e.to_string()))?;
    verify_bytecode(&prepared).map_err(HotSwapError::BytecodeVerification)?;
    Ok(prepared)
}
