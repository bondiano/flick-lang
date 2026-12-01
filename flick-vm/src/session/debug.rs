//! Temporary tier-1 debugger entry points over the live REPL state.

use flick_core::ir::memory::{Name, Program};

use super::stepper::SuspendedTask;
use super::{DebugSnapshot, ExecutionTier, HotSwapError, StepTaskId, VmSession};

impl VmSession {
    /// Links a fresh debugger module and suspends the bytecode entry before its
    /// first instruction. Call [`Self::close_debug_eval`] even after completion.
    pub fn start_debug_eval(
        &mut self,
        incoming: &Program,
        entry: &Name,
    ) -> Result<StepTaskId, HotSwapError> {
        if self.loaded_modules().contains(&entry.module) {
            return Err(HotSwapError::Vm(format!(
                "debugger module is already loaded: {}",
                entry.module
            )));
        }
        let result = self.start_step_eval_on_tier(incoming, entry, ExecutionTier::Tier1);
        if result.is_err() && self.loaded_modules().contains(&entry.module) {
            self.close_debug_eval(None, &entry.module)?;
        }
        result
    }

    /// Reads the selected bytecode frame without stepping or owning its values.
    pub fn debug_snapshot(
        &self,
        id: StepTaskId,
        frame: usize,
    ) -> Result<DebugSnapshot, HotSwapError> {
        match self.step_tasks.get(&id) {
            Some(SuspendedTask::Tier1(task)) => {
                Ok(task.debug_snapshot(&self.heap, frame, self.sandbox.limits.fuel.is_some()))
            }
            Some(SuspendedTask::Tier0(_)) => Err(HotSwapError::Vm(
                "bytecode inspection requires tier 1".to_owned(),
            )),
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
