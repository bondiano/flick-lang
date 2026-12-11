//! Steppable two-version execution and Engine cached evaluation on [`super::VmSession`].

use std::collections::BTreeSet;
use std::mem;
use std::slice;
use std::sync::Arc;

use flick_core::ir::memory::{CodeId, Name, Program};

use crate::debug::DebugRun;
use crate::engine::PreparedStats;
use crate::engine::native::{
    BailoutHook, ExecutionCounters, Prepared as NativePrepared, RegionBailoutHook,
    compile_prepared, execute_session_prepared,
};
use crate::engine::opcode::Prepared;
use crate::engine::session as engine_session;
use crate::engine::stepper::{EngineStepResult, NativeCode, SuspendedEngine};
use crate::reference::{
    Error, Heap, ProgramOutcome, ReferenceStepResult, SessionRunSpec, SuspendedReference, Value,
    abort_reference_step, execute_session_step, start_reference_step, step_reference_n,
};
use crate::sandbox::{SandboxError, check_program_capabilities};

use super::hotswap::prepare_verified_engine;
use super::hotswap_types::{ExecutionTier, HotSwapError, StepEvalOutcome, StepTaskId};
use super::program::SessionProgram;
use super::{EvalOutcome, VmSession};

/// Cached verified Engine bytecode image together with all global bindings it
/// depends on for invalidation.
pub(crate) struct CachedPrepared {
    pub(crate) image: Arc<Prepared>,
    pub(crate) deps: BTreeSet<Name>,
}

/// Active suspended evaluation owned by [`VmSession`].
pub(crate) enum SuspendedTask {
    Reference(Box<SuspendedReference>),
    Engine(Box<SuspendedEngine>),
}

impl SuspendedTask {
    pub(crate) fn pinned_codes(&self) -> BTreeSet<CodeId> {
        match self {
            Self::Reference(t0) => t0.pinned_codes(),
            Self::Engine(t1) => t1.pinned_codes(),
        }
    }

    /// Where the task keeps its debugger, while it has frames.
    pub(crate) fn debug_slot(&mut self) -> Option<&mut Option<Box<DebugRun>>> {
        match self {
            Self::Reference(t0) => t0.debug_slot(),
            Self::Engine(t1) => Some(&mut t1.debug),
        }
    }
}

impl VmSession {
    /// Returns the number of currently cached verified Engine bytecode images.
    #[must_use]
    pub fn engine_cache_len(&self) -> usize {
        self.engine_cache.len()
    }

    /// Returns the number of currently cached compiled native region images.
    #[must_use]
    pub fn native_cache_len(&self) -> usize {
        self.native_cache.len()
    }

    /// Returns the number of native region invalidations triggered by hot swaps.
    #[must_use]
    pub fn native_invalidations(&self) -> u64 {
        self.native_cache.invalidations()
    }

    /// Returns the deterministic native execution counters from the most recent
    /// [`ExecutionTier::EngineNative`] session evaluation, if any.
    #[must_use]
    pub fn last_native_counters(&self) -> Option<&ExecutionCounters> {
        self.last_native_counters.as_ref()
    }

    /// Evaluates an already-loaded global `entry` on `tier` (reusing verified
    /// cached bytecode on [`ExecutionTier::Engine`], re-preparing after any swap
    /// invalidation).
    pub fn eval_existing_on_tier(&mut self, tier: ExecutionTier, entry: &Name) -> EvalOutcome {
        match tier {
            ExecutionTier::Reference => {
                let spec = SessionRunSpec {
                    entry,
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
                self.classify_value_report(report)
            }
            ExecutionTier::Engine => {
                let image = match self.get_or_prepare_engine(entry, None) {
                    Ok(img) => img,
                    Err(err) => {
                        return EvalOutcome::Fault {
                            message: err.to_string(),
                            stdout: String::new(),
                        };
                    }
                };
                let report = engine_session::execute_session_prepared(
                    &mut self.heap,
                    &image,
                    self.execution,
                    &mut self.persistent,
                    entry,
                    Vec::new(),
                    self.fuel,
                    self.host_mode,
                    self.host_callbacks.as_deref_mut(),
                );
                self.classify_value_report(report)
            }
            ExecutionTier::EngineNative => {
                let image = match self.get_or_prepare_native(entry, None) {
                    Ok(img) => img,
                    Err(err) => {
                        return EvalOutcome::Fault {
                            message: err.to_string(),
                            stdout: String::new(),
                        };
                    }
                };
                let region_hook = if self.force_region_guard_fail {
                    RegionBailoutHook::ForceWasmGuard
                } else {
                    RegionBailoutHook::None
                };
                let res = execute_session_prepared(
                    &mut self.heap,
                    &image,
                    self.execution,
                    &mut self.persistent,
                    entry,
                    Vec::new(),
                    self.fuel,
                    self.host_mode,
                    self.host_callbacks.as_deref_mut(),
                    BailoutHook::None,
                    region_hook,
                );
                self.last_native_counters = Some(res.counters);
                self.classify_value_report(res.report)
            }
        }
    }

    /// Loads `incoming` and evaluates `entry` on `tier`.
    pub fn eval_phrase_on_tier(
        &mut self,
        tier: ExecutionTier,
        incoming: &Program,
        entry: &Name,
    ) -> EvalOutcome {
        if let Err(err) = check_program_capabilities(
            incoming,
            Some(slice::from_ref(entry)),
            self.sandbox.capabilities,
        ) {
            return match err {
                SandboxError::CapabilityDenied {
                    capability,
                    binding,
                    span,
                } => EvalOutcome::CapabilityDenied {
                    capability,
                    binding,
                    span,
                    stdout: String::new(),
                },
                other => EvalOutcome::Fault {
                    message: other.to_string(),
                    stdout: String::new(),
                },
            };
        }
        self.program.load(incoming);
        let outcome = self.eval_existing_on_tier(tier, entry);
        if matches!(
            outcome,
            EvalOutcome::TypedError { .. }
                | EvalOutcome::UnhandledEffect { .. }
                | EvalOutcome::Interrupted { .. }
                | EvalOutcome::CapabilityDenied { .. }
                | EvalOutcome::LimitExceeded { .. }
                | EvalOutcome::Fault { .. }
        ) {
            self.rollback_module(&entry.module);
            self.engine_cache.retain(|(cached_entry, _), cached| {
                cached_entry.module != entry.module
                    && !cached.deps.iter().any(|d| d.module == entry.module)
            });
        }
        outcome
    }

    /// Loads `incoming` and starts a steppable evaluation of `entry` on the
    /// session's active tier (`self.tier()`).
    pub fn start_step_eval(
        &mut self,
        incoming: &Program,
        entry: &Name,
    ) -> Result<StepTaskId, HotSwapError> {
        self.start_step_eval_on_tier(incoming, entry, self.tier)
    }

    /// Loads `incoming` and starts a steppable evaluation of `entry` on `tier`.
    pub fn start_step_eval_on_tier(
        &mut self,
        incoming: &Program,
        entry: &Name,
        tier: ExecutionTier,
    ) -> Result<StepTaskId, HotSwapError> {
        self.load_stepped(incoming, entry)?;
        self.start_step_existing(entry, tier)
    }

    /// Links `incoming` for a stepped evaluation of `entry`.
    pub(super) fn load_stepped(
        &mut self,
        incoming: &Program,
        entry: &Name,
    ) -> Result<(), HotSwapError> {
        if let Err(err) = check_program_capabilities(
            incoming,
            Some(slice::from_ref(entry)),
            self.sandbox.capabilities,
        ) {
            return Err(match err {
                SandboxError::CapabilityDenied {
                    capability,
                    binding,
                    span,
                } => HotSwapError::CapabilityDenied {
                    capability,
                    binding,
                    span,
                },
                other => HotSwapError::InvalidIr(other.to_string()),
            });
        }
        self.program.load(incoming);
        Ok(())
    }

    /// Starts a steppable evaluation of an already-loaded global `entry` on
    /// `tier`. A native task runs its bytecode, so each step can pause.
    pub fn start_step_existing(
        &mut self,
        entry: &Name,
        tier: ExecutionTier,
    ) -> Result<StepTaskId, HotSwapError> {
        self.start_step_with(entry, tier, Vec::new(), false)
    }

    /// Starts a debugged call of an already-loaded function global `entry`
    /// with `()` on `tier`, as a `Unit -> a` entry point runs. With native code it
    /// enters native regions where no breakpoint or step needs bytecode.
    pub fn start_step_call(
        &mut self,
        entry: &Name,
        tier: ExecutionTier,
    ) -> Result<StepTaskId, HotSwapError> {
        self.start_step_with(entry, tier, vec![Value::Unit], true)
    }

    pub(super) fn start_step_with(
        &mut self,
        entry: &Name,
        tier: ExecutionTier,
        arguments: Vec<Value>,
        native: bool,
    ) -> Result<StepTaskId, HotSwapError> {
        let task = match tier {
            ExecutionTier::Reference => {
                let t0 = start_reference_step(
                    &mut self.heap,
                    self.program.program(),
                    self.execution,
                    &mut self.persistent,
                    entry,
                    arguments,
                    self.fuel,
                    self.host_mode,
                    &self.sandbox,
                )
                .map_err(|e| HotSwapError::Vm(e.to_string()))?;
                SuspendedTask::Reference(Box::new(t0))
            }
            ExecutionTier::Engine | ExecutionTier::EngineNative => {
                let native_tier = if native { tier } else { ExecutionTier::Engine };
                let (prepared, native) = self.prepare_stepped(entry, native_tier)?;
                let mut t1 = SuspendedEngine::start(
                    &mut self.heap,
                    prepared,
                    self.execution,
                    &mut self.persistent,
                    entry,
                    arguments,
                    self.fuel,
                    self.host_mode,
                )
                .map_err(|e| HotSwapError::Vm(e.to_string()))?;
                t1.native = native;
                SuspendedTask::Engine(Box::new(t1))
            }
        };
        let id = self.next_step_task;
        self.next_step_task = self
            .next_step_task
            .checked_add(1)
            .ok_or_else(|| HotSwapError::Vm("step task id overflow".to_owned()))?;
        self.step_tasks.insert(id, task);
        Ok(id)
    }

    /// Advances stepped task `id` by up to `steps` VM steps, pausing at a safe
    /// point where [`Self::swap_definitions`] and [`Self::migrate_state_cells`]
    /// may run cleanly.
    pub fn step_eval(
        &mut self,
        id: StepTaskId,
        steps: usize,
    ) -> Result<StepEvalOutcome, HotSwapError> {
        let Some(mut task) = self.step_tasks.remove(&id) else {
            return Err(HotSwapError::UnknownTask(id));
        };
        match &mut task {
            SuspendedTask::Reference(t0) => {
                match step_reference_n(
                    t0,
                    &mut self.heap,
                    self.program.program(),
                    &mut self.persistent,
                    steps,
                ) {
                    ReferenceStepResult::Running { steps_taken } => {
                        self.step_tasks.insert(id, task);
                        Ok(StepEvalOutcome::Running { steps_taken })
                    }
                    ReferenceStepResult::Finished(report) => {
                        let outcome = self.classify_value_report(report);
                        let pinned = self.all_pinned_codes();
                        self.program.reclaim_retired_codes(&pinned);
                        Ok(StepEvalOutcome::Finished(outcome))
                    }
                }
            }
            SuspendedTask::Engine(t1) => {
                match t1.step_n(&mut self.heap, &mut self.persistent, steps) {
                    EngineStepResult::Running { steps_taken } => {
                        self.step_tasks.insert(id, task);
                        Ok(StepEvalOutcome::Running { steps_taken })
                    }
                    EngineStepResult::Idle => {
                        self.step_tasks.insert(id, task);
                        Ok(StepEvalOutcome::Running { steps_taken: 0 })
                    }
                    EngineStepResult::Finished(report) => {
                        if t1.native.is_some() {
                            self.last_native_counters = Some(t1.native_counters.clone());
                        }
                        let outcome = self.classify_value_report(report);
                        let pinned = self.all_pinned_codes();
                        self.program.reclaim_retired_codes(&pinned);
                        Ok(StepEvalOutcome::Finished(outcome))
                    }
                }
            }
        }
    }

    /// Runs stepped task `id` to completion (within its remaining fuel budget).
    pub fn finish_step_eval(&mut self, id: StepTaskId) -> Result<EvalOutcome, HotSwapError> {
        // It runs to the end: no debugger stops it.
        if let Some(slot) = self
            .step_tasks
            .get_mut(&id)
            .and_then(SuspendedTask::debug_slot)
        {
            *slot = None;
        }
        loop {
            match self.step_eval(id, 100_000)? {
                StepEvalOutcome::Running { .. } => {}
                StepEvalOutcome::Finished(outcome) => return Ok(outcome),
            }
        }
    }

    /// Aborts a paused stepped task and releases all of its heap roots cleanly.
    pub fn cancel_step_eval(&mut self, id: StepTaskId) -> Result<(), HotSwapError> {
        let Some(task) = self.step_tasks.remove(&id) else {
            return Err(HotSwapError::UnknownTask(id));
        };
        match task {
            SuspendedTask::Reference(t0) => {
                abort_reference_step(*t0, &mut self.heap, self.program.program())
                    .map_err(|e| HotSwapError::Vm(e.to_string()))
            }
            SuspendedTask::Engine(t1) => t1
                .abort(&mut self.heap)
                .map_err(|e| HotSwapError::Vm(e.to_string())),
        }
    }

    /// Aborts all active paused stepped tasks during [`Self::shutdown`].
    pub(super) fn abort_all_step_tasks(&mut self) -> Result<(), Error> {
        let tasks = mem::take(&mut self.step_tasks);
        let mut first_err = None;
        for (_, task) in tasks {
            let res = match task {
                SuspendedTask::Reference(t0) => {
                    abort_reference_step(*t0, &mut self.heap, self.program.program())
                }
                SuspendedTask::Engine(t1) => t1.abort(&mut self.heap),
            };
            if let Err(err) = res {
                first_err.get_or_insert(err);
            }
        }
        first_err.map_or(Ok(()), Err)
    }

    /// Bytecode for a stepped task, with the native code of a native one.
    fn prepare_stepped(
        &mut self,
        entry: &Name,
        tier: ExecutionTier,
    ) -> Result<(Prepared, Option<NativeCode>), HotSwapError> {
        if tier == ExecutionTier::EngineNative {
            let compiled = self.get_or_prepare_native(entry, None)?;
            let native = NativeCode {
                loops: Arc::clone(&compiled.loops),
                regions: Arc::clone(&compiled.regions),
            };
            return Ok(((*compiled.bytecode).clone(), Some(native)));
        }
        let extra_codes = self.all_pinned_codes();
        let prepared = prepare_verified_engine(self.program.program(), entry, None, &extra_codes)?;
        Ok((prepared, None))
    }

    pub(super) fn get_or_prepare_engine(
        &mut self,
        entry: &Name,
        root: Option<&Name>,
    ) -> Result<Arc<Prepared>, HotSwapError> {
        let key = (entry.clone(), root.cloned());
        let extra_codes = self.all_pinned_codes();
        if let Some(cached) = self.engine_cache.get(&key)
            && extra_codes
                .iter()
                .all(|code| cached.image.code_indices.contains_key(code))
        {
            return Ok(Arc::clone(&cached.image));
        }
        let prepared = prepare_verified_engine(self.program.program(), entry, root, &extra_codes)?;
        let deps: BTreeSet<Name> = prepared.global_names.iter().cloned().collect();
        let arc = Arc::new(prepared);
        self.engine_cache.insert(
            key,
            CachedPrepared {
                image: Arc::clone(&arc),
                deps,
            },
        );
        Ok(arc)
    }

    pub(super) fn get_or_prepare_native(
        &mut self,
        entry: &Name,
        root: Option<&Name>,
    ) -> Result<Arc<NativePrepared>, HotSwapError> {
        let extra_codes = self.all_pinned_codes();
        if let Some(cached) = self.native_cache.get(entry, root)
            && extra_codes
                .iter()
                .all(|code| cached.bytecode.code_indices.contains_key(code))
        {
            return Ok(cached);
        }
        let bytecode = prepare_verified_engine(self.program.program(), entry, root, &extra_codes)?;
        let prepared =
            compile_prepared(bytecode).map_err(|e| HotSwapError::InvalidIr(e.to_string()))?;
        let mut deps: BTreeSet<Name> = prepared.bytecode.global_names.iter().cloned().collect();
        deps.extend(prepared.region_deps());
        let arc = Arc::new(prepared);
        self.native_cache
            .insert(entry.clone(), root.cloned(), Arc::clone(&arc), deps);
        Ok(arc)
    }

    /// Helper for internal tests/callers to inspect raw Engine stats of a cached entry.
    #[must_use]
    pub fn cached_engine_stats(&self, entry: &Name) -> Option<PreparedStats> {
        self.engine_cache
            .get(&(entry.clone(), None))
            .map(|c| c.image.stats())
    }
}

/// Evaluates `entry` directly on Reference and discards a returned `ProgramOutcome::Returned` value.
#[allow(dead_code)]
pub(super) fn drop_outcome_value(heap: &mut Heap, outcome: ProgramOutcome) -> Result<(), Error> {
    outcome.release(heap)
}
