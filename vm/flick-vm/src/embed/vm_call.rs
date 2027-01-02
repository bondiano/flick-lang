//! Cooperative call execution, stepping, host-task wakeup, and synchronous
//! call wrapper on [`super::EmbeddedVm`].

use std::slice;

use flick_core::ir::memory::Name;
use flick_core::types::Type;

use super::error::{
    CallHandle, CallOutcome, EmbedError, EmbedStepOutcome, ExportedFunction, HostTaskId,
};
use super::host::HostDispatch;
use super::marshal::to_heap_value;
use super::signature::reachable_host_calls;
use super::value::{EmbedValue, from_heap_value, map_heap_err};
use super::vm::{ActiveEmbedCall, EmbeddedVm};
use crate::reference::{
    EmbedCallStep, Error, ExecutionReport, ProgramOutcome, Value, abandon_embed_call,
    fail_embed_host_task, has_pending_embed_host_task, start_embed_call, step_embed_call,
    wake_embed_host_task,
};
use crate::sandbox::{LimitKind, check_program_capabilities};
use crate::session::EvalOutcome;
use crate::session::format::describe_cause;
use crate::session::program::SessionProgram;

/// Fuel slice used internally by [`EmbeddedVm::run_until_idle`] between loop iterations.
const RUN_UNTIL_IDLE_SLICE_FUEL: u64 = 65_536;

impl EmbeddedVm {
    /// Starts a non-blocking cooperative call to `export` with `args`.
    ///
    /// Arguments are validated against `export`'s closed Flick parameter types
    /// before starting execution. Multi-argument curried functions are applied
    /// automatically and returned `Eff` tasks are auto-awaited.
    pub fn start_call(
        &mut self,
        export: &ExportedFunction,
        args: &[EmbedValue],
    ) -> Result<CallHandle, EmbedError> {
        if self.active_call.is_some() {
            return Err(EmbedError::HostError(
                "a call is already in progress; call step() or abandon_call() first".to_owned(),
            ));
        }
        let export_label = format!("{}.{}", export.module, export.name);
        if args.len() != export.params.len() {
            return Err(EmbedError::ArityMismatch {
                export: export_label,
                expected: export.params.len(),
                actual: args.len(),
            });
        }
        self.preflight(export)?;
        let root_name = self.session.root_layer_name.clone();
        if let Some(err_outcome) = self.session.ensure_root_layer(root_name.as_ref(), None) {
            return Err(eval_outcome_to_embed_err(err_outcome));
        }

        let prev_limit = self.session.heap.byte_limit();
        if let Some(limit) = self.session.limits().heap_bytes {
            self.session.heap.set_byte_limit(Some(limit));
        }
        let alloc_res = self.allocate_arguments(&export_label, &export.params, args);
        self.session.heap.set_byte_limit(prev_limit);
        let heap_args = alloc_res?;

        self.host_registry.clear_pending_tasks();
        let suspended = start_embed_call(
            &mut self.session.heap,
            self.session.program.program(),
            self.session.execution,
            &mut self.session.persistent,
            self.checked_entry.as_ref().expect("preflight passed"),
            heap_args,
            self.session.root_layer.as_ref(),
            self.session.host_mode,
            &self.session.sandbox,
            SessionProgram::synthetic_codes(),
        )
        .map_err(|report| self.report_to_start_err(*report))?;

        let handle = CallHandle::new(self.next_call_id);
        self.next_call_id = self.next_call_id.saturating_add(1);
        self.active_call = Some(ActiveEmbedCall {
            handle,
            suspended: Some(suspended),
            return_type: export.return_type.clone(),
        });
        Ok(handle)
    }

    /// Advances the active call by at most `fuel` VM steps without blocking.
    pub fn step(&mut self, fuel: u64) -> Result<EmbedStepOutcome, EmbedError> {
        let Some(mut active) = self.active_call.take() else {
            return Err(EmbedError::HostError(
                "no active call to step; call start_call() first".to_owned(),
            ));
        };
        let step_result = {
            let mut dispatch = HostDispatch {
                registry: &mut self.host_registry,
                interfaces: &self.session.modules,
                resumes: true,
            };
            step_embed_call(
                &mut self.session.heap,
                self.session.program.program(),
                &mut self.session.persistent,
                &mut active.suspended,
                fuel,
                &mut dispatch,
            )
        };
        match step_result {
            EmbedCallStep::Yielded { fuel_used } => {
                self.active_call = Some(active);
                Ok(EmbedStepOutcome::Yielded { fuel_used })
            }
            EmbedCallStep::Idle {
                pending_host_tasks,
                next_timer_ns,
            } => {
                self.active_call = Some(active);
                Ok(EmbedStepOutcome::Idle {
                    pending_host_tasks: pending_host_tasks
                        .into_iter()
                        .map(HostTaskId::new)
                        .collect(),
                    next_timer_ns,
                })
            }
            EmbedCallStep::Finished(report) => {
                self.host_registry.clear_pending_tasks();
                let outcome = self.finish_report(report);
                Ok(EmbedStepOutcome::Completed(outcome))
            }
        }
    }

    /// Steps the active call repeatedly until it either completes or becomes
    /// [`EmbedStepOutcome::Idle`] waiting on host tasks/timers. Never blocks.
    pub fn run_until_idle(&mut self) -> Result<EmbedStepOutcome, EmbedError> {
        loop {
            match self.step(RUN_UNTIL_IDLE_SLICE_FUEL)? {
                EmbedStepOutcome::Yielded { .. } => {}
                terminal @ (EmbedStepOutcome::Idle { .. } | EmbedStepOutcome::Completed(_)) => {
                    return Ok(terminal);
                }
            }
        }
    }

    /// Wakes a fiber parked on `id` with `value`, validating `value` against
    /// the host binding's expected return type.
    pub fn wake_host_task(&mut self, id: HostTaskId, value: &EmbedValue) -> Result<(), EmbedError> {
        let raw = id.as_u64();
        let Some(active) = self.active_call.as_mut() else {
            return Err(EmbedError::UnknownHostTask(id));
        };
        let Some(suspended) = active.suspended.as_deref() else {
            return Err(EmbedError::UnknownHostTask(id));
        };
        if !has_pending_embed_host_task(suspended, raw) {
            return Err(EmbedError::UnknownHostTask(id));
        }
        self.host_registry
            .check_leases(id, &mut self.session.heap)?;
        let expected_ty = self.host_registry.pending_return_type(raw).cloned();
        let heap_val = to_heap_value(
            &mut self.session.heap,
            value,
            expected_ty.as_ref(),
            &self.session.modules,
            &format!("wake {id}"),
        )?;
        let woke = wake_embed_host_task(
            &mut self.session.heap,
            self.session.program.program(),
            &mut active.suspended,
            raw,
            heap_val,
        )
        .map_err(map_heap_err)?;
        self.host_registry.remove_pending_task(raw);
        if woke {
            Ok(())
        } else {
            Err(EmbedError::UnknownHostTask(id))
        }
    }

    /// Wakes a fiber parked on `id` with a typed Flick error payload `error`.
    pub fn fail_host_task(&mut self, id: HostTaskId, error: &EmbedValue) -> Result<(), EmbedError> {
        let raw = id.as_u64();
        let Some(active) = self.active_call.as_mut() else {
            return Err(EmbedError::UnknownHostTask(id));
        };
        let Some(suspended) = active.suspended.as_deref() else {
            return Err(EmbedError::UnknownHostTask(id));
        };
        if !has_pending_embed_host_task(suspended, raw) {
            return Err(EmbedError::UnknownHostTask(id));
        }
        self.host_registry
            .check_leases(id, &mut self.session.heap)?;
        let heap_err = to_heap_value(
            &mut self.session.heap,
            error,
            None,
            &self.session.modules,
            &format!("fail {id}"),
        )?;
        let woke = fail_embed_host_task(
            &mut self.session.heap,
            self.session.program.program(),
            &mut active.suspended,
            raw,
            heap_err,
        )
        .map_err(map_heap_err)?;
        self.host_registry.remove_pending_task(raw);
        if woke {
            Ok(())
        } else {
            Err(EmbedError::UnknownHostTask(id))
        }
    }

    /// Abandons the currently active call, running LIFO scope finalizers and
    /// releasing all execution roots cleanly. The finalizers may call host
    /// functions, but one that suspends fails: the call does not go on.
    pub fn abandon_call(&mut self) -> Result<(), EmbedError> {
        self.host_registry.clear_pending_tasks();
        let Some(mut active) = self.active_call.take() else {
            return Ok(());
        };
        let Some(state) = active.suspended.take() else {
            return Ok(());
        };
        let mut dispatch = HostDispatch {
            registry: &mut self.host_registry,
            interfaces: &self.session.modules,
            resumes: false,
        };
        let report = abandon_embed_call(
            &mut self.session.heap,
            self.session.program.program(),
            &mut self.session.persistent,
            *state,
            &mut dispatch,
        );
        self.last_stdout = report.stdout;
        self.last_stderr = report.stderr;
        report
            .outcome
            .release(&mut self.session.heap)
            .map_err(map_heap_err)
    }

    /// Convenience synchronous wrapper around [`Self::start_call`] and
    /// [`Self::run_until_idle`].
    ///
    /// If the call suspends on an async host task or live timer, abandons it
    /// cleanly and returns [`EmbedError::HostError`].
    pub fn call(
        &mut self,
        export: &ExportedFunction,
        args: &[EmbedValue],
    ) -> Result<CallOutcome, EmbedError> {
        let _ = self.start_call(export, args)?;
        match self.run_until_idle()? {
            EmbedStepOutcome::Completed(outcome) => Ok(outcome),
            EmbedStepOutcome::Idle {
                pending_host_tasks,
                next_timer_ns,
            } => {
                let _ = self.abandon_call();
                Err(EmbedError::HostError(format!(
                    "call to `{}.{}` suspended waiting on {} host task(s) (next_timer_ns={next_timer_ns:?}); use start_call()/step()/wake_host_task()",
                    export.module,
                    export.name,
                    pending_host_tasks.len()
                )))
            }
            EmbedStepOutcome::Yielded { .. } => {
                unreachable!("run_until_idle only returns Idle or Completed")
            }
        }
    }

    fn preflight(&mut self, export: &ExportedFunction) -> Result<(), EmbedError> {
        if self
            .checked_entry
            .as_ref()
            .is_some_and(|entry| entry.module == export.module && entry.name == export.name)
        {
            return Ok(());
        }
        let entry = Name::new(&export.module, &export.name);
        let program = self.session.program.program();
        if !program.globals.iter().any(|g| g.name == entry) {
            return Err(EmbedError::MissingExport {
                module: export.module.clone(),
                name: export.name.clone(),
            });
        }
        check_program_capabilities(
            program,
            Some(slice::from_ref(&entry)),
            self.session.capabilities(),
        )?;
        for (from, name) in reachable_host_calls(program, &entry) {
            self.host_registry.check_call(from, name)?;
        }
        self.checked_entry = Some(entry);
        Ok(())
    }

    fn allocate_arguments(
        &mut self,
        export_label: &str,
        param_tys: &[Type],
        args: &[EmbedValue],
    ) -> Result<Vec<Value>, EmbedError> {
        let mut allocated = Vec::with_capacity(args.len());
        for (i, (arg, param_ty)) in args.iter().zip(param_tys.iter()).enumerate() {
            let ctx = format!("argument {i} of `{export_label}`");
            match to_heap_value(
                &mut self.session.heap,
                arg,
                Some(param_ty),
                &self.session.modules,
                &ctx,
            ) {
                Ok(v) => allocated.push(v),
                Err(err) => {
                    let _ = self.session.heap.drop_values(allocated);
                    return Err(err);
                }
            }
        }
        Ok(allocated)
    }

    fn report_to_start_err(&mut self, report: ExecutionReport) -> EmbedError {
        self.last_stdout = report.stdout;
        self.last_stderr = report.stderr;
        match report.outcome {
            ProgramOutcome::Fault(Error::LimitExceeded(kind)) => EmbedError::LimitExceeded(kind),
            ProgramOutcome::Fault(Error::OutOfFuel) => EmbedError::LimitExceeded(LimitKind::Fuel),
            ProgramOutcome::Fault(Error::CapabilityDenied {
                capability,
                binding,
            }) => EmbedError::CapabilityDenied {
                capability,
                binding,
            },
            ProgramOutcome::Fault(Error::UnboundHostFunction { from, name }) => {
                EmbedError::UnboundHostFunction { from, name }
            }
            ProgramOutcome::Fault(err) => EmbedError::Vm(err.to_string()),
            other => {
                let _ = other.release(&mut self.session.heap);
                EmbedError::Vm("call setup exited unexpectedly".to_owned())
            }
        }
    }

    fn finish_report(&mut self, report: ExecutionReport) -> CallOutcome {
        self.last_stdout = report.stdout;
        self.last_stderr = report.stderr;
        match report.outcome {
            ProgramOutcome::Returned(val) => {
                let converted = from_heap_value(&self.session.heap, &val);
                let drop_res = self.session.heap.drop_value(val);
                match (converted, drop_res) {
                    (Ok(embed_val), Ok(())) => CallOutcome::Returned(embed_val),
                    (Err(err), _) => CallOutcome::Fault(err.to_string()),
                    (_, Err(err)) => CallOutcome::Fault(err.to_string()),
                }
            }
            ProgramOutcome::Raised(err_val) => {
                let converted = from_heap_value(&self.session.heap, &err_val);
                let drop_res = self.session.heap.drop_value(err_val);
                match (converted, drop_res) {
                    (Ok(embed_err), Ok(())) => CallOutcome::TypedError(embed_err),
                    (Err(err), _) => CallOutcome::Fault(err.to_string()),
                    (_, Err(err)) => CallOutcome::Fault(err.to_string()),
                }
            }
            ProgramOutcome::Failed(cause) => {
                let msg = describe_cause(&self.session.heap, &cause);
                let _ = self.session.heap.drop_cause(cause);
                CallOutcome::Fault(msg)
            }
            ProgramOutcome::Fault(Error::LimitExceeded(kind)) => CallOutcome::LimitExceeded(kind),
            ProgramOutcome::Fault(Error::OutOfFuel) => CallOutcome::LimitExceeded(LimitKind::Fuel),
            ProgramOutcome::Fault(Error::CapabilityDenied {
                capability,
                binding,
            }) => CallOutcome::CapabilityDenied {
                capability,
                binding,
            },
            ProgramOutcome::Fault(err) => CallOutcome::Fault(err.to_string()),
        }
    }
}

fn eval_outcome_to_embed_err(outcome: EvalOutcome) -> EmbedError {
    match outcome {
        EvalOutcome::CapabilityDenied {
            capability,
            binding,
            ..
        } => EmbedError::CapabilityDenied {
            capability,
            binding,
        },
        EvalOutcome::LimitExceeded { kind, .. } => EmbedError::LimitExceeded(kind),
        EvalOutcome::Fault { message, .. } => EmbedError::Vm(message),
        other => EmbedError::Vm(format!("root layer setup failed: {other:?}")),
    }
}
