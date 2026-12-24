// Non-blocking embedder execution hooks over `Machine` and `SuspendedSessionEval`
// for `crate::embed` (sync + suspending `"host"` / `"host:..."` foreign calls).

/// Result returned by [`EmbedHostBridge::invoke`] to `Machine::embed_host_call`.
pub enum EmbedHostResult {
    Ready(Value),
    TypedError(Value),
    Suspend(u64),
    Fault(String),
}

/// Callback bridge supplied by `crate::embed::EmbeddedVm` during a step slice.
pub trait EmbedHostBridge {
    fn invoke(
        &mut self,
        heap: &mut Heap,
        spec: &ForeignCallSpec,
        args: &[Value],
    ) -> Result<EmbedHostResult, Error>;

    /// The call gave up waiting for `task_id`: nobody takes its answer.
    fn cancelled(&mut self, task_id: u64);
}

/// Result of advancing an active embedded call by one bounded fuel slice.
pub enum EmbedCallStep {
    Yielded {
        fuel_used: u64,
    },
    Idle {
        pending_host_tasks: Vec<u64>,
        next_timer_ns: Option<u64>,
    },
    Finished(ExecutionReport),
}

/// Starts a cooperative, non-blocking embedded call to `entry` with curried
/// `arguments` (auto-awaiting returned `Eff` tasks).
#[expect(clippy::too_many_arguments, reason = "embedded call start inputs")]
pub fn start_embed_call(
    heap: &mut Heap,
    program: &Program,
    execution: usize,
    persistent: &mut SessionPersistentState,
    entry: &Name,
    arguments: Vec<Value>,
    root_layer: Option<&Value>,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
    synthetic_codes: SessionSyntheticCodes,
) -> Result<Box<SuspendedSessionEval>, Box<ExecutionReport>> {
    if !program.globals.iter().any(|g| &g.name == entry) {
        let _ = heap.drop_values(arguments);
        return Err(Box::new(ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::UnknownGlobal(entry.clone())),
            stdout: String::new(),
            stderr: String::new(),
        }));
    }
    let prev_alloc_module = heap.set_allocation_module(Some(&entry.module));
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    let mut machine = Machine::new(heap, program, execution, arguments, fuel, MainStage::Done);
    machine.host_mode = host_mode;
    machine.yield_on_idle = true;
    machine.configure_sandbox(sandbox);
    machine.load_persistent(persistent);

    let setup_res = machine
        .link_native_ffi()
        .and_then(|()| machine.install_session_context(root_layer, &[]))
        .and_then(|()| machine.global(entry, None));

    if let Err(err) = setup_res {
        let outcome = machine.finish_session(Err(err), persistent);
        machine.heap.restore_allocation_module(prev_alloc_module);
        return Err(Box::new(ExecutionReport {
            outcome,
            stdout: machine.stdout,
            stderr: machine.stderr,
        }));
    }

    let phase = EvalCompletionPhase::PhraseAwait {
        handlers: Vec::new(),
        synthetic_codes,
        awaiting: false,
    };
    Ok(Box::new(machine.into_suspended(
        phase,
        None,
        prev_alloc_module,
    )))
}

fn pause_embed_machine(
    machine: Machine<'_, '_>,
    phase: EvalCompletionPhase,
    rollback_module: Option<String>,
    prev_alloc_module: Option<u32>,
    suspended: &mut Option<Box<SuspendedSessionEval>>,
    idle: bool,
    fuel_used: u64,
) -> EmbedCallStep {
    if idle {
        let pending_host_tasks = machine.pending_host_task_ids();
        let next_timer_ns = machine.next_timer_delay_ns();
        *suspended = Some(Box::new(machine.into_suspended(
            phase,
            rollback_module,
            prev_alloc_module,
        )));
        EmbedCallStep::Idle {
            pending_host_tasks,
            next_timer_ns,
        }
    } else {
        *suspended = Some(Box::new(machine.into_suspended(
            phase,
            rollback_module,
            prev_alloc_module,
        )));
        EmbedCallStep::Yielded { fuel_used }
    }
}

/// Advances an active embedded call by at most `slice_fuel` VM steps, never
/// sleeping or blocking when fibers wait on host tasks or timers.
#[expect(
    clippy::too_many_lines,
    reason = "handles yield, idle, auto-await task transition, and completion in one state machine"
)]
pub fn step_embed_call<'h>(
    heap: &'h mut Heap,
    program: &Program,
    persistent: &mut SessionPersistentState,
    suspended: &mut Option<Box<SuspendedSessionEval>>,
    slice_fuel: u64,
    host: &'h mut dyn EmbedHostBridge,
) -> EmbedCallStep {
    let Some(state) = suspended.take() else {
        return EmbedCallStep::Finished(ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::UnsupportedOperation(
                "no active embedded call to step",
            )),
            stdout: String::new(),
            stderr: String::new(),
        });
    };
    let (mut machine, mut phase, rollback_module, prev_alloc_module) =
        Machine::from_suspended(heap, program, None, *state);
    machine.embed_host = Some(host);
    let fuel_before = machine.fuel;
    let slice_res = machine.run_slice(slice_fuel);
    let fuel_used = fuel_before.saturating_sub(machine.fuel);

    let finished_result: Option<Result<LanguageExit, Error>> = match slice_res {
        Ok(SliceExit::Yielded) => {
            return pause_embed_machine(
                machine,
                phase,
                rollback_module,
                prev_alloc_module,
                suspended,
                false,
                fuel_used,
            );
        }
        Ok(SliceExit::Idle) => {
            return pause_embed_machine(
                machine,
                phase,
                rollback_module,
                prev_alloc_module,
                suspended,
                true,
                fuel_used,
            );
        }
        Ok(SliceExit::Completed(exit)) => match &mut phase {
            EvalCompletionPhase::PhraseAwait { awaiting, .. } if !*awaiting => match exit {
                LanguageExit::Success(val) => match machine.is_awaitable_task(&val) {
                    Ok(true) => {
                        *awaiting = true;
                        machine.scratch.extend([val, Value::Unit]);
                        match machine.await_task_fresh(Destination::Top) {
                            Ok(()) => {
                                let remaining = slice_fuel.saturating_sub(fuel_used);
                                if remaining == 0 {
                                    return pause_embed_machine(
                                        machine,
                                        phase,
                                        rollback_module,
                                        prev_alloc_module,
                                        suspended,
                                        false,
                                        fuel_used,
                                    );
                                }
                                let before2 = machine.fuel;
                                match machine.run_slice(remaining) {
                                    Ok(SliceExit::Yielded) => {
                                        let used =
                                            fuel_used.saturating_add(before2.saturating_sub(machine.fuel));
                                        return pause_embed_machine(
                                            machine,
                                            phase,
                                            rollback_module,
                                            prev_alloc_module,
                                            suspended,
                                            false,
                                            used,
                                        );
                                    }
                                    Ok(SliceExit::Idle) => {
                                        let used =
                                            fuel_used.saturating_add(before2.saturating_sub(machine.fuel));
                                        return pause_embed_machine(
                                            machine,
                                            phase,
                                            rollback_module,
                                            prev_alloc_module,
                                            suspended,
                                            true,
                                            used,
                                        );
                                    }
                                    Ok(SliceExit::Completed(exit2)) => Some(Ok(exit2)),
                                    Err(err) => Some(Err(err)),
                                }
                            }
                            Err(err) => Some(Err(err)),
                        }
                    }
                    Ok(false) => Some(Ok(LanguageExit::Success(val))),
                    Err(err) => {
                        let _ = machine.heap.drop_value(val);
                        Some(Err(err))
                    }
                },
                LanguageExit::Failure(cause) => Some(Ok(LanguageExit::Failure(cause))),
            },
            _ => Some(Ok(exit)),
        },
        Err(err) => Some(Err(err)),
    };

    drop_phase_roots(machine.heap, phase);
    let outcome = machine.finish_session(finished_result.expect("finished result"), persistent);
    machine.heap.restore_allocation_module(prev_alloc_module);
    EmbedCallStep::Finished(ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    })
}

pub fn has_pending_embed_host_task(suspended: &SuspendedSessionEval, task_id: u64) -> bool {
    !HostWakeHub::is_native_id(task_id) && suspended.pending_host_tasks.contains_key(&task_id)
}

pub fn list_pending_embed_host_tasks(suspended: &SuspendedSessionEval) -> Vec<u64> {
    suspended
        .pending_host_tasks
        .keys()
        .copied()
        .filter(|&id| !HostWakeHub::is_native_id(id))
        .collect()
}

pub fn wake_embed_host_task(
    heap: &mut Heap,
    program: &Program,
    suspended: &mut Option<Box<SuspendedSessionEval>>,
    task_id: u64,
    value: Value,
) -> Result<bool, Error> {
    let Some(state) = suspended.take() else {
        heap.drop_value(value)?;
        return Ok(false);
    };
    let (mut machine, phase, rollback_module, prev_alloc_module) =
        Machine::from_suspended(heap, program, None, *state);
    let result = machine.wake_embed_host_task_inner(task_id, value);
    *suspended = Some(Box::new(machine.into_suspended(
        phase,
        rollback_module,
        prev_alloc_module,
    )));
    result
}

pub fn fail_embed_host_task(
    heap: &mut Heap,
    program: &Program,
    suspended: &mut Option<Box<SuspendedSessionEval>>,
    task_id: u64,
    error: Value,
) -> Result<bool, Error> {
    let Some(state) = suspended.take() else {
        heap.drop_value(error)?;
        return Ok(false);
    };
    let (mut machine, phase, rollback_module, prev_alloc_module) =
        Machine::from_suspended(heap, program, None, *state);
    let result = machine.fail_embed_host_task_inner(task_id, error);
    *suspended = Some(Box::new(machine.into_suspended(
        phase,
        rollback_module,
        prev_alloc_module,
    )));
    result
}

/// Ends a call the host gives up. Its finalizers run and may call `host`,
/// which must not suspend: nothing would wake the call again.
pub fn abandon_embed_call<'h>(
    heap: &'h mut Heap,
    program: &Program,
    persistent: &mut SessionPersistentState,
    state: SuspendedSessionEval,
    host: &'h mut dyn EmbedHostBridge,
) -> ExecutionReport {
    let (mut machine, phase, _rollback_module, prev_alloc_module) =
        Machine::from_suspended(heap, program, None, state);
    machine.embed_host = Some(host);
    machine.debug = None;
    machine.idle_yield = None;
    machine.yield_on_idle = false;
    let mut catch_roots = Vec::new();
    for (id, task) in mem::take(&mut machine.pending_host_tasks) {
        machine.host_services.wake_hub().cancel(id);
        machine.tell_embed_host_cancelled(id);
        if let Some(rec) = machine.fiber_table.get_mut(&task.fiber)
            && matches!(rec.parked, Some(ParkReason::HostTask { .. }))
        {
            rec.parked = None;
        }
        catch_roots.extend(task.catch_fn);
    }
    let _ = machine.heap.drop_values(catch_roots);
    drop_phase_roots(machine.heap, phase);
    let unwind_res = machine
        .begin_sandbox_unwind(SandboxAbort::Abandoned)
        .and_then(|()| machine.run());
    let outcome = machine.finish_session(unwind_res, persistent);
    machine.heap.restore_allocation_module(prev_alloc_module);
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}

impl Machine<'_, '_> {
    fn pending_host_task_ids(&self) -> Vec<u64> {
        self.pending_host_tasks
            .keys()
            .copied()
            .filter(|&id| !HostWakeHub::is_native_id(id))
            .collect()
    }

    fn tell_embed_host_cancelled(&mut self, task_id: u64) {
        if !HostWakeHub::is_native_id(task_id)
            && let Some(host) = self.embed_host.as_deref_mut()
        {
            host.cancelled(task_id);
        }
    }

    fn next_timer_delay_ns(&self) -> Option<u64> {
        self.timers
            .first_key_value()
            .map(|(&(deadline_ns, _), _)| deadline_ns.saturating_sub(self.virtual_now_ns))
    }

    fn embed_host_call(
        &mut self,
        binding: Local,
        spec: &ForeignCallSpec,
        args: &[Local],
    ) -> Result<(), Error> {
        let from = spec.from.as_deref().unwrap_or("host");
        self.stage(args.iter().copied())?;
        let catch_fn = if spec.has_catch {
            self.scratch.pop()
        } else {
            None
        };
        let Some(bridge) = self.embed_host.as_deref_mut() else {
            if let Some(cf) = catch_fn {
                self.heap.drop_value(cf)?;
            }
            self.release_operands()?;
            return Err(Error::UnboundHostFunction {
                from: from.to_owned(),
                name: spec.name.clone(),
            });
        };
        let user_args = self.scratch.get(spec.dicts..).unwrap_or(&[]);
        let invoke_res = bridge.invoke(self.heap, spec, user_args);
        let release_res = self.release_operands();
        let outcome = match (invoke_res, release_res) {
            (Ok(outcome), Ok(())) => outcome,
            (Err(err), _) => {
                if let Some(cf) = catch_fn {
                    let _ = self.heap.drop_value(cf);
                }
                return Err(err);
            }
            (Ok(outcome), Err(err)) => {
                if let Some(cf) = catch_fn {
                    let _ = self.heap.drop_value(cf);
                }
                if let EmbedHostResult::Ready(v) | EmbedHostResult::TypedError(v) = outcome {
                    let _ = self.heap.drop_value(v);
                }
                return Err(err);
            }
        };
        match outcome {
            EmbedHostResult::Ready(val) => {
                if let Some(cf) = catch_fn
                    && let Err(err) = self.heap.drop_value(cf)
                {
                    let _ = self.heap.drop_value(val);
                    return Err(err);
                }
                let final_val = if spec.adapter.result.unit {
                    self.heap.drop_value(val)?;
                    Value::Unit
                } else {
                    val
                };
                self.store(binding, final_val)
            }
            EmbedHostResult::TypedError(err_val) => {
                if let Some(cf) = catch_fn {
                    self.scratch.extend([cf, err_val]);
                    self.apply_fresh(Destination::RaiseFromCatch)
                } else {
                    self.scratch.push(err_val);
                    self.raise_ordinary()
                }
            }
            EmbedHostResult::Suspend(task_id) => {
                if self.pending_host_tasks.contains_key(&task_id) {
                    if let Some(cf) = catch_fn {
                        let _ = self.heap.drop_value(cf);
                    }
                    return Err(Error::HostCall(format!(
                        "duplicate pending host task id {task_id}"
                    )));
                }
                self.pending_host_tasks.insert(
                    task_id,
                    KPendingHostTask {
                        fiber: self.active_fiber,
                        binding,
                        catch_fn,
                        plugin_wait: None,
                    },
                );
                self.park_current(ParkReason::HostTask { id: task_id })
            }
            EmbedHostResult::Fault(msg) => {
                if let Some(cf) = catch_fn {
                    let _ = self.heap.drop_value(cf);
                }
                Err(Error::HostCall(msg))
            }
        }
    }

    fn wake_embed_host_task_inner(&mut self, task_id: u64, value: Value) -> Result<bool, Error> {
        let Some(pending) = self.pending_host_tasks.remove(&task_id) else {
            self.heap.drop_value(value)?;
            return Ok(false);
        };
        if let Some(cf) = pending.catch_fn
            && let Err(err) = self.heap.drop_value(cf)
        {
            let _ = self.heap.drop_value(value);
            return Err(err);
        }
        let still_parked = self.fiber_table.get(&pending.fiber).is_some_and(|rec| {
            matches!(rec.parked, Some(ParkReason::HostTask { id }) if id == task_id)
        });
        if !still_parked {
            self.heap.drop_value(value)?;
            return Ok(true);
        }
        self.wake_fiber_with_value(pending.fiber, pending.binding, value)?;
        Ok(true)
    }

    fn fail_embed_host_task_inner(&mut self, task_id: u64, error: Value) -> Result<bool, Error> {
        let Some(pending) = self.pending_host_tasks.remove(&task_id) else {
            self.heap.drop_value(error)?;
            return Ok(false);
        };
        let still_parked = self.fiber_table.get(&pending.fiber).is_some_and(|rec| {
            matches!(rec.parked, Some(ParkReason::HostTask { id }) if id == task_id)
        });
        if !still_parked {
            if let Some(cf) = pending.catch_fn {
                let _ = self.heap.drop_value(cf);
            }
            self.heap.drop_value(error)?;
            return Ok(true);
        }
        if let Some(cf) = pending.catch_fn {
            if let Some(rec) = self.fiber_table.get_mut(&pending.fiber) {
                rec.parked = None;
            }
            if pending.fiber == self.active_fiber {
                self.scratch.extend([cf, error]);
                self.apply_fresh(Destination::RaiseFromCatch)?;
                self.run_queue.push_back(pending.fiber);
            } else {
                let caller = self.active_fiber;
                self.switch_to_fiber(pending.fiber);
                self.scratch.extend([cf, error]);
                let res = self.apply_fresh(Destination::RaiseFromCatch);
                self.switch_to_fiber(caller);
                res?;
                self.run_queue.push_back(pending.fiber);
            }
            return Ok(true);
        }
        let mut wake_fuel = self.fuel.max(16);
        let cause_res = self.heap.cause(&[Reason::Fail(&error)], &mut wake_fuel);
        let drop_res = self.heap.drop_value(error);
        let cause = cause_res?;
        drop_res?;
        self.wake_fiber_with_failure(pending.fiber, cause)?;
        Ok(true)
    }
}
