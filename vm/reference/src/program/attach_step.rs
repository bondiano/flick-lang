// Cooperative safe-point `main` runner over `SuspendedSessionEval` for VM REPL attach.

/// Result of advancing a [`SuspendedMainReference`] execution by one cooperative slice.
#[derive(Debug)]
pub enum MainReferenceSliceResult {
    /// Slice budget exhausted with runnable work remaining.
    Running,
    /// All fibers are parked on host bridge events or timers; safe point is immediately available.
    Idle,
    /// `main` finished or faulted.
    Finished(ExecutionReport),
}

/// Owned, `'static` paused Reference `main` execution that synchronizes initialized
/// globals, cells, and lazies with [`SessionPersistentState`] at every safe point
/// and supports `HostBridge` callback hot-swapping.
pub struct SuspendedMainReference {
    state: Option<Box<SuspendedSessionEval>>,
    initializing_globals: Vec<Name>,
    sandbox_config: SandboxConfig,
}

impl SuspendedMainReference {
    #[must_use]
    pub fn pinned_codes(&self) -> BTreeSet<CodeId> {
        self.state
            .as_deref()
            .map_or_default(SuspendedSessionEval::pinned_codes)
    }

    /// Summarizes live OS host resources owned by this suspended `main` task.
    #[must_use]
    pub fn active_host_resources(&self) -> Vec<(String, String, String)> {
        self.state
            .as_deref()
            .map_or_default(|state| state.host_services.active_resource_summaries())
    }

    /// Where the task keeps its debugger, while it has frames.
    pub fn debug_slot(&mut self) -> Option<&mut Option<Box<DebugRun>>> {
        self.state.as_deref_mut().map(|state| &mut state.debug)
    }

    #[must_use]
    pub fn debug_run(&self) -> Option<&DebugRun> {
        self.state.as_deref()?.debug.as_deref()
    }

    #[must_use]
    pub fn debug_snapshot(
        &self,
        heap: &Heap,
        program: &Program,
        frame: usize,
        limited_fuel: bool,
    ) -> Option<DebugSnapshot> {
        let state = self.state.as_deref()?;
        Some(state.debug_snapshot(heap, program, frame, limited_fuel))
    }

    /// Hands the native HTTP servers of this `main` the new values of swapped
    /// handler bindings.
    pub fn relink_host_handlers(
        &mut self,
        heap: &mut Heap,
        relinks: &[(ClosureParts, Value)],
    ) -> Result<(), Error> {
        self.state
            .as_deref_mut()
            .map_or(Ok(()), |state| state.host_services.relink_http_handlers(heap, relinks))
    }

    /// Updates any `HostBridge` callback slots registered directly from a top-level
    /// global binding when that binding is hot-swapped at a safe point.
    pub fn update_swapped_callbacks(
        &mut self,
        heap: &mut Heap,
        swapped: &[(Name, Value)],
    ) -> Result<(), Error> {
        #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
        {
            let Some(state) = self.state.as_deref_mut() else {
                return Ok(());
            };
            for (target_name, new_val) in swapped {
                let matching: Vec<(u64, usize)> = state
                    .foreign
                    .cb_globals
                    .iter()
                    .filter_map(|(&cb_id, (gname, arity))| {
                        (gname == target_name).then_some((cb_id, *arity))
                    })
                    .collect();
                for (cb_id, arity) in matching {
                    let dup_val = heap.dup(&new_val.representation())?;
                    state.foreign.cb_by_obj.retain(|_, &mut v| v != cb_id);
                    if let Value::Object(tok) = &dup_val {
                        state.foreign.cb_by_obj.insert((tok.id(), arity), cb_id);
                    }
                    if let Some(old_val) = state.foreign.callbacks.insert(cb_id, dup_val) {
                        heap.drop_value(old_val)?;
                    }
                }
            }
        }
        #[cfg(not(all(feature = "ffi", not(target_arch = "wasm32"))))]
        let _ = (&self.state, heap, swapped);
        Ok(())
    }
}

/// Starts a cooperative Reference `main` execution (with optional `root` layer `Σ₀`
/// and `HostBridge` eager top-level initialization) ready for safe-point stepping.
#[expect(clippy::too_many_arguments, reason = "cooperative main setup inputs")]
#[cfg_attr(
    not(all(feature = "ffi", not(target_arch = "wasm32"))),
    expect(
        clippy::needless_pass_by_value,
        reason = "consumed by machine.bridge when ffi feature is enabled"
    )
)]
pub fn start_main_reference<'h>(
    heap: &'h mut Heap,
    program: &Program,
    execution: usize,
    persistent: &mut SessionPersistentState,
    entry: &Name,
    root: Option<&Name>,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    external_interrupt: Option<Arc<AtomicBool>>,
    sandbox: &SandboxConfig,
    bridge: Option<&'h mut (dyn ForeignBridge + 'static)>,
    console_sink: Option<&'h mut (dyn ConsoleSink + 'static)>,
    host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
) -> Result<SuspendedMainReference, Box<ExecutionReport>> {
    if !program.globals.iter().any(|g| &g.name == entry) {
        return Err(Box::new(ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::UnknownGlobal(entry.clone())),
            stdout: String::new(),
            stderr: String::new(),
        }));
    }
    let mut eager_inits: VecDeque<Name> = if bridge.is_some() {
        program
            .globals
            .iter()
            .filter(|g| g.name.module == entry.module && g.name != *entry)
            .map(|g| g.name.clone())
            .collect()
    } else {
        VecDeque::new()
    };
    let (start_name, main_stage) = if let Some(root_name) = root {
        if !program.globals.iter().any(|g| &g.name == root_name) {
            return Err(Box::new(ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::UnknownGlobal(root_name.clone())),
                stdout: String::new(),
                stderr: String::new(),
            }));
        }
        (
            root_name.clone(),
            MainStage::Root {
                main: entry.clone(),
                eager_inits,
            },
        )
    } else if let Some(first) = eager_inits.pop_front() {
        (
            first,
            MainStage::EagerInit {
                pending: eager_inits,
                main: entry.clone(),
            },
        )
    } else {
        (entry.clone(), MainStage::Function)
    };

    let mut machine = Machine::new(heap, program, execution, Vec::new(), fuel, main_stage);
    machine.host_mode = host_mode;
    machine.program_args = program_args;
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    {
        machine.bridge = bridge;
    }
    #[cfg(not(all(feature = "ffi", not(target_arch = "wasm32"))))]
    let _ = bridge;
    machine.console_sink = console_sink;
    machine.host_callbacks = host_callbacks;
    machine.external_interrupt = external_interrupt;
    machine.yield_on_idle = true;
    machine.configure_sandbox(sandbox);
    machine.load_persistent(persistent);

    if let Err(err) = machine
        .link_native_ffi()
        .and_then(|()| machine.global(&start_name, None))
    {
        let outcome = machine.finish_session(Err(err), persistent);
        return Err(Box::new(ExecutionReport {
            outcome,
            stdout: machine.stdout,
            stderr: machine.stderr,
        }));
    }
    let initializing_globals = take_initializing_globals(&machine);
    machine.save_persistent(persistent);
    machine.restore_heap_limit();
    Ok(SuspendedMainReference {
        state: Some(Box::new(machine.into_suspended(
            EvalCompletionPhase::Direct,
            None,
            None,
        ))),
        initializing_globals,
        sandbox_config: sandbox.clone(),
    })
}

/// Advances a [`SuspendedMainReference`] by up to `max_steps` VM steps, returning
/// immediately on `Idle` when waiting on `HostBridge` callbacks or live timers.
#[expect(clippy::too_many_arguments, reason = "cooperative main slice inputs")]
#[cfg_attr(
    not(all(feature = "ffi", not(target_arch = "wasm32"))),
    expect(
        clippy::needless_pass_by_value,
        reason = "consumed by machine.bridge when ffi feature is enabled"
    )
)]
pub fn step_main_reference<'h>(
    suspended: &mut SuspendedMainReference,
    heap: &'h mut Heap,
    program: &Program,
    persistent: &mut SessionPersistentState,
    max_steps: usize,
    bridge: Option<&'h mut (dyn ForeignBridge + 'static)>,
    console_sink: Option<&'h mut (dyn ConsoleSink + 'static)>,
    host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
) -> MainReferenceSliceResult {
    let Some(state) = suspended.state.take() else {
        return MainReferenceSliceResult::Finished(ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::UnsupportedOperation("no active main execution")),
            stdout: String::new(),
            stderr: String::new(),
        });
    };
    let (mut machine, phase, rollback_module, prev_alloc_module) =
        Machine::from_suspended(heap, program, host_callbacks, *state);
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    {
        machine.bridge = bridge;
    }
    #[cfg(not(all(feature = "ffi", not(target_arch = "wasm32"))))]
    let _ = bridge;
    machine.console_sink = console_sink;
    let saved_fuel = machine.fuel;
    machine.configure_sandbox(&suspended.sandbox_config);
    machine.fuel = saved_fuel;
    machine.load_persistent(persistent);
    if let Err(err) = machine.link_native_ffi() {
        let outcome = machine.finish_session(Err(err), persistent);
        return MainReferenceSliceResult::Finished(ExecutionReport {
            outcome,
            stdout: mem::take(&mut machine.stdout),
            stderr: mem::take(&mut machine.stderr),
        });
    }
    for name in mem::take(&mut suspended.initializing_globals) {
        machine.globals.entry(name).or_insert(None);
    }
    let fuel_before = machine.fuel;
    let slice_budget = u64::try_from(max_steps).unwrap_or(u64::MAX);
    match machine.run_slice(slice_budget) {
        Ok(SliceExit::Yielded) => {
            let steps_taken =
                usize::try_from(fuel_before.saturating_sub(machine.fuel)).unwrap_or(usize::MAX);
            suspended.initializing_globals = take_initializing_globals(&machine);
            machine.save_persistent(persistent);
            machine.restore_heap_limit();
            suspended.state = Some(Box::new(machine.into_suspended(
                phase,
                rollback_module,
                prev_alloc_module,
            )));
            let _ = steps_taken;
            MainReferenceSliceResult::Running
        }
        Ok(SliceExit::Idle) => {
            suspended.initializing_globals = take_initializing_globals(&machine);
            machine.save_persistent(persistent);
            machine.restore_heap_limit();
            suspended.state = Some(Box::new(machine.into_suspended(
                phase,
                rollback_module,
                prev_alloc_module,
            )));
            MainReferenceSliceResult::Idle
        }
        Ok(SliceExit::Completed(exit)) => {
            let outcome = machine.finish_session(Ok(exit), persistent);
            MainReferenceSliceResult::Finished(ExecutionReport {
                outcome,
                stdout: mem::take(&mut machine.stdout),
                stderr: mem::take(&mut machine.stderr),
            })
        }
        Err(err) => {
            let outcome = machine.finish_session(Err(err), persistent);
            MainReferenceSliceResult::Finished(ExecutionReport {
                outcome,
                stdout: mem::take(&mut machine.stdout),
                stderr: mem::take(&mut machine.stderr),
            })
        }
    }
}

/// Aborts an in-flight [`SuspendedMainReference`] cleanly and closes any open foreign bridge.
#[cfg_attr(
    not(all(feature = "ffi", not(target_arch = "wasm32"))),
    expect(
        clippy::needless_pass_by_value,
        reason = "consumed by machine.bridge when ffi feature is enabled"
    )
)]
pub fn abort_main_reference<'h>(
    mut suspended: SuspendedMainReference,
    heap: &'h mut Heap,
    program: &Program,
    bridge: Option<&'h mut (dyn ForeignBridge + 'static)>,
) -> Result<(), Error> {
    let Some(state) = suspended.state.take() else {
        return Ok(());
    };
    let (mut machine, phase, _rollback_module, _prev_alloc_module) =
        Machine::from_suspended(heap, program, None, *state);
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    {
        machine.bridge = bridge;
    }
    #[cfg(not(all(feature = "ffi", not(target_arch = "wasm32"))))]
    let _ = bridge;
    drop_phase_roots(machine.heap, phase);
    machine.cleanup()
}
