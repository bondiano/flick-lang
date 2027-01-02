// Stage 4A host execution entrypoints.

/// Runs the main apply/await protocol using the chosen [`HostMode`].
pub fn execute_main_program_outcome_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
) -> ExecutionReport {
    execute_main_program_outcome_with_args(heap, program, entry, fuel, host_mode, Vec::new())
}

/// Runs the main apply/await protocol with forwarded CLI `program_args`.
pub fn execute_main_program_outcome_with_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> ExecutionReport {
    execute_with_host_and_args(
        heap,
        program,
        entry,
        vec![],
        fuel,
        MainStage::Function,
        host_mode,
        program_args,
        None,
    )
}

/// Runs the main apply/await protocol with forwarded CLI `program_args`,
/// streaming console writes directly to `console_sink` in execution order.
pub fn execute_main_program_outcome_with_sink(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
) -> ExecutionReport {
    execute_with_host_and_args(
        heap,
        program,
        entry,
        vec![],
        fuel,
        MainStage::Function,
        host_mode,
        program_args,
        Some(console_sink),
    )
}

/// [`execute_rooted_main_program_outcome`] with the chosen [`HostMode`].
pub fn execute_rooted_main_program_outcome_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
) -> ExecutionReport {
    execute_rooted_main_program_outcome_with_args(
        heap,
        program,
        entry,
        root,
        fuel,
        host_mode,
        Vec::new(),
    )
}

/// [`execute_rooted_main_program_outcome`] with forwarded CLI `program_args`.
pub fn execute_rooted_main_program_outcome_with_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> ExecutionReport {
    execute_rooted_main_with_sink_opt(heap, program, entry, root, fuel, host_mode, program_args, None)
}

/// [`execute_rooted_main_program_outcome_with_args`] streaming console writes
/// directly to `console_sink` in execution order.
#[expect(clippy::too_many_arguments, reason = "public execution entrypoint")]
pub fn execute_rooted_main_program_outcome_with_sink(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
) -> ExecutionReport {
    execute_rooted_main_with_sink_opt(
        heap,
        program,
        entry,
        root,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
    )
}

#[expect(clippy::too_many_arguments, reason = "internal execution helper")]
fn execute_rooted_main_with_sink_opt(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> ExecutionReport {
    if !program.globals.iter().any(|global| &global.name == entry) {
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::UnknownGlobal(entry.clone())),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    execute_with_host_and_args(
        heap,
        program,
        root,
        vec![],
        fuel,
        MainStage::Root {
            main: entry.clone(),
            eager_inits: VecDeque::new(),
        },
        host_mode,
        program_args,
        console_sink,
    )
}

/// Runs the main apply/await protocol with an explicit [`HostBridge`].
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub fn execute_main_program_outcome_with_bridge(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    bridge: &mut (dyn ForeignBridge + 'static),
) -> ExecutionReport {
    execute_with_host_and_bridge(
        heap,
        program,
        entry,
        vec![],
        fuel,
        MainStage::Function,
        host_mode,
        Some(bridge),
    )
}

/// [`execute_rooted_main_program_outcome`] with an explicit [`HostBridge`].
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub fn execute_rooted_main_program_outcome_with_bridge(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    bridge: &mut (dyn ForeignBridge + 'static),
) -> ExecutionReport {
    execute_main_with_bridge_and_inits(
        heap,
        program,
        entry,
        Some(root),
        &[],
        fuel,
        host_mode,
        bridge,
    )
}

/// Executes `entry` with optional root layer, optional entry-module eager
/// top-level initializers, and an explicit [`HostBridge`].
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
#[expect(clippy::too_many_arguments, reason = "explicit bridge main runner")]
pub fn execute_main_with_bridge_and_inits(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    eager_inits: &[Name],
    fuel: u64,
    host_mode: HostMode,
    bridge: &mut (dyn ForeignBridge + 'static),
) -> ExecutionReport {
    if !program.globals.iter().any(|global| &global.name == entry) {
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::UnknownGlobal(entry.clone())),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    let mut pending: VecDeque<Name> = eager_inits
        .iter()
        .filter(|name| program.globals.iter().any(|g| &g.name == *name))
        .cloned()
        .collect();
    if let Some(root) = root {
        execute_with_host_and_bridge(
            heap,
            program,
            root,
            vec![],
            fuel,
            MainStage::Root {
                main: entry.clone(),
                eager_inits: pending,
            },
            host_mode,
            Some(bridge),
        )
    } else if let Some(first) = pending.pop_front() {
        execute_with_host_and_bridge(
            heap,
            program,
            &first,
            vec![],
            fuel,
            MainStage::EagerInit {
                pending,
                main: entry.clone(),
            },
            host_mode,
            Some(bridge),
        )
    } else {
        execute_with_host_and_bridge(
            heap,
            program,
            entry,
            vec![],
            fuel,
            MainStage::Function,
            host_mode,
            Some(bridge),
        )
    }
}

fn execute_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    main_stage: MainStage,
    host_mode: HostMode,
) -> ExecutionReport {
    execute_with_host_and_args(
        heap,
        program,
        entry,
        arguments,
        fuel,
        main_stage,
        host_mode,
        Vec::new(),
        None,
    )
}

#[expect(clippy::too_many_arguments, reason = "internal execution entrypoint")]
fn execute_with_host_and_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    main_stage: MainStage,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> ExecutionReport {
    let arguments = match prepare_arguments(heap, program, entry, arguments) {
        Ok(arguments) => arguments,
        Err(error) => {
            return ExecutionReport {
                outcome: ProgramOutcome::Fault(error),
                stdout: String::new(),
                stderr: String::new(),
            };
        }
    };
    let execution = next_execution_id();
    let mut machine = Machine::new(heap, program, execution, arguments, fuel, main_stage);
    machine.host_mode = host_mode;
    machine.program_args = program_args;
    machine.console_sink = console_sink;
    let result = machine
        .link_native_ffi()
        .and_then(|()| machine.global(entry, None))
        .and_then(|()| machine.run());
    let outcome = machine.finish(result);
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
#[expect(clippy::too_many_arguments, reason = "internal execution entrypoint")]
fn execute_with_host_and_bridge(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    main_stage: MainStage,
    host_mode: HostMode,
    bridge: Option<&mut (dyn ForeignBridge + 'static)>,
) -> ExecutionReport {
    let arguments = match prepare_arguments(heap, program, entry, arguments) {
        Ok(arguments) => arguments,
        Err(error) => {
            return ExecutionReport {
                outcome: ProgramOutcome::Fault(error),
                stdout: String::new(),
                stderr: String::new(),
            };
        }
    };
    let execution = next_execution_id();
    let mut machine = Machine::new(heap, program, execution, arguments, fuel, main_stage);
    machine.host_mode = host_mode;
    machine.bridge = bridge;
    let result = machine
        .link_native_ffi()
        .and_then(|()| machine.global(entry, None))
        .and_then(|()| machine.run());
    let outcome = machine.finish(result);
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}

impl<'p, 'h> Machine<'p, 'h> {
    fn new(
        heap: &'h mut Heap,
        program: &'p Program,
        execution: usize,
        arguments: Vec<Value>,
        fuel: u64,
        main_stage: MainStage,
    ) -> Self {
        let mut fiber_table = flick_vm_core::IdMap::new();
        fiber_table.insert(1, FiberRecord::root());
        Self {
            heap,
            program,
            execution,
            globals: BTreeMap::new(),
            cells: Vec::new(),
            lazies: Vec::new(),
            owners: vec![OwnerState::default()],
            current_owner: 0,
            current_evidence: None,
            frames: Vec::new(),
            activations: flick_vm_core::IdMap::new(),
            providers: flick_vm_core::IdMap::new(),
            segments: flick_vm_core::IdMap::new(),
            continuations: flick_vm_core::IdMap::new(),
            generators: flick_vm_core::IdMap::new(),
            invocations: flick_vm_core::IdMap::new(),
            discard: None,
            ready: None,
            next_handler: 0,
            arguments: arguments.into(),
            scratch: Vec::new(),
            pending: None,
            failure: None,
            failure_elected: false,
            recoveries: flick_vm_core::IdMap::new(),
            next_recovery: 0,
            pending_handler: None,
            top: None,
            stdout: String::new(),
            stderr: String::new(),
            program_args: Vec::new(),
            host_services: HostServices::new(),
            fuel,
            main_stage,
            root: None,
            active_fiber: 1,
            next_fiber: 2,
            quantum: FIBER_QUANTUM,
            parked_fibers: flick_vm_core::IdMap::new(),
            fiber_table,
            run_queue: VecDeque::new(),
            virtual_now_ns: DEFAULT_VIRTUAL_NOW_NS,
            test_clock_mode: false,
            test_clock_waiter: None,
            timers: flick_vm_core::KeyedSlab::new(),
            next_timer: 0,
            deferreds: flick_vm_core::IdMap::new(),
            next_deferred: 0,
            coords: flick_vm_core::IdMap::new(),
            next_coord: 0,
            fiber_groups: flick_vm_core::IdMap::new(),
            next_group: 0,
            memo_maps: flick_vm_core::IdMap::new(),
            next_memo: 0,
            cached_cells: flick_vm_core::IdMap::new(),
            next_cached: 0,
            isaac_rngs: flick_vm_core::IdMap::new(),
            next_rng: 0,
            closing_scopes: flick_vm_core::IdMap::new(),
            pending_provides: flick_vm_core::IdMap::new(),
            next_provide: 0,
            pending_resume_close: None,
            pending_provide_result: None,
            pending_layer_build: None,
            inherited_services: Vec::new(),
            inherited_tail_ops: Vec::new(),
            inherited_from: InheritedFrom::default(),
            lazy_waiters: flick_vm_core::KeyedSlab::new(),
            fiber_refs: flick_vm_core::StringMap::new(),
            mask_depth: 0,
            interrupt_requested: None,
            seeded_random: None,
            root_defects: Vec::new(),
            runtime_fibers_started: 0,
            host_mode: HostMode::Deterministic,
            #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
            bridge: None,
            host_callbacks: None,
            console_sink: None,
            foreign: ForeignState::default(),
            external_interrupt: None,
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            test_wall_deadline: None,
            yield_on_idle: false,
            idle_yield: None,
            sandbox: SandboxRuntime::default(),
            trace: None,
            debug: None,
            plugins: None,
            native_ffi: LinkedFfi::empty(),
            #[cfg(not(target_arch = "wasm32"))]
            embed_host: None,
            pending_host_tasks: BTreeMap::new(),
        }
    }
}
