// Execution hooks for running restored VM images with pre-initialized globals,
// cells, and lazies while reusing `Machine`'s full teardown and main protocol.

/// Executes `entry` using the `main` protocol (optional root layer `root`,
/// optional apply to `Unit`, optional await) starting from pre-initialized
/// persistent state restored from a VM image. All persistent roots are owned
/// and released cleanly by `Machine::cleanup`.
#[allow(clippy::too_many_arguments)]
pub fn execute_main_with_persistent_state(
    heap: &mut Heap,
    program: &Program,
    execution: usize,
    entry: &Name,
    root: Option<&Name>,
    persistent: SessionPersistentState,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> ExecutionReport {
    execute_image_main_with_bridge(
        heap,
        program,
        execution,
        entry,
        root,
        persistent,
        fuel,
        host_mode,
        program_args,
        console_sink,
        sandbox,
        #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
        None,
    )
}

/// Reference main protocol with an optional host-supplied foreign bridge.
/// The caller checks the sandbox before creating a worker.
#[expect(
    clippy::too_many_arguments,
    reason = "restored image and host execution inputs"
)]
pub fn execute_image_main_with_bridge(
    heap: &mut Heap,
    program: &Program,
    execution: usize,
    entry: &Name,
    root: Option<&Name>,
    mut persistent: SessionPersistentState,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))] bridge: Option<
        &mut (dyn ForeignBridge + 'static),
    >,
) -> ExecutionReport {
    if let Some(cfg) = sandbox
        && let Err(err) =
            check_program_capabilities(program, Some(slice::from_ref(entry)), cfg.capabilities)
    {
        let _ = shutdown_persistent_state(heap, &mut persistent);
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(sandbox_error_to_vm_error(err)),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    if let Err(error) = memory::validate_program(program) {
        let _ = shutdown_persistent_state(heap, &mut persistent);
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::InvalidProgram(error)),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    if !program.globals.iter().any(|g| &g.name == entry) {
        let _ = shutdown_persistent_state(heap, &mut persistent);
        return ExecutionReport {
            outcome: ProgramOutcome::Fault(Error::UnknownGlobal(entry.clone())),
            stdout: String::new(),
            stderr: String::new(),
        };
    }
    let (start_entry, main_stage) = if let Some(root_name) = root {
        if !program.globals.iter().any(|g| &g.name == root_name) {
            let _ = shutdown_persistent_state(heap, &mut persistent);
            return ExecutionReport {
                outcome: ProgramOutcome::Fault(Error::UnknownGlobal(root_name.clone())),
                stdout: String::new(),
                stderr: String::new(),
            };
        }
        (
            root_name,
            MainStage::Root {
                main: entry.clone(),
                eager_inits: VecDeque::new(),
            },
        )
    } else {
        (entry, MainStage::Function)
    };
    let mut machine = Machine::new(heap, program, execution, vec![], fuel, main_stage);
    machine.host_mode = host_mode;
    machine.program_args = program_args;
    machine.console_sink = console_sink;
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    {
        machine.bridge = bridge;
    }
    if let Some(cfg) = sandbox {
        machine.configure_sandbox(cfg);
    }
    machine.load_persistent(&mut persistent);
    let start_res = machine
        .link_native_ffi()
        .and_then(|()| machine.global(start_entry, None));
    let result = machine
        .handle_sandbox_step_result(start_res)
        .and_then(|()| machine.run());
    let outcome = machine.finish(result);
    ExecutionReport {
        outcome,
        stdout: machine.stdout,
        stderr: machine.stderr,
    }
}

/// Executes `entry` with `arguments` starting from pre-initialized persistent
/// state restored from a VM image. All persistent roots are owned and released
/// cleanly by `Machine::cleanup`.
#[allow(clippy::too_many_arguments)]
pub fn execute_program_with_persistent_state(
    heap: &mut Heap,
    program: &Program,
    execution: usize,
    entry: &Name,
    arguments: Vec<Value>,
    mut persistent: SessionPersistentState,
    fuel: u64,
    host_mode: HostMode,
) -> ExecutionReport {
    let arguments = match prepare_arguments(heap, program, entry, arguments) {
        Ok(arguments) => arguments,
        Err(error) => {
            let _ = shutdown_persistent_state(heap, &mut persistent);
            return ExecutionReport {
                outcome: ProgramOutcome::Fault(error),
                stdout: String::new(),
                stderr: String::new(),
            };
        }
    };
    let mut machine = Machine::new(heap, program, execution, arguments, fuel, MainStage::Done);
    machine.host_mode = host_mode;
    machine.load_persistent(&mut persistent);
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
