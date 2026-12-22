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
    persistent: SessionPersistentState,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))] bridge: Option<
        &mut (dyn ForeignBridge + 'static),
    >,
) -> ExecutionReport {
    execute_image_main_with_bridge_inner(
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
        bridge,
        false,
    )
    .0
}

/// Instrumented variant of [`execute_image_main_with_bridge`] that also returns
/// native GPU execution counters when GPU operations ran.
#[cfg(not(target_arch = "wasm32"))]
#[expect(
    clippy::too_many_arguments,
    reason = "restored image and host execution inputs"
)]
pub fn execute_image_main_with_bridge_measured(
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
    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))] bridge: Option<
        &mut (dyn ForeignBridge + 'static),
    >,
) -> (ExecutionReport, Option<flick_vm_core::GpuRunStats>) {
    execute_image_main_with_bridge_inner(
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
        bridge,
        true,
    )
}

/// [`execute_image_main_with_bridge_measured`] without a bridge, for a caller
/// built without `ffi` whatever another crate asks of this one.
#[cfg(not(target_arch = "wasm32"))]
#[expect(
    clippy::too_many_arguments,
    reason = "restored image and host execution inputs"
)]
pub fn execute_image_main_measured(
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
) -> (ExecutionReport, GpuStatsSlot) {
    execute_image_main_with_bridge_measured(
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

#[cfg(not(target_arch = "wasm32"))]
type GpuStatsSlot = Option<flick_vm_core::GpuRunStats>;
#[cfg(target_arch = "wasm32")]
type GpuStatsSlot = ();

fn resolve_image_main_start<'a>(
    program: &Program,
    entry: &'a Name,
    root: Option<&'a Name>,
    sandbox: Option<&SandboxConfig>,
) -> Result<(&'a Name, MainStage), Error> {
    if let Some(cfg) = sandbox
        && let Err(err) =
            check_program_capabilities(program, Some(slice::from_ref(entry)), cfg.capabilities)
    {
        return Err(sandbox_error_to_vm_error(err));
    }
    memory::validate_program(program).map_err(Error::InvalidProgram)?;
    if !program.globals.iter().any(|g| &g.name == entry) {
        return Err(Error::UnknownGlobal(entry.clone()));
    }
    let Some(root_name) = root else {
        return Ok((entry, MainStage::Function));
    };
    if !program.globals.iter().any(|g| &g.name == root_name) {
        return Err(Error::UnknownGlobal(root_name.clone()));
    }
    Ok((
        root_name,
        MainStage::Root {
            main: entry.clone(),
            eager_inits: VecDeque::new(),
        },
    ))
}

#[expect(
    clippy::too_many_arguments,
    reason = "restored image and host execution inputs"
)]
fn execute_image_main_with_bridge_inner(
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
    measured: bool,
) -> (ExecutionReport, GpuStatsSlot) {
    #[cfg(not(target_arch = "wasm32"))]
    let no_gpu = None;
    #[cfg(target_arch = "wasm32")]
    let no_gpu = ();
    #[cfg(target_arch = "wasm32")]
    let _ = measured;
    let (start_entry, main_stage) = match resolve_image_main_start(program, entry, root, sandbox) {
        Ok(resolved) => resolved,
        Err(error) => {
            let _ = shutdown_persistent_state(heap, &mut persistent);
            return (
                ExecutionReport {
                    outcome: ProgramOutcome::Fault(error),
                    stdout: String::new(),
                    stderr: String::new(),
                },
                no_gpu,
            );
        }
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
    #[cfg(not(target_arch = "wasm32"))]
    if measured {
        machine.host_services.enable_gpu_timestamps();
    }
    machine.load_persistent(&mut persistent);
    let start_res = machine
        .link_native_ffi()
        .and_then(|()| machine.global(start_entry, None));
    let result = machine
        .handle_sandbox_step_result(start_res)
        .and_then(|()| machine.run());
    let outcome = machine.finish(result);
    #[cfg(not(target_arch = "wasm32"))]
    let gpu = if measured {
        machine.host_services.gpu_stats()
    } else {
        None
    };
    #[cfg(target_arch = "wasm32")]
    let gpu = ();
    (
        ExecutionReport {
            outcome,
            stdout: machine.stdout,
            stderr: machine.stderr,
        },
        gpu,
    )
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
