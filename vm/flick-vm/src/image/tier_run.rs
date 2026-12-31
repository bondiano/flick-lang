//! Engine and native standalone execution of cold and warm [`VmImage`]s.

use std::slice;

use flick_core::ir::memory::Name;
use flick_vm_alloc::note_loaded;

use super::load::restore_standalone_persistent;
use super::{ImageError, PreparedImage, VmImage};
use crate::engine::native;
use crate::engine::{self, PrepareOpts, Prepared, RunStats, session as engine_session};
use crate::reference::{
    Error, ExecutionReport, Heap, HostMode, ProgramOutcome, SessionPersistentState,
    allocate_execution_id, shutdown_persistent_state,
};
use crate::runtime::Runtime;
use crate::sandbox::{
    SandboxConfig, SandboxError, check_program_capabilities, verify_bytecode, verify_image_contents,
};
use crate::stdlib::ConsoleSink;

/// Executes `entry` in a standalone [`VmImage`] (cold or warm) using the `main`
/// protocol on the Engine, streaming console writes to `console_sink`.
pub fn execute_image_main_engine_with_sink(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
) -> Result<ExecutionReport, ImageError> {
    execute_image_main_bytecode(
        heap,
        image,
        entry,
        false,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
        None,
    )
}

/// Executes `entry` in a standalone [`VmImage`] (cold or warm) using the `main`
/// protocol with native code (Cranelift loops + pure regions over the Engine), streaming
/// console writes to `console_sink`. With `fuel` of `u64::MAX` the program starts at
/// once, and another thread compiles the functions it calls often.
pub fn execute_image_main_native_with_sink(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
) -> Result<ExecutionReport, ImageError> {
    execute_image_main_bytecode(
        heap,
        image,
        entry,
        true,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
        None,
    )
}

/// Executes `entry` in a standalone [`VmImage`] (cold or warm) using the `main`
/// protocol on the Engine under `sandbox`, streaming console writes to `console_sink`.
pub fn execute_sandboxed_image_main_engine_with_sink(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, ImageError> {
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    execute_image_main_bytecode(
        heap,
        image,
        entry,
        false,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
        Some(sandbox),
    )
}

/// Executes `entry` in a standalone [`VmImage`] (cold or warm) using the `main`
/// protocol with native code under `sandbox`, streaming console writes to `console_sink`.
/// Without resource limits the program starts at once, and another thread compiles
/// the functions it calls often.
pub fn execute_sandboxed_image_main_native_with_sink(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, ImageError> {
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    execute_image_main_bytecode(
        heap,
        image,
        entry,
        true,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
        Some(sandbox),
    )
}

/// Executes `entry` in a standalone [`VmImage`] (cold or warm) using the `main`
/// protocol on the Engine under `sandbox`, streaming console writes to `console_sink`
/// and returning deterministic [`RunStats`].
pub fn execute_sandboxed_image_main_engine_with_sink_measured(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<(ExecutionReport, RunStats), ImageError> {
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    execute_image_main_bytecode_measured(
        heap,
        image,
        entry,
        false,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
        Some(sandbox),
    )
}

/// Executes `entry` in a standalone [`VmImage`] (cold or warm) using the `main`
/// protocol with native code under `sandbox`, streaming console writes to `console_sink`
/// and returning deterministic [`RunStats`].
pub fn execute_sandboxed_image_main_native_with_sink_measured(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<(ExecutionReport, RunStats), ImageError> {
    let fuel = sandbox.limits.fuel.unwrap_or(u64::MAX);
    execute_image_main_bytecode_measured(
        heap,
        image,
        entry,
        true,
        fuel,
        host_mode,
        program_args,
        Some(console_sink),
        Some(sandbox),
    )
}

fn sandbox_error_to_vm_error(err: SandboxError) -> Error {
    match err {
        SandboxError::CapabilityDenied {
            capability,
            binding,
            ..
        } => Error::CapabilityDenied {
            capability,
            binding,
        },
        other => Error::VerificationFailed(other.to_string()),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal Engine standalone measured image runner"
)]
fn execute_image_main_bytecode_measured(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    use_native: bool,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> Result<(ExecutionReport, RunStats), ImageError> {
    crate::ensure_host_installed();
    image.verify_hashes()?;
    verify_image_contents(image)?;
    image.check_compiled_runtime(entry)?;
    if let Some(cfg) = sandbox
        && let Err(err) = check_program_capabilities(
            image.program(),
            Some(slice::from_ref(entry)),
            cfg.capabilities,
        )
    {
        return Ok((
            denied_report(err),
            RunStats::from_heap_only("engine", use_native, heap.stats()),
        ));
    }

    let is_warm = image.has_initialized_globals() || !image.heap.objects.is_empty();
    let bytecode = prepare_image_bytecode(image, entry, is_warm)?;
    let execution = allocate_execution_id();
    let persistent = restore_image_persistent(heap, image, is_warm, execution, sandbox)?;
    run_bytecode_measured(
        heap,
        bytecode,
        persistent,
        is_warm,
        execution,
        use_native,
        fuel,
        host_mode,
        program_args,
        console_sink,
        sandbox,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal measured runner of prepared code"
)]
fn run_bytecode_measured(
    heap: &mut Heap,
    bytecode: Prepared,
    mut persistent: SessionPersistentState,
    is_warm: bool,
    execution: usize,
    use_native: bool,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> Result<(ExecutionReport, RunStats), ImageError> {
    if use_native {
        let t2 = match native::compile_prepared(bytecode) {
            Ok(prepared) => prepared,
            Err(err) => {
                let _ = shutdown_persistent_state(heap, &mut persistent);
                return Err(ImageError::Vm(err.to_string()));
            }
        };
        Ok(engine::execute_prepared_main_with_persistent_measured(
            heap,
            &t2.bytecode,
            Some((&t2.loops, &t2.regions)),
            execution,
            &mut persistent,
            is_warm,
            fuel,
            host_mode,
            program_args,
            console_sink,
            sandbox,
        ))
    } else {
        Ok(engine::execute_prepared_main_with_persistent_measured(
            heap,
            &bytecode,
            None,
            execution,
            &mut persistent,
            is_warm,
            fuel,
            host_mode,
            program_args,
            console_sink,
            sandbox,
        ))
    }
}

/// Runs the `main` of a prepared image under `sandbox` as an ordinary image
/// runs, with native code when `use_native`.
pub fn execute_prepared_image(
    heap: &mut Heap,
    image: PreparedImage,
    use_native: bool,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, ImageError> {
    if let Some(report) = refuse_prepared(&image, sandbox)? {
        return Ok(report);
    }
    run_bytecode(
        heap,
        image.into_bytecode(),
        SessionPersistentState::default(),
        false,
        allocate_execution_id(),
        use_native,
        sandbox.limits.fuel.unwrap_or(u64::MAX),
        host_mode,
        program_args,
        Some(console_sink),
        Some(sandbox),
    )
}

/// Runs a prepared image as [`execute_prepared_image`] does, and counts what
/// the run does.
pub fn execute_prepared_image_measured(
    heap: &mut Heap,
    image: PreparedImage,
    use_native: bool,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<(ExecutionReport, RunStats), ImageError> {
    if let Some(report) = refuse_prepared(&image, sandbox)? {
        let stats = RunStats::from_heap_only("engine", use_native, heap.stats());
        return Ok((report, stats));
    }
    run_bytecode_measured(
        heap,
        image.into_bytecode(),
        SessionPersistentState::default(),
        false,
        allocate_execution_id(),
        use_native,
        sandbox.limits.fuel.unwrap_or(u64::MAX),
        host_mode,
        program_args,
        Some(console_sink),
        Some(sandbox),
    )
}

/// The report of a run that may not start, before any effect of the program.
fn refuse_prepared(
    image: &PreparedImage,
    sandbox: &SandboxConfig,
) -> Result<Option<ExecutionReport>, ImageError> {
    crate::ensure_host_installed();
    Runtime::compiled()
        .check_requirements(image.requirements())
        .map_err(|err| ImageError::Vm(err.to_string()))?;
    note_loaded();
    let denied = image.check_capabilities(sandbox.capabilities).err();
    Ok(denied.map(denied_report))
}

/// What a program that lacks a capability reports instead of a run.
fn denied_report(err: SandboxError) -> ExecutionReport {
    ExecutionReport {
        outcome: ProgramOutcome::Fault(sandbox_error_to_vm_error(err)),
        stdout: String::new(),
        stderr: String::new(),
    }
}

fn prepare_image_bytecode(
    image: &VmImage,
    entry: &Name,
    is_warm: bool,
) -> Result<Prepared, ImageError> {
    let bytecode = if is_warm {
        let extra_codes = image.heap.referenced_codes();
        // Pre-initialized/migrated globals in a warm image may differ from
        // their static initializers, so disable compile-time closed-dict
        // global folding while keeping all other Engine optimizations active.
        let opts = PrepareOpts {
            closed_dict_pool: false,
            ..PrepareOpts::all()
        };
        engine_session::prepare_session_with_opts(
            image.program(),
            entry,
            image.root_layer(),
            &extra_codes,
            opts,
        )
        .map_err(|err| ImageError::Vm(err.to_string()))?
    } else {
        match image.root_layer() {
            Some(root) => engine::prepare_rooted(image.program(), entry, root),
            None => engine::prepare(image.program(), entry),
        }
        .map_err(|err| ImageError::Vm(err.to_string()))?
    };
    verify_bytecode(&bytecode)
        .map_err(|err| ImageError::Sandbox(SandboxError::BytecodeVerification(err)))?;
    note_loaded();
    Ok(bytecode)
}

fn restore_image_persistent(
    heap: &mut Heap,
    image: &VmImage,
    is_warm: bool,
    execution: usize,
    sandbox: Option<&SandboxConfig>,
) -> Result<SessionPersistentState, ImageError> {
    if !is_warm {
        return Ok(SessionPersistentState::default());
    }
    let prev_limit = heap.byte_limit();
    if let Some(limit) = sandbox.and_then(|cfg| cfg.limits.heap_bytes) {
        heap.set_byte_limit(Some(limit));
    }
    let restored = restore_standalone_persistent(heap, image, execution).and_then(|mut st| {
        if let Err(err) = heap.check_byte_limit() {
            let _ = shutdown_persistent_state(heap, &mut st);
            return Err(ImageError::Vm(err.to_string()));
        }
        Ok(st)
    });
    heap.set_byte_limit(prev_limit);
    restored
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal Engine standalone image runner"
)]
fn execute_image_main_bytecode(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    use_native: bool,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> Result<ExecutionReport, ImageError> {
    crate::ensure_host_installed();
    image.verify_hashes()?;
    verify_image_contents(image)?;
    image.check_compiled_runtime(entry)?;
    if let Some(cfg) = sandbox
        && let Err(err) = check_program_capabilities(
            image.program(),
            Some(slice::from_ref(entry)),
            cfg.capabilities,
        )
    {
        return Ok(denied_report(err));
    }

    let is_warm = image.has_initialized_globals() || !image.heap.objects.is_empty();
    let bytecode = prepare_image_bytecode(image, entry, is_warm)?;
    let execution = allocate_execution_id();
    let persistent = restore_image_persistent(heap, image, is_warm, execution, sandbox)?;
    run_bytecode(
        heap,
        bytecode,
        persistent,
        is_warm,
        execution,
        use_native,
        fuel,
        host_mode,
        program_args,
        console_sink,
        sandbox,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal runner of prepared code"
)]
fn run_bytecode(
    heap: &mut Heap,
    bytecode: Prepared,
    mut persistent: SessionPersistentState,
    is_warm: bool,
    execution: usize,
    use_native: bool,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> Result<ExecutionReport, ImageError> {
    if use_native {
        let has_limits = fuel != u64::MAX || sandbox.is_some_and(|cfg| !cfg.limits.is_unlimited());
        let t2 = match native::compile_to_run(bytecode, has_limits) {
            Ok(prepared) => prepared,
            Err(err) => {
                let _ = shutdown_persistent_state(heap, &mut persistent);
                return Err(ImageError::Vm(err.to_string()));
            }
        };
        Ok(engine_session::execute_prepared_main_with_persistent(
            heap,
            &t2.bytecode,
            Some((&t2.loops, &t2.regions)),
            execution,
            &mut persistent,
            is_warm,
            fuel,
            host_mode,
            program_args,
            console_sink,
            sandbox,
        ))
    } else {
        Ok(engine_session::execute_prepared_main_with_persistent(
            heap,
            &bytecode,
            None,
            execution,
            &mut persistent,
            is_warm,
            fuel,
            host_mode,
            program_args,
            console_sink,
            sandbox,
        ))
    }
}
