//! Engine and native standalone execution of cold and warm [`VmImage`]s.

use std::slice;

use flick_core::ir::memory::Name;

use super::load::{restore_standalone_persistent, verify_hashes};
use super::{ImageError, VmImage};
use crate::engine::native;
use crate::engine::{self, PrepareOpts, RunStats, session as engine_session};
use crate::reference::{
    Error, ExecutionReport, Heap, HostMode, ProgramOutcome, SessionPersistentState,
    allocate_execution_id, shutdown_persistent_state,
};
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
/// console writes to `console_sink`.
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
/// Without resource limits the program starts at once and enters its native
/// regions when a background thread has compiled them.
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
    verify_hashes(image)?;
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
            ExecutionReport {
                outcome: ProgramOutcome::Fault(sandbox_error_to_vm_error(err)),
                stdout: String::new(),
                stderr: String::new(),
            },
            RunStats::from_heap_only("engine", use_native, heap.stats()),
        ));
    }

    let is_warm = image.has_initialized_globals() || !image.heap.objects.is_empty();
    let bytecode = prepare_image_bytecode(image, entry, is_warm)?;
    let execution = allocate_execution_id();
    let mut persistent = restore_image_persistent(heap, image, is_warm, execution, sandbox)?;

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

fn prepare_image_bytecode(
    image: &VmImage,
    entry: &Name,
    is_warm: bool,
) -> Result<engine::Prepared, ImageError> {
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
    verify_hashes(image)?;
    verify_image_contents(image)?;
    image.check_compiled_runtime(entry)?;
    if let Some(cfg) = sandbox
        && let Err(err) = check_program_capabilities(
            image.program(),
            Some(slice::from_ref(entry)),
            cfg.capabilities,
        )
    {
        return Ok(ExecutionReport {
            outcome: ProgramOutcome::Fault(sandbox_error_to_vm_error(err)),
            stdout: String::new(),
            stderr: String::new(),
        });
    }

    let is_warm = image.has_initialized_globals() || !image.heap.objects.is_empty();
    let bytecode = prepare_image_bytecode(image, entry, is_warm)?;
    let execution = allocate_execution_id();
    let mut persistent = restore_image_persistent(heap, image, is_warm, execution, sandbox)?;

    if use_native {
        // Limits meter native and interpreted work differently, so a limited
        // run compiles first and does not depend on when compilation ends.
        let compiled = if sandbox.is_some_and(|cfg| cfg.limits.is_unlimited()) {
            native::compile_prepared_in_background(bytecode)
        } else {
            native::compile_prepared(bytecode)
        };
        let t2 = match compiled {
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
