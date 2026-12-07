//! Tier-1 and tier-2 standalone execution of cold and warm [`VmImage`]s.

use std::slice;

use flick_core::ir::memory::Name;

use super::load::{restore_standalone_persistent, verify_hashes};
use super::{ImageError, VmImage};
use crate::sandbox::{
    SandboxConfig, SandboxError, check_program_capabilities, verify_bytecode, verify_image,
};
use crate::stdlib::ConsoleSink;
use crate::tier0::{
    Error, ExecutionReport, Heap, HostMode, ProgramOutcome, SessionPersistentState,
    allocate_execution_id, shutdown_persistent_state,
};
use crate::tier1::{self, PrepareOpts, RunStats, session as tier1_session};
use crate::tier2;

/// Executes `entry` in a standalone [`VmImage`] (cold or warm) using the `main`
/// protocol on tier 1, streaming console writes to `console_sink`.
pub fn execute_image_main_tier1_with_sink(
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
/// protocol on tier 2 (Cranelift loops + pure regions over tier 1), streaming
/// console writes to `console_sink`.
pub fn execute_image_main_tier2_with_sink(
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
/// protocol on tier 1 under `sandbox`, streaming console writes to `console_sink`.
pub fn execute_sandboxed_image_main_tier1_with_sink(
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
/// protocol on tier 2 under `sandbox`, streaming console writes to `console_sink`.
pub fn execute_sandboxed_image_main_tier2_with_sink(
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
/// protocol on tier 1 under `sandbox`, streaming console writes to `console_sink`
/// and returning deterministic [`RunStats`].
pub fn execute_sandboxed_image_main_tier1_with_sink_measured(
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
/// protocol on tier 2 under `sandbox`, streaming console writes to `console_sink`
/// and returning deterministic [`RunStats`].
pub fn execute_sandboxed_image_main_tier2_with_sink_measured(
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
    reason = "internal tier-1/2 standalone measured image runner"
)]
fn execute_image_main_bytecode_measured(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    use_tier2: bool,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> Result<(ExecutionReport, RunStats), ImageError> {
    let tier_label = if use_tier2 { "tier2" } else { "tier1" };
    verify_hashes(image)?;
    verify_image(image)?;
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
            RunStats::from_heap_only(tier_label, heap.stats()),
        ));
    }

    let is_warm = image.has_initialized_globals() || !image.heap.objects.is_empty();
    let bytecode = prepare_image_bytecode(image, entry, is_warm)?;
    let execution = allocate_execution_id();
    let mut persistent = restore_image_persistent(heap, image, is_warm, execution, sandbox)?;

    if use_tier2 {
        let t2 = match tier2::compile_prepared(bytecode) {
            Ok(prepared) => prepared,
            Err(err) => {
                let _ = shutdown_persistent_state(heap, &mut persistent);
                return Err(ImageError::Vm(err.to_string()));
            }
        };
        Ok(tier1::execute_prepared_main_with_persistent_measured(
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
        Ok(tier1::execute_prepared_main_with_persistent_measured(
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
) -> Result<tier1::Prepared, ImageError> {
    let bytecode = if is_warm {
        let extra_codes = image.heap.referenced_codes();
        // Pre-initialized/migrated globals in a warm image may differ from
        // their static initializers, so disable compile-time closed-dict
        // global folding while keeping all other tier-1 optimizations active.
        let opts = PrepareOpts {
            closed_dict_pool: false,
            ..PrepareOpts::all()
        };
        tier1_session::prepare_session_with_opts(
            image.program(),
            entry,
            image.root_layer(),
            &extra_codes,
            opts,
        )
        .map_err(|err| ImageError::Vm(err.to_string()))?
    } else {
        match image.root_layer() {
            Some(root) => tier1::prepare_rooted(image.program(), entry, root),
            None => tier1::prepare(image.program(), entry),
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
    reason = "internal tier-1/2 standalone image runner"
)]
fn execute_image_main_bytecode(
    heap: &mut Heap,
    image: &VmImage,
    entry: &Name,
    use_tier2: bool,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> Result<ExecutionReport, ImageError> {
    verify_hashes(image)?;
    verify_image(image)?;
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

    if use_tier2 {
        let t2 = match tier2::compile_prepared(bytecode) {
            Ok(prepared) => prepared,
            Err(err) => {
                let _ = shutdown_persistent_state(heap, &mut persistent);
                return Err(ImageError::Vm(err.to_string()));
            }
        };
        Ok(tier1_session::execute_prepared_main_with_persistent(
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
        Ok(tier1_session::execute_prepared_main_with_persistent(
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
