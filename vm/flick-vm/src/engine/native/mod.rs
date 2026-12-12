//! The Engine's native code: a Cranelift-compiled integer loop and pure region
//! executor layered over the interpreted Engine.
//!
//! It prepares a verified Engine bytecode image and, when `native-regions`
//! is enabled on native targets, compiles eligible 32-bit integer `while` loops
//! and eligible pure entries once per prepared program through `wasmtime` + Cranelift
//! (emitting `wasmparser`-validated core WebAssembly importing only from `"flick_vm"`,
//! with zero `unsafe`, a 64 MiB linear-memory arena, and serialized concurrent calls
//! per prepared region instance).
//!
//! Any guard failure, trap, 64 MiB arena limit, unrepresentable value, cell-identity
//! mismatch, active scheduler state, or fuel boundary bails out cleanly without
//! leaking region state and replays on the Engine with the original unmodified inputs.

#[cfg(feature = "wasm-region-emit")]
pub mod backend;
pub(crate) mod compiled;
mod hooks;
mod measured;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod period;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod plan;
#[cfg(feature = "vm-plugins")]
mod plugins;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod ref_globals;
pub mod region;
mod tests_runner;
#[cfg(feature = "wasm-region-emit")]
mod wasm;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod wasmtime_backend;

use std::collections::BTreeSet;
use std::slice;
use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};

use crate::engine::{self, PrepareError, Prepared as EnginePrepared, PreparedStats};
use crate::reference::{
    Error, Executed, ExecutionReport, Heap, HostMode, ProgramOutcome, SessionPersistentState, Value,
};
use crate::sandbox::{SandboxConfig, SandboxError, check_program_capabilities, verify_bytecode};
use crate::stdlib::{ConsoleSink, HostCallbacks};

pub use hooks::{
    BailoutHook, BailoutKind, ExecutionCounters, RegionBailoutHook, RegionBailoutKind,
};
pub use measured::execute_sandboxed_main_program_outcome_with_sink_measured;
#[cfg(feature = "vm-plugins")]
pub use plugins::{execute_main_with_plugins, prepare_with_plugins};
pub use region::{NativeRegionCache, RegionId};
pub use tests_runner::{
    discover_prepared_tests, execute_prepared_tests_with_options, execute_tests_program_with_host,
};

/// Maximum loop parameter count supported by compiled native integer loops.
pub const MAX_INPUTS: usize = 8;

/// Whether this build has Cranelift native loop compilation enabled.
#[must_use]
pub const fn is_native_regions_enabled() -> bool {
    cfg!(all(feature = "native-regions", not(target_arch = "wasm32")))
}

/// Whether a native WebAssembly instantiation backend (native Wasmtime or a
/// registered browser backend) is active in this build.
#[must_use]
pub fn is_region_execution_available() -> bool {
    #[cfg(feature = "wasm-region-emit")]
    {
        backend::active_region_backend().is_some()
    }
    #[cfg(not(feature = "wasm-region-emit"))]
    {
        false
    }
}

/// A verified Engine bytecode image paired with its once-compiled native
/// loops and pure regions.
#[derive(Debug, Clone)]
pub struct Prepared {
    pub(crate) bytecode: Arc<EnginePrepared>,
    pub(crate) loops: Arc<compiled::CompiledLoopTable>,
    pub(crate) regions: Arc<region::CompiledRegionModule>,
}

/// Full execution report paired with deterministic native execution counters.
#[derive(Debug)]
pub struct NativeExecutionReport {
    pub report: ExecutionReport,
    pub counters: ExecutionCounters,
}

impl Prepared {
    /// Returns Engine instruction and fusion statistics for the underlying bytecode.
    #[must_use]
    pub fn stats(&self) -> PreparedStats {
        self.bytecode.stats()
    }

    /// Returns the number of integer loops compiled to native Cranelift code.
    #[must_use]
    pub fn compiled_loops(&self) -> usize {
        self.loops.compiled_count()
    }

    /// Returns the number of pure region entries compiled to native Cranelift code.
    #[must_use]
    pub fn compiled_regions(&self) -> usize {
        self.regions.compiled_count()
    }

    /// Returns `true` if `code` has a compiled pure region entry.
    #[must_use]
    pub fn has_compiled_region(&self, code: usize) -> bool {
        self.regions.has_entry(code)
    }

    /// Returns the serialized core WebAssembly module bytes for all pure regions
    /// (empty when no pure regions were compiled or `wasm-region-emit` is disabled).
    #[must_use]
    pub fn region_wasm_bytes(&self) -> &[u8] {
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        {
            self.regions.wasm_bytes()
        }
        #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
        {
            &[]
        }
    }

    /// Validates the serialized standalone region WebAssembly module via `wasmparser`.
    ///
    /// # Errors
    /// Returns an error message if standalone Wasm validation fails.
    pub fn validate_region_wasm(&self) -> Result<(), String> {
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        {
            self.regions.validate_standalone_wasm()
        }
        #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
        {
            Ok(())
        }
    }

    /// Returns the union of all global bindings referenced by compiled regions.
    #[must_use]
    pub fn region_deps(&self) -> BTreeSet<Name> {
        self.regions.all_deps()
    }

    /// Borrows the underlying Engine prepared bytecode image.
    #[must_use]
    pub fn engine(&self) -> &EnginePrepared {
        &self.bytecode
    }
}

/// Prepares `program` for `entry`, verifies Engine bytecode, and compiles
/// eligible integer loops once through Cranelift (when `native-regions` is enabled).
///
/// # Errors
/// Returns [`PrepareError`] if validation, Engine preparation, or native loop compilation fails.
pub fn prepare(program: &Program, entry: &Name) -> Result<Prepared, PrepareError> {
    let bytecode = engine::prepare(program, entry)?;
    compile_prepared(bytecode)
}

/// Prepares `program` for `entry` with root service layer `root` (`Σ₀`) and
/// compiles eligible integer loops once.
///
/// # Errors
/// Returns [`PrepareError`] if validation, Engine preparation, or native loop compilation fails.
pub fn prepare_rooted(
    program: &Program,
    entry: &Name,
    root: &Name,
) -> Result<Prepared, PrepareError> {
    let bytecode = engine::prepare_rooted(program, entry, root)?;
    compile_prepared(bytecode)
}

/// Verifies an existing Engine [`EnginePrepared`] image and compiles eligible integer loops once.
///
/// # Errors
/// Returns [`PrepareError`] if bytecode verification or Cranelift loop compilation fails.
pub fn compile_prepared(bytecode: EnginePrepared) -> Result<Prepared, PrepareError> {
    if let Err(err) = verify_bytecode(&bytecode) {
        return Err(PrepareError::Unsupported {
            code: 0,
            operation: format!("bytecode verification failed: {err}"),
            span: None,
        });
    }
    let bytecode = Arc::new(bytecode);
    let loops = compiled::CompiledLoopTable::compile_all(&bytecode).map_err(|err| {
        PrepareError::Unsupported {
            code: 0,
            operation: format!("native loop compilation failed: {err}"),
            span: None,
        }
    })?;
    let regions = region::CompiledRegionModule::compile_all(&bytecode).map_err(|err| {
        PrepareError::Unsupported {
            code: 0,
            operation: format!("native pure region compilation failed: {err}"),
            span: None,
        }
    })?;
    Ok(Prepared {
        bytecode,
        loops: Arc::new(loops),
        regions: Arc::new(regions),
    })
}

/// Prepares `program` for `entry` and executes it with native code, returning both the
/// [`ExecutionReport`] and deterministic [`ExecutionCounters`].
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
pub fn execute_program_outcome_with_counters(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<NativeExecutionReport, PrepareError> {
    let image = prepare(program, entry)?;
    Ok(execute_prepared_with_hook(
        heap,
        &image,
        arguments,
        fuel,
        HostMode::Deterministic,
        BailoutHook::None,
    ))
}

/// Prepares `program` for `entry` and executes it with native code.
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
pub fn execute_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    Ok(execute_program_outcome_with_counters(heap, program, entry, arguments, fuel)?.report)
}

/// Prepares `program` for `entry`, executes it with native code, and requires a normal return value.
///
/// # Errors
/// Returns [`PrepareError`] on preparation failure; runtime failures are returned inside the inner `Result`.
pub fn execute_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<Result<Executed, Error>, PrepareError> {
    let report = execute_program_outcome(heap, program, entry, arguments, fuel)?;
    Ok(success_only(heap, report))
}

/// Executes an already prepared native [`Prepared`] image with `arguments`, returning
/// the report and deterministic [`ExecutionCounters`].
pub fn execute_prepared_with_counters(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> NativeExecutionReport {
    execute_prepared_with_hook(heap, image, arguments, fuel, host_mode, BailoutHook::None)
}

/// Executes an already prepared native [`Prepared`] image with an explicit [`BailoutHook`].
pub fn execute_prepared_with_hook(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    hook: BailoutHook,
) -> NativeExecutionReport {
    execute_prepared_with_hooks(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        hook,
        RegionBailoutHook::None,
    )
}

/// Executes an already prepared native [`Prepared`] image with an explicit [`RegionBailoutHook`].
pub fn execute_prepared_with_region_hook(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    region_hook: RegionBailoutHook,
) -> NativeExecutionReport {
    execute_prepared_with_hooks(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        BailoutHook::None,
        region_hook,
    )
}

/// Executes an already prepared native [`Prepared`] image with explicit loop and region bailout hooks.
pub fn execute_prepared_with_hooks(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    hook: BailoutHook,
    region_hook: RegionBailoutHook,
) -> NativeExecutionReport {
    let (report, counters) = engine::execute_prepared_native_with_hooks(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        arguments,
        fuel,
        host_mode,
        Vec::new(),
        false,
        None,
        hook,
        region_hook,
    );
    NativeExecutionReport { report, counters }
}

/// Executes a session entry on a compiled native [`Prepared`] image against
/// persistent session globals, cells, and lazies.
#[expect(
    clippy::too_many_arguments,
    reason = "matches Engine session execution entry signature"
)]
pub(crate) fn execute_session_prepared(
    heap: &mut Heap,
    image: &Prepared,
    execution: usize,
    persistent: &mut SessionPersistentState,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    host_callbacks: Option<&mut (dyn HostCallbacks + 'static)>,
    hook: BailoutHook,
    region_hook: RegionBailoutHook,
) -> NativeExecutionReport {
    let (report, counters) = engine::execute_session_prepared_native(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        execution,
        persistent,
        entry,
        arguments,
        fuel,
        host_mode,
        host_callbacks,
        hook,
        region_hook,
    );
    NativeExecutionReport { report, counters }
}

/// Prepares `program` for `entry` and runs the `main` protocol under `host_mode`
/// with forwarded CLI `program_args`.
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
pub fn execute_main_program_outcome_with_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> Result<ExecutionReport, PrepareError> {
    let image = prepare(program, entry)?;
    let (report, _) = engine::execute_prepared_native_with_hooks(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        None,
        BailoutHook::None,
        RegionBailoutHook::None,
    );
    Ok(report)
}

/// Prepares `program` for `entry` and runs the `main` protocol under `host_mode`
/// with forwarded CLI `program_args`, streaming console writes directly to
/// `console_sink` in execution order.
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
pub fn execute_main_program_outcome_with_sink(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
) -> Result<ExecutionReport, PrepareError> {
    let image = prepare(program, entry)?;
    let (report, _) = engine::execute_prepared_native_with_hooks(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        Some(console_sink),
        BailoutHook::None,
        RegionBailoutHook::None,
    );
    Ok(report)
}

/// Prepares `program` for `entry` with root service layer `root` (`Σ₀`) and runs
/// the `main` protocol under `host_mode` with forwarded `program_args`.
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
pub fn execute_rooted_main_program_outcome_with_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> Result<ExecutionReport, PrepareError> {
    let image = prepare_rooted(program, entry, root)?;
    let (report, _) = engine::execute_prepared_native_with_hooks(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        None,
        BailoutHook::None,
        RegionBailoutHook::None,
    );
    Ok(report)
}

/// Prepares `program` for `entry` with root service layer `root` (`Σ₀`) and runs
/// the `main` protocol under `host_mode` with forwarded `program_args`,
/// streaming console writes directly to `console_sink` in execution order.
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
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
) -> Result<ExecutionReport, PrepareError> {
    let image = prepare_rooted(program, entry, root)?;
    let (report, _) = engine::execute_prepared_native_with_hooks(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        Some(console_sink),
        BailoutHook::None,
        RegionBailoutHook::None,
    );
    Ok(report)
}

/// Prepares and executes `entry` (with optional `root` layer) using the `main`
/// protocol with native code under `sandbox`, streaming console writes to `console_sink`.
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
#[expect(
    clippy::too_many_arguments,
    reason = "public sandboxed execution entrypoint"
)]
pub fn execute_sandboxed_main_program_outcome_with_sink(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, PrepareError> {
    if let Err(err) =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
    {
        let vm_err = match err {
            SandboxError::CapabilityDenied {
                capability,
                binding,
                ..
            } => Error::CapabilityDenied {
                capability,
                binding,
            },
            other => Error::VerificationFailed(other.to_string()),
        };
        return Ok(ExecutionReport {
            outcome: ProgramOutcome::Fault(vm_err),
            stdout: String::new(),
            stderr: String::new(),
        });
    }
    let image = match root {
        Some(root_name) => prepare_rooted(program, entry, root_name)?,
        None => prepare(program, entry)?,
    };
    Ok(engine::execute_prepared_sandboxed_native(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        Vec::new(),
        host_mode,
        program_args,
        true,
        Some(console_sink),
        sandbox,
        None,
    ))
}

/// Prepares `program` for `entry` and runs the `main` protocol under [`HostMode::Deterministic`].
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
pub fn execute_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    execute_main_program_outcome_with_args(
        heap,
        program,
        entry,
        fuel,
        HostMode::Deterministic,
        Vec::new(),
    )
}

/// Executes an already prepared native image using the `main` protocol with a [`BailoutHook`].
pub fn execute_prepared_main_with_hook(
    heap: &mut Heap,
    image: &Prepared,
    fuel: u64,
    host_mode: HostMode,
    hook: BailoutHook,
) -> NativeExecutionReport {
    let (report, counters) = engine::execute_prepared_native_with_hooks(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        Vec::new(),
        fuel,
        host_mode,
        Vec::new(),
        true,
        None,
        hook,
        RegionBailoutHook::None,
    );
    NativeExecutionReport { report, counters }
}

fn success_only(heap: &mut Heap, report: ExecutionReport) -> Result<Executed, Error> {
    match report.outcome {
        ProgramOutcome::Returned(value) => Ok(Executed {
            value,
            stdout: report.stdout,
        }),
        ProgramOutcome::Raised(value) => {
            heap.drop_value(value)?;
            Err(Error::UnhandledFailure)
        }
        ProgramOutcome::Failed(cause) => {
            let error = heap.cause_error(&cause);
            heap.drop_cause(cause)?;
            Err(error?)
        }
        ProgramOutcome::Fault(error) => Err(error),
    }
}
