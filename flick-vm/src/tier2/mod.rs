//! Cranelift-compiled integer loop executor (tier 2) layered over tier 1.
//!
//! Tier 2 prepares a verified tier-1 bytecode image and, when the `native-regions`
//! feature is enabled on native targets, compiles eligible 32-bit integer `while`
//! loops once per prepared program through `wasmtime` + Cranelift (emitting
//! `wasmparser`-validated core WebAssembly with zero `unsafe`).
//!
//! Any runtime condition native code cannot safely represent — non-`i32` inputs
//! or cell values, aliased cells, invalid/closed cells, exhausted fuel budget,
//! active cooperative scheduling, traps, or forced test hooks — bails out cleanly
//! without modifying any cells and replays the loop on tier 1 with the original
//! unmodified inputs.

mod hooks;
pub(crate) mod native;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) mod period;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) mod plan;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) mod ref_globals;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod wasm;

use std::slice;
use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};

use crate::sandbox::{SandboxConfig, SandboxError, check_program_capabilities, verify_bytecode};
use crate::stdlib::ConsoleSink;
use crate::tier0::{
    DiscoveredTest, Error, Executed, ExecutionReport, Heap, HostMode, ProgramOutcome,
    TestCaseResult, TestRunOptions, TestRunOutcome, Value,
};
use crate::tier1::{self, PrepareError, Prepared as Tier1Prepared, PreparedStats};

pub use hooks::{BailoutHook, BailoutKind, ExecutionCounters};

/// Maximum loop parameter count supported by compiled native integer loops.
pub const MAX_INPUTS: usize = 8;

/// Whether this build has Cranelift native loop compilation enabled.
#[must_use]
pub const fn is_native_regions_enabled() -> bool {
    cfg!(all(feature = "native-regions", not(target_arch = "wasm32")))
}

/// A verified tier-1 bytecode image paired with its once-compiled tier-2 native loops.
#[derive(Debug, Clone)]
pub struct Prepared {
    pub(crate) bytecode: Tier1Prepared,
    pub(crate) loops: Arc<native::CompiledLoopTable>,
}

/// Full execution report paired with deterministic tier-2 execution counters.
#[derive(Debug)]
pub struct Tier2ExecutionReport {
    pub report: ExecutionReport,
    pub counters: ExecutionCounters,
}

impl Prepared {
    /// Returns tier-1 instruction and fusion statistics for the underlying bytecode.
    #[must_use]
    pub fn stats(&self) -> PreparedStats {
        self.bytecode.stats()
    }

    /// Returns the number of integer loops compiled to native Cranelift code.
    #[must_use]
    pub fn compiled_loops(&self) -> usize {
        self.loops.compiled_count()
    }

    /// Borrows the underlying tier-1 prepared bytecode image.
    #[must_use]
    pub const fn tier1(&self) -> &Tier1Prepared {
        &self.bytecode
    }
}

/// Prepares `program` for `entry`, verifies tier-1 bytecode, and compiles
/// eligible integer loops once through Cranelift (when `native-regions` is enabled).
///
/// # Errors
/// Returns [`PrepareError`] if validation, tier-1 preparation, or native loop compilation fails.
pub fn prepare(program: &Program, entry: &Name) -> Result<Prepared, PrepareError> {
    let bytecode = tier1::prepare(program, entry)?;
    compile_prepared(bytecode)
}

/// Prepares `program` for `entry` with root service layer `root` (`Σ₀`) and
/// compiles eligible integer loops once.
///
/// # Errors
/// Returns [`PrepareError`] if validation, tier-1 preparation, or native loop compilation fails.
pub fn prepare_rooted(
    program: &Program,
    entry: &Name,
    root: &Name,
) -> Result<Prepared, PrepareError> {
    let bytecode = tier1::prepare_rooted(program, entry, root)?;
    compile_prepared(bytecode)
}

/// Verifies an existing tier-1 [`Tier1Prepared`] image and compiles eligible integer loops once.
///
/// # Errors
/// Returns [`PrepareError`] if bytecode verification or Cranelift loop compilation fails.
pub fn compile_prepared(bytecode: Tier1Prepared) -> Result<Prepared, PrepareError> {
    if let Err(err) = verify_bytecode(&bytecode) {
        return Err(PrepareError::Unsupported {
            code: 0,
            operation: format!("bytecode verification failed: {err}"),
            span: None,
        });
    }
    let loops = native::CompiledLoopTable::compile_all(&bytecode).map_err(|err| {
        PrepareError::Unsupported {
            code: 0,
            operation: format!("tier 2 native loop compilation failed: {err}"),
            span: None,
        }
    })?;
    Ok(Prepared {
        bytecode,
        loops: Arc::new(loops),
    })
}

/// Prepares `program` for `entry` and executes it on tier 2, returning both the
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
) -> Result<Tier2ExecutionReport, PrepareError> {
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

/// Prepares `program` for `entry` and executes it on tier 2.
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

/// Prepares `program` for `entry`, executes it on tier 2, and requires a normal return value.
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

/// Executes an already prepared tier-2 [`Prepared`] image with `arguments`, returning
/// the report and deterministic [`ExecutionCounters`].
pub fn execute_prepared_with_counters(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> Tier2ExecutionReport {
    execute_prepared_with_hook(heap, image, arguments, fuel, host_mode, BailoutHook::None)
}

/// Executes an already prepared tier-2 [`Prepared`] image with an explicit [`BailoutHook`].
pub fn execute_prepared_with_hook(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    hook: BailoutHook,
) -> Tier2ExecutionReport {
    let (report, counters) = tier1::execute_prepared_tier2(
        heap,
        &image.bytecode,
        &image.loops,
        arguments,
        fuel,
        host_mode,
        Vec::new(),
        false,
        None,
        hook,
    );
    Tier2ExecutionReport { report, counters }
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
    let (report, _) = tier1::execute_prepared_tier2(
        heap,
        &image.bytecode,
        &image.loops,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        None,
        BailoutHook::None,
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
    let (report, _) = tier1::execute_prepared_tier2(
        heap,
        &image.bytecode,
        &image.loops,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        Some(console_sink),
        BailoutHook::None,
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
    let (report, _) = tier1::execute_prepared_tier2(
        heap,
        &image.bytecode,
        &image.loops,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        None,
        BailoutHook::None,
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
    let (report, _) = tier1::execute_prepared_tier2(
        heap,
        &image.bytecode,
        &image.loops,
        Vec::new(),
        fuel,
        host_mode,
        program_args,
        true,
        Some(console_sink),
        BailoutHook::None,
    );
    Ok(report)
}

/// Prepares and executes `entry` (with optional `root` layer) using the `main`
/// protocol on tier 2 under `sandbox`, streaming console writes to `console_sink`.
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
    Ok(tier1::execute_prepared_sandboxed_tier2(
        heap,
        &image.bytecode,
        &image.loops,
        Vec::new(),
        host_mode,
        program_args,
        true,
        Some(console_sink),
        sandbox,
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

/// Executes an already prepared tier-2 image using the `main` protocol with a [`BailoutHook`].
pub fn execute_prepared_main_with_hook(
    heap: &mut Heap,
    image: &Prepared,
    fuel: u64,
    host_mode: HostMode,
    hook: BailoutHook,
) -> Tier2ExecutionReport {
    let (report, counters) = tier1::execute_prepared_tier2(
        heap,
        &image.bytecode,
        &image.loops,
        Vec::new(),
        fuel,
        host_mode,
        Vec::new(),
        true,
        None,
        hook,
    );
    Tier2ExecutionReport { report, counters }
}

/// Discovers leaf test metadata from a pre-prepared tier-2 test suite image
/// without executing any test bodies.
///
/// # Errors
/// Returns [`Error`] on bytecode verification failure, suite init failure,
/// unsupported test nodes, or fuel exhaustion.
pub fn discover_prepared_tests(
    heap: &mut Heap,
    image: &Prepared,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
) -> Result<Vec<DiscoveredTest>, Error> {
    tier1::discover_prepared_tests(
        heap,
        &image.bytecode,
        fuel_per_test,
        skip_groups,
        default_timeout_ms,
        host_mode,
    )
}

/// Executes a pre-prepared tier-2 test suite image, enforcing [`TestRunOptions`]
/// before running any test bodies.
///
/// # Errors
/// Returns [`Error`] on bytecode verification failure, suite init failure,
/// unsupported test nodes, fuel exhaustion, or leaked native host handles.
pub fn execute_prepared_tests_with_options(
    heap: &mut Heap,
    image: &Prepared,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
) -> Result<TestRunOutcome, Error> {
    tier1::execute_prepared_tests_with_options_tier2(
        heap,
        &image.bytecode,
        &image.loops,
        seed,
        fuel_per_test,
        options,
        host_mode,
    )
}

/// Prepares `program` for test suite `entry` (with optional `Host.live` `root`)
/// and executes all test cases on tier 2 under an explicit [`HostMode`].
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
#[expect(
    clippy::too_many_arguments,
    reason = "matches tier-0 and tier-1 test runner signatures"
)]
pub fn execute_tests_program_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
    host_mode: HostMode,
) -> Result<Result<Vec<TestCaseResult>, Error>, PrepareError> {
    let image = match root {
        Some(root_name) => prepare_rooted(program, entry, root_name)?,
        None => prepare(program, entry)?,
    };
    Ok(tier1::execute_prepared_tests_tier2(
        heap,
        &image.bytecode,
        &image.loops,
        seed,
        fuel_per_test,
        skip_groups,
        host_mode,
    ))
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
