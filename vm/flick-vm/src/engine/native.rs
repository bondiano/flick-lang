//! Native Cranelift loop & pure region execution facade over `flick_vm_engine::native`.

#[cfg(feature = "wasm-region-emit")]
use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};

use flick_vm_engine::native as engine_native;
#[cfg(all(
    feature = "vm-plugins",
    feature = "native-regions",
    not(target_arch = "wasm32")
))]
use flick_vm_engine::native::region::hot::HotFunction;

pub use engine_native::{
    BailoutHook, BailoutKind, ExecutionCounters, MAX_INPUTS, NativeExecutionReport,
    NativeRegionCache, Prepared, RegionBailoutHook, RegionBailoutKind, RegionId,
    is_native_regions_enabled, is_region_execution_available, region,
};
#[cfg(feature = "wasm-region-emit")]
pub use engine_native::{backend, plan_descriptor};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub use engine_native::{llvm_backend, llvm_loop_ir};

use crate::engine::{
    DiscoveredTest, PrepareError, Prepared as EnginePrepared, RunStats, TestCaseResult,
    TestRunOptions, TestRunOutcome,
};
use crate::reference::{
    Error, Executed, ExecutionReport, Heap, HostMode, SessionPersistentState, Value,
};
use crate::sandbox::SandboxConfig;
use crate::stdlib::{ConsoleSink, HostCallbacks};

pub fn prepare(program: &Program, entry: &Name) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_native::prepare(program, entry)
}

pub fn prepare_rooted(
    program: &Program,
    entry: &Name,
    root: &Name,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_native::prepare_rooted(program, entry, root)
}

pub fn compile_prepared(bytecode: EnginePrepared) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_native::compile_prepared(bytecode)
}

#[cfg(feature = "wasm-region-emit")]
pub fn compile_prepared_with_backend(
    bytecode: EnginePrepared,
    backend: Arc<dyn backend::RegionBackend>,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_native::compile_prepared_with_backend(bytecode, backend)
}

#[cfg(feature = "wasm-region-emit")]
pub fn compile_prepared_best_effort_with_backend(
    bytecode: EnginePrepared,
    backend: Arc<dyn backend::RegionBackend>,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_native::compile_prepared_best_effort_with_backend(bytecode, backend)
}

/// Like [`compile_prepared`], for a run that starts now; see
/// [`engine_native::compile_to_run`].
pub fn compile_to_run(
    bytecode: EnginePrepared,
    has_limits: bool,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_native::compile_to_run(bytecode, has_limits)
}

/// [`prepare`] or [`prepare_rooted`] for a run that starts now; see
/// [`engine_native::compile_to_run`].
pub fn prepare_to_run(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    has_limits: bool,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_native::prepare_to_run(program, entry, root, has_limits)
}

#[cfg(all(
    feature = "vm-plugins",
    feature = "native-regions",
    not(target_arch = "wasm32")
))]
pub(crate) fn compile_prepared_with_hot(
    bytecode: EnginePrepared,
    hot: &[(String, String, Arc<HotFunction>)],
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_native::compile_prepared_with_hot(bytecode, hot)
}

pub fn execute_program_outcome_with_counters(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<NativeExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    engine_native::execute_program_outcome_with_counters(heap, program, entry, arguments, fuel)
}

pub fn execute_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    engine_native::execute_program_outcome(heap, program, entry, arguments, fuel)
}

pub fn execute_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<Result<Executed, Error>, PrepareError> {
    crate::ensure_host_installed();
    engine_native::execute_program(heap, program, entry, arguments, fuel)
}

pub fn execute_prepared_with_counters(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> NativeExecutionReport {
    crate::ensure_host_installed();
    engine_native::execute_prepared_with_counters(heap, image, arguments, fuel, host_mode)
}

pub fn execute_prepared_with_hook(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    hook: BailoutHook,
) -> NativeExecutionReport {
    crate::ensure_host_installed();
    engine_native::execute_prepared_with_hook(heap, image, arguments, fuel, host_mode, hook)
}

pub fn execute_prepared_with_region_hook(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    region_hook: RegionBailoutHook,
) -> NativeExecutionReport {
    crate::ensure_host_installed();
    engine_native::execute_prepared_with_region_hook(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        region_hook,
    )
}

pub fn execute_prepared_with_hooks(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    hook: BailoutHook,
    region_hook: RegionBailoutHook,
) -> NativeExecutionReport {
    crate::ensure_host_installed();
    engine_native::execute_prepared_with_hooks(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        hook,
        region_hook,
    )
}

pub fn execute_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    engine_native::execute_main_program_outcome(heap, program, entry, fuel)
}

pub fn execute_main_program_outcome_with_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    engine_native::execute_main_program_outcome_with_args(
        heap,
        program,
        entry,
        fuel,
        host_mode,
        program_args,
    )
}

pub fn execute_main_program_outcome_with_sink(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    engine_native::execute_main_program_outcome_with_sink(
        heap,
        program,
        entry,
        fuel,
        host_mode,
        program_args,
        console_sink,
    )
}

pub fn execute_rooted_main_program_outcome_with_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    engine_native::execute_rooted_main_program_outcome_with_args(
        heap,
        program,
        entry,
        root,
        fuel,
        host_mode,
        program_args,
    )
}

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
    crate::ensure_host_installed();
    engine_native::execute_rooted_main_program_outcome_with_sink(
        heap,
        program,
        entry,
        root,
        fuel,
        host_mode,
        program_args,
        console_sink,
    )
}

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
    crate::ensure_host_installed();
    engine_native::execute_sandboxed_main_program_outcome_with_sink(
        heap,
        program,
        entry,
        root,
        host_mode,
        program_args,
        console_sink,
        sandbox,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "public sandboxed measured execution entrypoint"
)]
pub fn execute_sandboxed_main_program_outcome_with_sink_measured(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<(ExecutionReport, RunStats), PrepareError> {
    crate::ensure_host_installed();
    engine_native::execute_sandboxed_main_program_outcome_with_sink_measured(
        heap,
        program,
        entry,
        root,
        host_mode,
        program_args,
        console_sink,
        sandbox,
    )
}

pub fn execute_prepared_main_with_hook(
    heap: &mut Heap,
    image: &Prepared,
    fuel: u64,
    host_mode: HostMode,
    hook: BailoutHook,
) -> NativeExecutionReport {
    crate::ensure_host_installed();
    engine_native::execute_prepared_main_with_hook(heap, image, fuel, host_mode, hook)
}

pub fn discover_prepared_tests(
    heap: &mut Heap,
    image: &Prepared,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
) -> Result<Vec<DiscoveredTest>, Error> {
    crate::ensure_host_installed();
    engine_native::discover_prepared_tests(
        heap,
        image,
        fuel_per_test,
        skip_groups,
        default_timeout_ms,
        host_mode,
    )
}

pub fn execute_prepared_tests_with_options(
    heap: &mut Heap,
    image: &Prepared,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
) -> Result<TestRunOutcome, Error> {
    crate::ensure_host_installed();
    engine_native::execute_prepared_tests_with_options(
        heap,
        image,
        seed,
        fuel_per_test,
        options,
        host_mode,
    )
}

#[expect(clippy::too_many_arguments, reason = "explicit host-mode test runner")]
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
    crate::ensure_host_installed();
    engine_native::execute_tests_program_with_host(
        heap,
        program,
        entry,
        root,
        seed,
        fuel_per_test,
        skip_groups,
        host_mode,
    )
}

#[cfg(feature = "vm-plugins")]
use crate::plugins::Linked;
#[cfg(feature = "vm-plugins")]
use crate::sandbox::CapabilitySet;

#[cfg(feature = "vm-plugins")]
pub fn prepare_with_plugins(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    plugins: &Linked,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    let bytecode = super::prepare_with_plugins(program, entry, root, plugins)?;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    {
        engine_native::compile_prepared_with_hot(bytecode, &plugins.plugins().hot())
    }
    #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
    {
        engine_native::compile_prepared_with_hot(bytecode)
    }
}

#[cfg(feature = "vm-plugins")]
#[expect(clippy::too_many_arguments, reason = "plugin execution entrypoint")]
pub fn execute_main_with_plugins(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
    plugins: &Linked,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    if let Some(report) = flick_vm_engine::denied(program, entry, sandbox) {
        return Ok(report);
    }
    let image = prepare_with_plugins(program, entry, root, plugins)?;
    let invoker = plugins.as_invoker();
    Ok(engine_native::execute_prepared_main_with_plugins(
        heap,
        &image,
        host_mode,
        sandbox,
        &invoker,
        program_args,
        console_sink,
    ))
}

#[cfg(feature = "vm-plugins")]
#[expect(clippy::too_many_arguments, reason = "native plugin test discovery")]
pub fn discover_prepared_tests_with_plugins(
    heap: &mut Heap,
    image: &Prepared,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: &Linked,
) -> Result<Vec<DiscoveredTest>, Error> {
    crate::ensure_host_installed();
    let invoker = plugins.as_invoker();
    engine_native::discover_prepared_tests_with_plugins(
        heap,
        image,
        fuel_per_test,
        skip_groups,
        default_timeout_ms,
        host_mode,
        capabilities,
        &invoker,
    )
}

#[cfg(feature = "vm-plugins")]
#[expect(clippy::too_many_arguments, reason = "native plugin test execution")]
pub fn execute_prepared_tests_with_plugins(
    heap: &mut Heap,
    image: &Prepared,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: &Linked,
) -> Result<TestRunOutcome, Error> {
    crate::ensure_host_installed();
    let invoker = plugins.as_invoker();
    engine_native::execute_prepared_tests_with_plugins(
        heap,
        image,
        seed,
        fuel_per_test,
        options,
        host_mode,
        capabilities,
        &invoker,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "crate-internal native session execution facade"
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
    crate::ensure_host_installed();
    engine_native::execute_session_prepared(
        heap,
        image,
        execution,
        persistent,
        entry,
        arguments,
        fuel,
        host_mode,
        host_callbacks,
        hook,
        region_hook,
    )
}
