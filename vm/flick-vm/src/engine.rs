//! The Engine register bytecode VM facade over `flick-vm-engine`, preserving
//! the exact public `flick_vm::engine` API and plugin integration hooks.

use flick_core::ir::memory::{Name, Program};
use flick_vm_engine::native::compiled::CompiledLoopTable;
use flick_vm_engine::native::region::CompiledRegionModule;

pub use flick_vm_engine::profile_record::{NativeAccel, ProfileRecordConfig};
pub use flick_vm_engine::{
    DEFAULT_SAMPLE_INTERVAL, DisasmFunction, DisasmGlobal, DisasmInstr, DisasmOp, DisasmPools,
    DisasmScope, DisasmStats, DisasmView, DiscoveredTest, EngineMetrics, MAX_SPEC_FUNCTIONS,
    MAX_SYNTH_FUNCTIONS, OnlyMode, PrepareError, PrepareOpts, Prepared, PreparedStats, ProfileData,
    ProfileFrame, RunStats, TestCaseResult, TestRunOptions, TestRunOutcome, TranslationCertificate,
    block_table, disassemble, format_forbid_only, inspect_disassembly, opcode, opcode_meta,
    profile, profile_record, render_lean_certificates, session_step, stepper,
    translation_certificate,
};

use crate::reference::{
    Error, Executed, ExecutionReport, Heap, HostMode, SessionPersistentState, Value,
};
use crate::sandbox::SandboxConfig;
use crate::stdlib::ConsoleSink;

pub fn prepare(program: &Program, entry: &Name) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::prepare(program, entry)
}

/// Confirms the `@no_alloc` functions that `entry` reaches in the bytecode it
/// gets. Other failures are left to the preparation that runs it.
///
/// # Errors
/// [`PrepareError::NoAlloc`] at the place that may allocate.
pub fn confirm_no_alloc(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
) -> Result<(), PrepareError> {
    #[cfg(feature = "vm-plugins")]
    let prepared = flick_vm_engine::prepare_for_plugins(program, entry, root);
    #[cfg(not(feature = "vm-plugins"))]
    let prepared = flick_vm_engine::prepare_with_opts(program, entry, root, PrepareOpts::all());
    match prepared {
        Err(err @ PrepareError::NoAlloc { .. }) => Err(err),
        _ => Ok(()),
    }
}

pub fn prepare_rooted(
    program: &Program,
    entry: &Name,
    root: &Name,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::prepare_rooted(program, entry, root)
}

pub fn prepare_with_opts(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    opts: PrepareOpts,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::prepare_with_opts(program, entry, root, opts)
}

pub fn execute_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_program_outcome(heap, program, entry, arguments, fuel)
}

pub fn execute_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<Result<Executed, Error>, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_program(heap, program, entry, arguments, fuel)
}

pub fn execute_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_main_program_outcome(heap, program, entry, fuel)
}

pub fn execute_main_program_outcome_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_main_program_outcome_with_host(heap, program, entry, fuel, host_mode)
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
    flick_vm_engine::execute_main_program_outcome_with_args(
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
    flick_vm_engine::execute_main_program_outcome_with_sink(
        heap,
        program,
        entry,
        fuel,
        host_mode,
        program_args,
        console_sink,
    )
}

pub fn execute_rooted_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_rooted_main_program_outcome(heap, program, entry, root, fuel)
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
    flick_vm_engine::execute_rooted_main_program_outcome_with_args(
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
    flick_vm_engine::execute_rooted_main_program_outcome_with_sink(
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

pub fn execute_main_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> Result<Result<Executed, Error>, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_main_program(heap, program, entry, fuel)
}

pub fn execute_prepared_outcome(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_engine::execute_prepared_outcome(heap, image, arguments, fuel, host_mode)
}

pub fn execute_prepared_outcome_measured(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> (ExecutionReport, EngineMetrics) {
    crate::ensure_host_installed();
    flick_vm_engine::execute_prepared_outcome_measured(heap, image, arguments, fuel, host_mode)
}

pub fn execute_prepared_main_outcome_with_host(
    heap: &mut Heap,
    image: &Prepared,
    fuel: u64,
    host_mode: HostMode,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_engine::execute_prepared_main_outcome_with_host(heap, image, fuel, host_mode)
}

pub fn execute_prepared_main_outcome_measured(
    heap: &mut Heap,
    image: &Prepared,
    fuel: u64,
    host_mode: HostMode,
) -> (ExecutionReport, EngineMetrics) {
    crate::ensure_host_installed();
    flick_vm_engine::execute_prepared_main_outcome_measured(heap, image, fuel, host_mode)
}

pub fn execute_prepared_outcome_with_guard_fail(
    heap: &mut Heap,
    image: &Prepared,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
) -> (ExecutionReport, EngineMetrics) {
    crate::ensure_host_installed();
    flick_vm_engine::execute_prepared_outcome_with_guard_fail(
        heap, image, arguments, fuel, host_mode,
    )
}

pub fn execute_sandboxed_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_sandboxed_program_outcome(
        heap, program, entry, arguments, host_mode, sandbox,
    )
}

pub fn execute_sandboxed_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
) -> Result<ExecutionReport, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_sandboxed_main_program_outcome(
        heap, program, entry, host_mode, sandbox,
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
    flick_vm_engine::execute_sandboxed_main_program_outcome_with_sink(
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
    flick_vm_engine::execute_sandboxed_main_program_outcome_with_sink_measured(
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

pub fn execute_tests_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
) -> Result<Result<Vec<TestCaseResult>, Error>, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_tests_program(
        heap,
        program,
        entry,
        root,
        seed,
        fuel_per_test,
        skip_groups,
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
    flick_vm_engine::execute_tests_program_with_host(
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

#[expect(clippy::too_many_arguments, reason = "explicit host-mode test runner")]
pub fn execute_tests_program_with_options(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
) -> Result<Result<TestRunOutcome, Error>, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_tests_program_with_options(
        heap,
        program,
        entry,
        root,
        seed,
        fuel_per_test,
        options,
        host_mode,
    )
}

#[expect(clippy::too_many_arguments, reason = "explicit host-mode discovery")]
pub fn discover_tests_program_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
) -> Result<Result<Vec<DiscoveredTest>, Error>, PrepareError> {
    crate::ensure_host_installed();
    flick_vm_engine::discover_tests_program_with_host(
        heap,
        program,
        entry,
        root,
        fuel_per_test,
        skip_groups,
        default_timeout_ms,
        host_mode,
    )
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
    flick_vm_engine::discover_prepared_tests(
        heap,
        image,
        fuel_per_test,
        skip_groups,
        default_timeout_ms,
        host_mode,
    )
}

pub fn execute_prepared_tests(
    heap: &mut Heap,
    image: &Prepared,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
    host_mode: HostMode,
) -> Result<Vec<TestCaseResult>, Error> {
    crate::ensure_host_installed();
    flick_vm_engine::execute_prepared_tests(
        heap,
        image,
        seed,
        fuel_per_test,
        skip_groups,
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
    flick_vm_engine::execute_prepared_tests_with_options(
        heap,
        image,
        seed,
        fuel_per_test,
        options,
        host_mode,
    )
}

#[cfg(feature = "vm-plugins")]
use crate::plugins::{self, Linked};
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
    let prepared = flick_vm_engine::prepare_for_plugins(program, entry, root)?;
    let mut prepared = plugins::apply_passes(prepared, plugins).map_err(PrepareError::Plugin)?;
    flick_vm_engine::confirm_no_alloc(program, &mut prepared)?;
    Ok(prepared)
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
    Ok(flick_vm_engine::execute_prepared_main_with_plugins(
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
#[expect(
    clippy::too_many_arguments,
    reason = "plugin test discovery entrypoint"
)]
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
    flick_vm_engine::discover_prepared_tests_with_plugins(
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
#[expect(
    clippy::too_many_arguments,
    reason = "plugin test execution entrypoint"
)]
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
    flick_vm_engine::execute_prepared_tests_with_plugins(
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

#[cfg(feature = "vm-plugins")]
#[expect(clippy::too_many_arguments, reason = "plugin execution entrypoint")]
pub fn execute_main_with_plugins_and_services(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    host_services: flick_vm_stdlib::HostServices,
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
    Ok(
        flick_vm_engine::execute_prepared_main_with_plugins_and_services(
            heap,
            &image,
            host_mode,
            host_services,
            sandbox,
            &invoker,
            program_args,
            console_sink,
        ),
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "crate-internal standalone measured image execution facade"
)]
pub(crate) fn execute_prepared_main_with_persistent_measured(
    heap: &mut Heap,
    image: &Prepared,
    native: Option<(&CompiledLoopTable, &CompiledRegionModule)>,
    execution: usize,
    persistent: &mut SessionPersistentState,
    is_warm: bool,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    sandbox: Option<&SandboxConfig>,
) -> (ExecutionReport, RunStats) {
    crate::ensure_host_installed();
    flick_vm_engine::execute_prepared_main_with_persistent_measured(
        heap,
        image,
        native,
        execution,
        persistent,
        is_warm,
        fuel,
        host_mode,
        program_args,
        console_sink,
        sandbox,
    )
}

pub use crate::engine_profile::{
    execute_main_program_recording_profile, execute_rooted_main_program_recording_profile,
};

pub mod native;
pub mod session;
