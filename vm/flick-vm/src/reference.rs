//! Reference-counted heap and ownership-IR executor facade over
//! `flick-vm-core`, `flick-vm-reference`, and `flick-vm-host`.

#[cfg(feature = "vm-plugins")]
use std::sync::Arc;

use flick_core::ir::memory::{Function, Name, Program};

pub use flick_vm_core::causes;
pub use flick_vm_core::dict_labels;
pub use flick_vm_core::heap::patterns;
pub use flick_vm_core::{
    ArenaHandle, ArenaView, Capability, CauseToken, CellHandle, ClosureParts, Data, DefectClass,
    DefectCode, DefectSpec, DictLabelId, DurationData, Error, Executed, ExecutionReport, ExitData,
    Heap, IteratorHandle, IteratorState, LanguageExit, LayerData, LazyHandle, LazyState, LimitKind,
    ObjectId, ObjectToken, OwnerHandle, ProgramOutcome, Reason, RecordFields, RecordShape, SeqData,
    Stats, TestCaseResult, TimeZoneData, Value, VarHandle, next_execution_id,
};
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub use flick_vm_host::{
    HostBridge, execute_main_program_outcome_with_bridge, execute_main_with_bridge_and_inits,
    execute_rooted_main_program_outcome_with_bridge, execute_tests_program_with_bridge,
};
pub use flick_vm_reference::lean_rules;
#[cfg(not(target_arch = "wasm32"))]
pub use flick_vm_reference::{
    EmbedCallStep, EmbedHostBridge, EmbedHostResult, abandon_embed_call, fail_embed_host_task,
    has_pending_embed_host_task, list_pending_embed_host_tasks, wake_embed_host_task,
};
pub use flick_vm_reference::{
    ExecutionTrace, LeanRule, ReferenceStepResult, SessionHandlerKind, SessionPersistentState,
    SessionRunSpec, SessionStepStatus, SessionSyntheticCodes, SuspendedReference,
    SuspendedSessionEval, TraceEvent, abandon_session_eval, abort_reference_step,
    allocate_execution_id, lean_rule_for_exit, lean_rule_for_instruction, lean_rule_for_intrinsic,
    lean_rule_for_operation, shutdown_persistent_state,
};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub use flick_vm_reference::{
    MainReferenceSliceResult, SuspendedMainReference, abort_main_reference,
};
pub use flick_vm_stdlib::test_helpers::{
    DiscoveredTest, OnlyMode, TestRunOptions, TestRunOutcome, format_forbid_only,
};
pub use flick_vm_stdlib::{DRAW, HostMode, HostServices, MILLIS, MONOTONIC_NANOS, NANOS};

use crate::sandbox::SandboxConfig;
use crate::stdlib::ConsoleSink;

pub fn execute(
    heap: &mut Heap,
    function: &Function,
    arguments: Vec<Value>,
) -> Result<Value, Error> {
    crate::ensure_host_installed();
    flick_vm_reference::execute(heap, function, arguments)
}

pub fn execute_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_program_outcome(heap, program, entry, arguments, fuel)
}

pub fn execute_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_main_program_outcome(heap, program, entry, fuel)
}

pub fn execute_rooted_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_rooted_main_program_outcome(heap, program, entry, root, fuel)
}

pub fn execute_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> Result<Executed, Error> {
    crate::ensure_host_installed();
    flick_vm_reference::execute_program(heap, program, entry, arguments, fuel)
}

pub fn execute_main_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> Result<Executed, Error> {
    crate::ensure_host_installed();
    flick_vm_reference::execute_main_program(heap, program, entry, fuel)
}

pub fn execute_main_program_outcome_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_main_program_outcome_with_host(
        heap, program, entry, fuel, host_mode,
    )
}

pub fn execute_main_program_outcome_with_args(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_main_program_outcome_with_args(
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
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_main_program_outcome_with_sink(
        heap,
        program,
        entry,
        fuel,
        host_mode,
        program_args,
        console_sink,
    )
}

pub fn execute_rooted_main_program_outcome_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_rooted_main_program_outcome_with_host(
        heap, program, entry, root, fuel, host_mode,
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
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_rooted_main_program_outcome_with_args(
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
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_rooted_main_program_outcome_with_sink(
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

pub fn execute_program_traced(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
) -> (ExecutionReport, ExecutionTrace) {
    crate::ensure_host_installed();
    flick_vm_reference::execute_program_traced(heap, program, entry, arguments, fuel)
}

pub fn execute_main_program_traced(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
) -> (ExecutionReport, ExecutionTrace) {
    crate::ensure_host_installed();
    flick_vm_reference::execute_main_program_traced(heap, program, entry, fuel)
}

pub fn execute_rooted_main_program_traced(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
) -> (ExecutionReport, ExecutionTrace) {
    crate::ensure_host_installed();
    flick_vm_reference::execute_rooted_main_program_traced(heap, program, entry, root, fuel)
}

pub fn execute_sandboxed_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    arguments: Vec<Value>,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_sandboxed_program_outcome(
        heap, program, entry, arguments, host_mode, sandbox,
    )
}

pub fn execute_sandboxed_main_program_outcome(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
) -> ExecutionReport {
    crate::ensure_host_installed();
    flick_vm_reference::execute_sandboxed_main_program_outcome(
        heap, program, entry, host_mode, sandbox,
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
) -> Result<Vec<TestCaseResult>, Error> {
    crate::ensure_host_installed();
    flick_vm_reference::execute_tests_program(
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
) -> Result<Vec<TestCaseResult>, Error> {
    crate::ensure_host_installed();
    flick_vm_reference::execute_tests_program_with_host(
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
) -> Result<TestRunOutcome, Error> {
    crate::ensure_host_installed();
    flick_vm_reference::execute_tests_program_with_options(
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
) -> Result<Vec<DiscoveredTest>, Error> {
    crate::ensure_host_installed();
    flick_vm_reference::discover_tests_program_with_host(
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

#[cfg(feature = "vm-plugins")]
use crate::plugins::Linked;
#[cfg(feature = "vm-plugins")]
use crate::sandbox::CapabilitySet;
#[cfg(feature = "vm-plugins")]
use flick_vm_core::PluginInvoker;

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
) -> ExecutionReport {
    crate::ensure_host_installed();
    let invoker: Arc<dyn PluginInvoker> = plugins.as_invoker();
    flick_vm_reference::execute_main_with_plugins(
        heap,
        program,
        entry,
        root,
        host_mode,
        sandbox,
        &invoker,
        program_args,
        console_sink,
    )
}

#[cfg(feature = "vm-plugins")]
#[expect(
    clippy::too_many_arguments,
    reason = "plugin test discovery entrypoint"
)]
pub fn discover_tests_with_plugins(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: &Linked,
) -> Result<Vec<DiscoveredTest>, Error> {
    crate::ensure_host_installed();
    let invoker: Arc<dyn PluginInvoker> = plugins.as_invoker();
    flick_vm_reference::discover_tests_with_plugins(
        heap,
        program,
        entry,
        root,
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
pub fn execute_tests_with_plugins(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: &Linked,
) -> Result<TestRunOutcome, Error> {
    crate::ensure_host_installed();
    let invoker: Arc<dyn PluginInvoker> = plugins.as_invoker();
    flick_vm_reference::execute_tests_with_plugins(
        heap,
        program,
        entry,
        root,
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
    host_services: HostServices,
    sandbox: &SandboxConfig,
    plugins: &Linked,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> ExecutionReport {
    crate::ensure_host_installed();
    let invoker: Arc<dyn PluginInvoker> = plugins.as_invoker();
    flick_vm_reference::execute_main_with_plugins_and_services(
        heap,
        program,
        entry,
        root,
        host_mode,
        host_services,
        sandbox,
        &invoker,
        program_args,
        console_sink,
    )
}

// Crate-internal session, image, attach, and embed hooks.
#[cfg(all(not(feature = "ffi"), not(target_arch = "wasm32")))]
pub(crate) use flick_vm_reference::execute_image_main_measured;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub(crate) use flick_vm_reference::execute_image_main_with_bridge as execute_main_with_persistent_state;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub(crate) use flick_vm_reference::execute_image_main_with_bridge_measured as execute_image_main_measured;
#[cfg(not(all(feature = "ffi", not(target_arch = "wasm32"))))]
pub(crate) use flick_vm_reference::execute_main_with_persistent_state;
pub(crate) use flick_vm_reference::{
    build_session_layer_value, execute_program_with_persistent_state, execute_session_apply,
    execute_session_apply_unary, execute_session_step, execute_session_step_ephemeral,
    release_staged_cells_and_lazies, start_reference_step, start_session_eval, step_reference_n,
    step_session_eval,
};
#[cfg(not(target_arch = "wasm32"))]
pub(crate) use flick_vm_reference::{start_embed_call, step_embed_call};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub(crate) use flick_vm_reference::{start_main_reference, step_main_reference};
