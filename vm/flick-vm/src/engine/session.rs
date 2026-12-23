//! Persistent-session bytecode preparation, hot-swap extension, and session
//! execution facade over `flick_vm_engine::session`.

use std::collections::BTreeSet;

use flick_core::ir::memory::{CodeId, Name, Program};
use flick_vm_engine::native::compiled::CompiledLoopTable;
use flick_vm_engine::native::region::CompiledRegionModule;
use flick_vm_engine::session as engine_session;

use crate::engine::native::{BailoutHook, ExecutionCounters, RegionBailoutHook};
use crate::engine::{PrepareError, PrepareOpts, Prepared};
use crate::reference::{ExecutionReport, Heap, HostMode, SessionPersistentState, Value};
use crate::sandbox::SandboxConfig;
use crate::stdlib::{ConsoleSink, HostCallbacks};

/// Validates `program` and prepares an Engine register bytecode image for
/// `entry`, optional `root`, and any `extra_codes`.
pub fn prepare_session(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_session::prepare_session(program, entry, root, extra_codes)
}

/// Validates `program` and prepares an Engine register bytecode image for a
/// persistent session that runs plugin preparation passes before bytecode
/// verification.
#[cfg(feature = "vm-plugins")]
pub fn prepare_session_for_plugins(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_session::prepare_session_for_plugins(program, entry, root, extra_codes)
}

#[cfg(feature = "vm-plugins")]
pub fn prepare_session_for_plugins_with_opts(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
    opts: PrepareOpts,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_session::prepare_session_for_plugins_with_opts(program, entry, root, extra_codes, opts)
}

/// Validates `program` and prepares a session/warm-image Engine register
/// bytecode image with explicit preparation optimization options `opts`.
pub fn prepare_session_with_opts(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    extra_codes: &BTreeSet<CodeId>,
    opts: PrepareOpts,
) -> Result<Prepared, PrepareError> {
    crate::ensure_host_installed();
    engine_session::prepare_session_with_opts(program, entry, root, extra_codes, opts)
}

/// Extends an already-prepared Engine image in place after a hot swap.
pub fn extend_prepared(
    prepared: &mut Prepared,
    program: &Program,
    target_globals: &[Name],
    extra_codes: &BTreeSet<CodeId>,
) -> Result<(), PrepareError> {
    crate::ensure_host_installed();
    engine_session::extend_prepared(prepared, program, target_globals, extra_codes)
}

/// Executes a verified Engine [`Prepared`] image against persistent session
/// globals, cells, and lazies, with optional unary `arguments`.
#[expect(clippy::too_many_arguments, reason = "public session execution facade")]
pub fn execute_session_prepared<'h>(
    heap: &'h mut Heap,
    image: &Prepared,
    execution: usize,
    persistent: &mut SessionPersistentState,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
) -> ExecutionReport {
    crate::ensure_host_installed();
    engine_session::execute_session_prepared(
        heap,
        image,
        execution,
        persistent,
        entry,
        arguments,
        fuel,
        host_mode,
        host_callbacks,
    )
}

/// Executes a verified native session image (compiled loops + pure regions)
/// against persistent session state and returns deterministic execution counters.
#[expect(
    clippy::too_many_arguments,
    reason = "public native session execution facade"
)]
pub fn execute_session_prepared_native<'h>(
    heap: &'h mut Heap,
    image: &Prepared,
    loops: &CompiledLoopTable,
    regions: &CompiledRegionModule,
    execution: usize,
    persistent: &mut SessionPersistentState,
    entry: &Name,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    host_callbacks: Option<&'h mut (dyn HostCallbacks + 'static)>,
    hook: BailoutHook,
    region_hook: RegionBailoutHook,
) -> (ExecutionReport, ExecutionCounters) {
    crate::ensure_host_installed();
    engine_session::execute_session_prepared_native(
        heap,
        image,
        loops,
        regions,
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

/// Executes a prepared standalone `main` program on the Engine (or native code
/// when `native` is supplied) with persistent globals, cells, and lazies.
#[expect(
    clippy::too_many_arguments,
    reason = "public standalone warm-image execution facade"
)]
pub fn execute_prepared_main_with_persistent(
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
) -> ExecutionReport {
    crate::ensure_host_installed();
    engine_session::execute_prepared_main_with_persistent(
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
