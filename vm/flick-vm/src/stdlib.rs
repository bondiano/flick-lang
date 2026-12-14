//! Tier-neutral standard primitive library, cooperative runtime helpers, and
//! host services facade over `flick-vm-stdlib` and `flick-vm-host`.

use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic, Intrinsic};

use crate::reference::{Error, Heap, Value};

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub use flick_vm_host::HostBridge;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
pub use flick_vm_host::host::http_server::{HttpCounters, http_counters};
pub use flick_vm_stdlib::{
    Accounting, ConsoleSink, CountingHooks, DEFAULT_VIRTUAL_NOW_NS, DRAW, DirectCbStep,
    DirectSortStep, FIBER_QUANTUM, FuelCounter, HostCallbacks, HostContext, HostEnv,
    HostFetchRequest, HostFetchResponse, HostMode, HostServices, ListCbState, ListCbStep,
    ListSortState, ListSortStep, MILLIS, MONOTONIC_NANOS, NANOS, QUANTUM_VIRTUAL_NS, Unmetered,
    VmHooks, eval_binary, eval_binary_slice, eval_list_concat_owned, eval_neg, eval_not,
    eval_primitive, eval_string_predicate, format_uncaught_cause, format_uncaught_raised,
    is_metered_primitive, parse_float, parse_number, resume_direct_sort_by, resume_list_cb,
    resume_sort_by, show_value, start_list_cb, start_sort_by, values_equal, with_host_interrupt,
};
pub use flick_vm_stdlib::{hooks, runtime};

/// Tier-neutral CLI builder and resumable runner facade over `flick_vm_stdlib::cli`.
pub mod cli {
    use flick_vm_stdlib::cli as stdlib_cli;

    pub use stdlib_cli::{CliMultiplicity, CliParam, CliRunState, CliSpec, CliStep, eval_builder};

    use crate::reference::{Error, Heap, Value};
    use crate::stdlib::VmHooks;

    /// Evaluates `CliIntrinsic::RunVersion` via the shared resumable runner.
    pub fn eval_run_version(
        heap: &mut Heap,
        args: &[Value],
        hooks: &mut dyn VmHooks,
    ) -> Result<CliStep, Error> {
        crate::ensure_host_installed();
        stdlib_cli::eval_run_version(heap, args, hooks)
    }

    /// Starts `Cli.run_version(version, spec, argv)` from borrowed arguments.
    pub fn start_run(
        heap: &mut Heap,
        args: &[Value],
        hooks: &mut dyn VmHooks,
    ) -> Result<CliStep, Error> {
        crate::ensure_host_installed();
        stdlib_cli::start_run(heap, args, hooks)
    }

    /// Resumes `state` after a `CliStep::Call` callback returned `returned`.
    pub fn resume_run(
        state: CliRunState,
        heap: &mut Heap,
        returned: Value,
        hooks: &mut dyn VmHooks,
    ) -> Result<CliStep, Error> {
        crate::ensure_host_installed();
        stdlib_cli::resume_run(state, heap, returned, hooks)
    }
}

/// Host mode, [`HostServices`], and host primitive/service dispatch facade over
/// `flick_vm_stdlib::host`.
pub mod host {
    use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic};
    use flick_vm_stdlib::host as stdlib_host;

    pub use stdlib_host::{
        DRAW, HostMode, HostServices, MILLIS, MONOTONIC_NANOS, NANOS, NativeHostOps,
        NativeHostState, error_format, format_uncaught_cause, format_uncaught_raised,
        run_primitive_pure, run_service_pure, sqlite_error,
    };

    use crate::reference::{Error, Heap, Value};
    use crate::stdlib::VmHooks;

    /// Evaluates a [`HostPrimitive`], installing native host hooks when enabled.
    pub fn run_with_hooks(
        heap: &mut Heap,
        primitive: HostPrimitive,
        value: &Value,
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        crate::ensure_host_installed();
        stdlib_host::run_with_hooks(heap, primitive, value, hooks)
    }

    /// Evaluates a [`HostServiceIntrinsic`], installing native host hooks when enabled.
    pub fn run_service_with_hooks(
        heap: &mut Heap,
        op: HostServiceIntrinsic,
        args: &[Value],
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        crate::ensure_host_installed();
        stdlib_host::run_service_with_hooks(heap, op, args, hooks)
    }
}

/// Standard primitive dispatch facade over `flick_vm_stdlib::primitives`.
pub mod primitives {
    use flick_core::ir::memory::Intrinsic;
    use flick_vm_stdlib::primitives as stdlib_primitives;

    #[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
    pub use stdlib_primitives::format_decimal;
    pub use stdlib_primitives::{
        IsaacRng, array_to_list, bigint_pattern_eq, binary_metered, concat_causes,
        describe_cause_report, describe_defect, duration_sleep_nanos, fails_to_dies_cause,
        first_defect_message, is_metered_primitive, join_causes, metered_primitive, neg, not,
        parse_float, parse_number, preview_property_value, show_utf16_string, show_value,
        string_predicate, strip_fail_and_add_interrupt, values_equal, without_interrupts_cause,
    };

    use crate::reference::{Error, Heap, Value};
    use crate::stdlib::VmHooks;

    /// Evaluates `echo` (`Debug(Echo)`).
    pub fn echo(
        heap: &mut Heap,
        arguments: &[Value],
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        crate::ensure_host_installed();
        stdlib_primitives::echo(heap, arguments, hooks)
    }

    /// Evaluates `PrintLine`, `Show`, or `Host(_)` intrinsics through `hooks`.
    pub fn intrinsic_with_hooks(
        heap: &mut Heap,
        kind: Intrinsic,
        value: &Value,
        hooks: &mut dyn VmHooks,
    ) -> Result<Value, Error> {
        crate::ensure_host_installed();
        stdlib_primitives::intrinsic_with_hooks(heap, kind, value, hooks)
    }
}

/// Evaluates `echo` (`Debug(Echo)`): writes its place and value to the
/// caller's stderr and returns the value.
pub fn eval_echo(
    heap: &mut Heap,
    arguments: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    crate::ensure_host_installed();
    flick_vm_stdlib::eval_echo(heap, arguments, hooks)
}

/// Evaluates `PrintLine`, `Show`, or `Host(_)` intrinsics through the caller's
/// [`VmHooks`] environment and accounting hooks.
pub fn eval_intrinsic(
    heap: &mut Heap,
    kind: Intrinsic,
    value: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    crate::ensure_host_installed();
    flick_vm_stdlib::eval_intrinsic(heap, kind, value, hooks)
}

/// Evaluates a Stage 5 host primitive (`HostPrimitive`) using the caller's [`VmHooks`].
pub fn eval_host_primitive(
    heap: &mut Heap,
    primitive: HostPrimitive,
    value: &Value,
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    crate::ensure_host_installed();
    flick_vm_stdlib::eval_host_primitive(heap, primitive, value, hooks)
}

/// Evaluates a native Rust VM host service intrinsic (`HostServiceIntrinsic`)
/// using the caller's [`VmHooks`].
pub fn eval_host_service(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    crate::ensure_host_installed();
    flick_vm_stdlib::eval_host_service(heap, op, args, hooks)
}
