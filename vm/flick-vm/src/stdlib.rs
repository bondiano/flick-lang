//! Tier-neutral standard primitive library, cooperative runtime helpers, and
//! host services facade over `flick-vm-stdlib` and `flick-vm-host`.

use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic, Intrinsic};

use crate::reference::{Error, Heap, Value};

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub use flick_vm_host::HostBridge;
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
pub use flick_vm_host::host::http_server::{HttpCounters, http_counters};
pub use flick_vm_stdlib::{
    Accounting, ConsoleSink, CountingHooks, DEFAULT_VIRTUAL_NOW_NS, DRAW, FIBER_QUANTUM,
    FuelCounter, HostCallbacks, HostContext, HostEnv, HostFetchRequest, HostFetchResponse,
    HostMode, HostServices, MILLIS, MONOTONIC_NANOS, NANOS, QUANTUM_VIRTUAL_NS, Unmetered, VmHooks,
    eval_binary, eval_binary_slice, eval_neg, eval_not, eval_primitive, eval_string_predicate,
    format_uncaught_cause, format_uncaught_raised, is_metered_primitive, parse_float, parse_number,
    show_value, values_equal, with_host_interrupt,
};
pub use flick_vm_stdlib::{cli, hooks, host, primitives, runtime};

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
