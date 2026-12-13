//! Observer trait for trace recording, instrumentation, and debugger hooks.

use flick_vm_core::{CauseToken, Data, Error, OwnerHandle, Value};

/// Observes semantic kernel events without adding runtime cost on fast tiers.
///
/// The Engine tier uses [`NoopObserver`] (zero-sized) so trace hooks optimize
/// away, while the Reference tier records formal trace events and Lean rule
/// coverage.
pub trait KernelObserver {
    /// Records registration of a finalizer under `owner`.
    fn on_register_finalizer(&mut self, _owner: OwnerHandle, _has_handler: bool) {}

    /// Records snapshotting of `count` finalizers for `owner` close.
    fn on_snapshot_owner_fins(&mut self, _owner: OwnerHandle, _count: usize) {}

    /// Records popping/executing a finalizer under `owner`.
    fn on_pop_finalizer(&mut self, _owner: OwnerHandle) {}

    /// Records retirement of `owner` once empty.
    fn on_retire_owner(&mut self, _owner: OwnerHandle) {}

    /// Records a guard fallback taken during scalar handler evaluation.
    fn on_guard_fallback(&mut self) {}

    /// Records handler cache hit telemetry.
    fn on_handler_cache_hit(&mut self) {}

    /// Records a runtime error/defect before unwinding or recovery.
    fn on_error(&mut self, _err: &Error) {}

    /// Returns whether the debugger stopped on a raised failure/cause.
    fn on_debug_failure(
        &mut self,
        _cause: Option<&CauseToken>,
        _value: Option<&Value>,
        _msg: Option<&str>,
    ) {
    }

    /// Emits a structured semantic label when active tracing is enabled.
    fn on_semantic_event(&mut self, _tag: &'static str, _detail: Option<&Data>) {}
}

/// Zero-cost observer for production Engine execution and untraced runs.
#[derive(Debug, Default, Clone, Copy)]
pub struct NoopObserver;

impl KernelObserver for NoopObserver {}
