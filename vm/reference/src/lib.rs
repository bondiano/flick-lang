//! Reference: the reference-counted ownership-IR executor specified in
//! `docs/formal/memory.md`, executing `dup`/`drop`/`reuse` directly over
//! [`flick_vm_core::Heap`] and delegating primitives and host hooks to
//! [`flick_vm_stdlib`].
//!
//! Strictly `#![forbid(unsafe_code)]` and `wasm32`-clean.

#![forbid(unsafe_code)]
#![allow(
    clippy::many_single_char_names,
    reason = "reference executor algorithms use concise mathematical names matching the formal specs"
)]

#[cfg(test)]
mod aggregate_tests;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
mod foreign_wire;
pub mod lean_rules;
pub mod program;
pub mod standalone;

pub use flick_vm_core::{
    ArenaHandle, ArenaView, Capability, CauseToken, CellHandle, ClosureParts, Data, DefectClass,
    DefectCode, DefectSpec, DictLabelId, Error, Executed, ExecutionReport, Heap, IteratorHandle,
    LanguageExit, LazyHandle, LimitKind, ObjectId, ObjectToken, OwnerHandle, ProgramOutcome,
    Reason, Stats, TestCaseResult, Value, VarHandle, next_execution_id,
};
pub use flick_vm_stdlib::{
    DRAW, HostMode, HostServices, MILLIS, MONOTONIC_NANOS, NANOS,
    session_types::{
        SessionHandlerKind, SessionPersistentState, SessionRunSpec, SessionStepStatus,
        SessionSyntheticCodes,
    },
    test_helpers::{DiscoveredTest, OnlyMode, TestRunOptions, TestRunOutcome, format_forbid_only},
};
pub use lean_rules::{
    ExecutionTrace, LeanRule, TraceEvent, lean_rule_for_exit, lean_rule_for_instruction,
    lean_rule_for_intrinsic, lean_rule_for_operation,
};
#[cfg(not(target_arch = "wasm32"))]
pub use program::{
    EmbedCallStep, EmbedHostBridge, EmbedHostResult, abandon_embed_call,
    execute_image_main_measured, execute_image_main_with_bridge_measured, fail_embed_host_task,
    has_pending_embed_host_task, list_pending_embed_host_tasks, start_embed_call, step_embed_call,
    wake_embed_host_task,
};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub use program::{
    MainReferenceSliceResult, SuspendedMainReference, abort_main_reference, start_main_reference,
    step_main_reference,
};
pub use program::{
    ReferenceStepResult, SuspendedReference, SuspendedSessionEval, abandon_session_eval,
    abort_reference_step, allocate_execution_id, build_session_layer_value,
    discover_tests_program_with_host, execute_main_program, execute_main_program_outcome,
    execute_main_program_outcome_with_args, execute_main_program_outcome_with_host,
    execute_main_program_outcome_with_sink, execute_main_program_traced,
    execute_main_with_persistent_state, execute_program, execute_program_outcome,
    execute_program_traced, execute_program_with_persistent_state,
    execute_rooted_main_program_outcome, execute_rooted_main_program_outcome_with_args,
    execute_rooted_main_program_outcome_with_host, execute_rooted_main_program_outcome_with_sink,
    execute_rooted_main_program_traced, execute_sandboxed_main_program_outcome,
    execute_sandboxed_program_outcome, execute_session_apply, execute_session_apply_unary,
    execute_session_step, execute_session_step_ephemeral, execute_tests_program,
    execute_tests_program_with_host, execute_tests_program_with_options,
    release_staged_cells_and_lazies, shutdown_persistent_state, start_reference_step,
    start_session_eval, step_reference_n, step_session_eval,
};
#[cfg(feature = "vm-plugins")]
pub use program::{
    discover_tests_with_plugins, execute_main_with_plugins, execute_tests_with_plugins,
};
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub use program::{
    execute_image_main_with_bridge, execute_main_program_outcome_with_bridge,
    execute_main_with_bridge_and_inits, execute_rooted_main_program_outcome_with_bridge,
    execute_tests_program_with_bridge,
};
#[cfg(feature = "vm-plugins")]
pub use program::{execute_main_with_plugins, execute_main_with_plugins_and_services};
pub use standalone::execute;
