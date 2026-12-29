//! Thin C99 ABI crate (`flick-vm-c`) wrapping `flick_vm::embed`.
//!
//! All `unsafe` pointer conversions live in this crate, every `unsafe` block
//! documents its invariants with `// SAFETY:`, and every `extern "C"` entry
//! point catches panics so Rust unwinding never crosses the C ABI boundary.

mod call;
mod config;
mod handles;
#[cfg(feature = "dist-mobile")]
mod mobile;
#[cfg(feature = "dist-mobile")]
mod ui;
mod values;
mod vm;

use std::ffi::c_void;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr;

pub use call::{
    flick_vm_abandon_call, flick_vm_call, flick_vm_fail_task, flick_vm_run_until_idle,
    flick_vm_start_call, flick_vm_step, flick_vm_wake_task,
};
pub use config::{
    flick_config_free, flick_config_new, flick_config_set_capabilities, flick_config_set_fuel,
    flick_config_set_heap_bytes, flick_config_set_max_stack_depth, flick_config_set_wall_time_ms,
};
pub use handles::{FlickConfig, FlickFn, FlickVal, FlickVm};
#[cfg(feature = "dist-mobile")]
pub use mobile::{
    FlickMobile, flick_mobile_frame, flick_mobile_free, flick_mobile_new, flick_mobile_pointer,
    flick_mobile_tap,
};
#[cfg(feature = "dist-mobile")]
pub use ui::{
    FlickUi, flick_ui_abi_version, flick_ui_close, flick_ui_free, flick_ui_new, flick_ui_send,
    flick_ui_snapshot,
};
pub use values::{
    flick_val_as_bool, flick_val_as_bytes, flick_val_as_float, flick_val_as_int,
    flick_val_as_int64, flick_val_as_string, flick_val_bool, flick_val_bytes, flick_val_float,
    flick_val_free, flick_val_int, flick_val_int64, flick_val_kind, flick_val_list_get,
    flick_val_list_len, flick_val_list_new, flick_val_list_push, flick_val_record_get,
    flick_val_record_new, flick_val_record_set, flick_val_string, flick_val_string_len,
    flick_val_tuple_new, flick_val_tuple_push, flick_val_unit, flick_val_variant_new,
    flick_val_variant_push_field, flick_val_variant_tag,
};
pub use vm::{
    flick_fn_arity, flick_fn_free, flick_fn_type_string, flick_vm_free,
    flick_vm_global_live_handles, flick_vm_heap_live_bytes, flick_vm_last_error,
    flick_vm_live_handles, flick_vm_load_image_bytes, flick_vm_load_image_file,
    flick_vm_lookup_export, flick_vm_new, flick_vm_register_host_fn, flick_vm_shutdown,
};

/// Stable C status codes matching `flick_status_t` in `include/flick_vm.h`.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlickStatus {
    Ok = 0,
    ErrInvalidArg = 1,
    ErrImage = 2,
    ErrMissingExport = 3,
    ErrSignatureMismatch = 4,
    ErrTypeMismatch = 5,
    ErrCapabilityDenied = 6,
    ErrLimitFuel = 7,
    ErrLimitHeap = 8,
    ErrLimitWallTime = 9,
    ErrLimitStack = 10,
    ErrTypedError = 11,
    ErrIdle = 12,
    ErrInternal = 13,
}

/// Embeddable value discriminant matching `flick_val_kind_t` in `include/flick_vm.h`.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlickValKind {
    Unit = 0,
    Bool = 1,
    Int = 2,
    Int64 = 3,
    Float = 4,
    String = 5,
    Bytes = 6,
    List = 7,
    Tuple = 8,
    Record = 9,
    Variant = 10,
}

/// Step outcome discriminant matching `flick_step_kind_t` in `include/flick_vm.h`.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlickStepKind {
    Yielded = 0,
    Idle = 1,
    Completed = 2,
}

/// Step result struct matching `flick_step_result_t` in `include/flick_vm.h`.
#[repr(C)]
pub struct FlickStepResult {
    pub kind: FlickStepKind,
    pub status: FlickStatus,
    pub fuel_used: u64,
    pub pending_tasks: usize,
    pub first_pending_task_id: u64,
    pub has_next_timer_ns: bool,
    pub next_timer_ns: u64,
    pub value: *mut FlickVal,
}

/// Host callback action matching `flick_host_action_t` in `include/flick_vm.h`.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlickHostAction {
    Ready = 0,
    Suspend = 1,
    TypedError = 2,
    Fault = 3,
}

/// C host callback function pointer matching `flick_host_fn_t` in `include/flick_vm.h`.
pub type FlickHostFn = unsafe extern "C" fn(
    userdata: *mut c_void,
    argc: usize,
    argv: *const *const FlickVal,
    out_result: *mut *mut FlickVal,
    out_task_id: *mut u64,
) -> FlickHostAction;

pub(crate) fn ffi_status<F: FnOnce() -> FlickStatus>(f: F) -> FlickStatus {
    catch_unwind(AssertUnwindSafe(f)).unwrap_or(FlickStatus::ErrInternal)
}

pub(crate) fn ffi_ptr<T, F: FnOnce() -> *mut T>(f: F) -> *mut T {
    catch_unwind(AssertUnwindSafe(f)).unwrap_or(ptr::null_mut())
}

pub(crate) fn ffi_or<T, F: FnOnce() -> T>(default: T, f: F) -> T {
    catch_unwind(AssertUnwindSafe(f)).unwrap_or(default)
}
