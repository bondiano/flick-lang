//! Synchronous calls and cooperative non-blocking scheduler entry points for
//! `flick-vm-c`.

use std::{ptr, slice};

use flick_vm::embed::{CallOutcome, EmbedStepOutcome, EmbedValue, HostTaskId};

use crate::handles::{FlickFn, FlickVal, FlickVm, limit_kind_to_status};
use crate::{FlickStatus, FlickStepKind, FlickStepResult, ffi_status};

/// Reads `argc` borrowed `const FlickVal *` arguments from `argv`.
///
/// # Safety
/// If `argc > 0`, `argv` must point to `argc` readable non-null `FlickVal` pointers.
unsafe fn read_argv(
    arg_count: usize,
    arg_ptrs: *const *const FlickVal,
) -> Result<Vec<EmbedValue>, FlickStatus> {
    if arg_count == 0 {
        return Ok(Vec::new());
    }
    if arg_ptrs.is_null() {
        return Err(FlickStatus::ErrInvalidArg);
    }
    // SAFETY: Caller guarantees `arg_ptrs` points to `arg_count` readable pointers.
    let ptrs = unsafe { slice::from_raw_parts(arg_ptrs, arg_count) };
    let mut out = Vec::with_capacity(arg_count);
    for &p in ptrs {
        // SAFETY: Null-checked; caller guarantees every non-null entry is a valid `FlickVal`.
        let Some(val) = (unsafe { p.as_ref() }) else {
            return Err(FlickStatus::ErrInvalidArg);
        };
        out.push(val.value.clone());
    }
    Ok(out)
}

fn empty_step_result() -> FlickStepResult {
    FlickStepResult {
        kind: FlickStepKind::Completed,
        status: FlickStatus::Ok,
        fuel_used: 0,
        pending_tasks: 0,
        first_pending_task_id: 0,
        has_next_timer_ns: false,
        next_timer_ns: 0,
        value: ptr::null_mut(),
    }
}

fn apply_call_outcome(
    vm: &mut FlickVm,
    outcome: CallOutcome,
    out_val: &mut *mut FlickVal,
) -> FlickStatus {
    match outcome {
        CallOutcome::Returned(val) => {
            *out_val = FlickVal::into_owned_box(val, Some(vm.child_handles.clone()));
            FlickStatus::Ok
        }
        CallOutcome::TypedError(err_val) => {
            vm.set_error(format!("Flick typed error: {err_val:?}"));
            *out_val = FlickVal::into_owned_box(err_val, Some(vm.child_handles.clone()));
            FlickStatus::ErrTypedError
        }
        CallOutcome::LimitExceeded(kind) => {
            vm.set_error(kind.to_string());
            limit_kind_to_status(kind)
        }
        CallOutcome::CapabilityDenied {
            capability,
            binding,
        } => {
            vm.set_error(format!("capability `{capability}` denied for `{binding}`"));
            FlickStatus::ErrCapabilityDenied
        }
        CallOutcome::Fault(msg) => {
            vm.set_error(msg);
            FlickStatus::ErrInternal
        }
    }
}

fn write_step_outcome(
    vm: &mut FlickVm,
    step: EmbedStepOutcome,
    out_step: &mut FlickStepResult,
) -> FlickStatus {
    *out_step = empty_step_result();
    match step {
        EmbedStepOutcome::Yielded { fuel_used } => {
            out_step.kind = FlickStepKind::Yielded;
            out_step.status = FlickStatus::Ok;
            out_step.fuel_used = fuel_used;
            FlickStatus::Ok
        }
        EmbedStepOutcome::Idle {
            pending_host_tasks,
            next_timer_ns,
        } => {
            out_step.kind = FlickStepKind::Idle;
            out_step.status = FlickStatus::Ok;
            out_step.pending_tasks = pending_host_tasks.len();
            out_step.first_pending_task_id = pending_host_tasks.first().map_or(0, |id| id.as_u64());
            if let Some(ns) = next_timer_ns {
                out_step.has_next_timer_ns = true;
                out_step.next_timer_ns = ns;
            }
            FlickStatus::Ok
        }
        EmbedStepOutcome::Completed(outcome) => {
            out_step.kind = FlickStepKind::Completed;
            let mut val_ptr = ptr::null_mut();
            let status = apply_call_outcome(vm, outcome, &mut val_ptr);
            out_step.status = status;
            out_step.value = val_ptr;
            FlickStatus::Ok
        }
    }
}

/// Calls `fn_handle` synchronously on `vm`, storing an owned result (or typed
/// error payload when returning `FLICK_ERR_TYPED_ERROR`) in `*out_result`.
///
/// # Safety
/// Non-null `vm`, `fn_handle`, `out_result`, and `arg_count` entries of `arg_ptrs`
/// must be valid pointers for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_call(
    vm: *mut FlickVm,
    fn_handle: *const FlickFn,
    arg_count: usize,
    arg_ptrs: *const *const FlickVal,
    out_result: *mut *mut FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked before clearing out-parameter.
        if let Some(slot) = unsafe { out_result.as_mut() } {
            *slot = ptr::null_mut();
        }
        // SAFETY: Null-checked; caller grants exclusive access to `vm` and readable `fn_handle`.
        let (Some(vm), Some(fn_handle)) = (unsafe { vm.as_mut() }, unsafe { fn_handle.as_ref() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        // SAFETY: Caller guarantees `arg_ptrs` has `arg_count` readable `FlickVal` pointers.
        let values = match unsafe { read_argv(arg_count, arg_ptrs) } {
            Ok(values) => values,
            Err(status) => {
                vm.set_error("invalid argument vector");
                return status;
            }
        };
        if let Err(err) = vm.inner.start_call(&fn_handle.export, &values) {
            return vm.record_embed_error(&err);
        }
        match vm.inner.run_until_idle() {
            Ok(EmbedStepOutcome::Completed(outcome)) => {
                let mut val_ptr = ptr::null_mut();
                let status = apply_call_outcome(vm, outcome, &mut val_ptr);
                // SAFETY: Null-checked before writing optional `out_result`.
                if let Some(slot) = unsafe { out_result.as_mut() } {
                    *slot = val_ptr;
                } else if !val_ptr.is_null() {
                    // SAFETY: `val_ptr` was just allocated by `apply_call_outcome`.
                    let _ = unsafe { Box::from_raw(val_ptr) };
                }
                status
            }
            Ok(EmbedStepOutcome::Idle {
                pending_host_tasks, ..
            }) => {
                let _ = vm.inner.abandon_call();
                vm.set_error(format!(
                    "call suspended waiting on {} host task(s); use flick_vm_start_call/step/wake_task",
                    pending_host_tasks.len()
                ));
                FlickStatus::ErrIdle
            }
            Ok(EmbedStepOutcome::Yielded { .. }) => {
                let _ = vm.inner.abandon_call();
                vm.set_error("unexpected Yielded from run_until_idle");
                FlickStatus::ErrInternal
            }
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Starts a cooperative, non-blocking call to `fn_handle` on `vm`.
///
/// # Safety
/// Non-null `vm`, `fn_handle`, and `arg_count` entries of `arg_ptrs` must be valid pointers.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_start_call(
    vm: *mut FlickVm,
    fn_handle: *const FlickFn,
    arg_count: usize,
    arg_ptrs: *const *const FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive access to `vm` and readable `fn_handle`.
        let (Some(vm), Some(fn_handle)) = (unsafe { vm.as_mut() }, unsafe { fn_handle.as_ref() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        // SAFETY: Caller guarantees `arg_ptrs` has `arg_count` readable `FlickVal` pointers.
        let values = match unsafe { read_argv(arg_count, arg_ptrs) } {
            Ok(values) => values,
            Err(status) => {
                vm.set_error("invalid argument vector");
                return status;
            }
        };
        match vm.inner.start_call(&fn_handle.export, &values) {
            Ok(_) => FlickStatus::Ok,
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Advances an active call on `vm` by at most `fuel` VM steps without blocking.
///
/// # Safety
/// Non-null `vm` and `out_step` must be valid pointers with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_step(
    vm: *mut FlickVm,
    fuel: u64,
    out_step: *mut FlickStepResult,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive access to `vm` and writable `out_step`.
        let (Some(vm), Some(out_step)) = (unsafe { vm.as_mut() }, unsafe { out_step.as_mut() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        *out_step = empty_step_result();
        vm.clear_error();
        match vm.inner.step(fuel) {
            Ok(step) => write_step_outcome(vm, step, out_step),
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Advances an active call on `vm` until it completes or parks idle without blocking.
///
/// # Safety
/// Non-null `vm` and `out_step` must be valid pointers with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_run_until_idle(
    vm: *mut FlickVm,
    out_step: *mut FlickStepResult,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive access to `vm` and writable `out_step`.
        let (Some(vm), Some(out_step)) = (unsafe { vm.as_mut() }, unsafe { out_step.as_mut() })
        else {
            return FlickStatus::ErrInvalidArg;
        };
        *out_step = empty_step_result();
        vm.clear_error();
        match vm.inner.run_until_idle() {
            Ok(step) => write_step_outcome(vm, step, out_step),
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Resumes a parked host task `task_id` with a successful `value`.
///
/// # Safety
/// Non-null `vm` and `value` must point to live handles.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_wake_task(
    vm: *mut FlickVm,
    task_id: u64,
    value: *const FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive access to `vm` and readable `value`.
        let (Some(vm), Some(value)) = (unsafe { vm.as_mut() }, unsafe { value.as_ref() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        match vm
            .inner
            .wake_host_task(HostTaskId::new(task_id), &value.value)
        {
            Ok(()) => FlickStatus::Ok,
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Fails a parked host task `task_id` with a typed Flick error payload `error`.
///
/// # Safety
/// Non-null `vm` and `error` must point to live handles.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_fail_task(
    vm: *mut FlickVm,
    task_id: u64,
    error: *const FlickVal,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive access to `vm` and readable `error`.
        let (Some(vm), Some(error)) = (unsafe { vm.as_mut() }, unsafe { error.as_ref() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        match vm
            .inner
            .fail_host_task(HostTaskId::new(task_id), &error.value)
        {
            Ok(()) => FlickStatus::Ok,
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Abandons any active cooperative call and cleans up all associated fibers/roots.
///
/// # Safety
/// If non-null, `vm` must point to a live [`FlickVm`] with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_abandon_call(vm: *mut FlickVm) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `vm`.
        let Some(vm) = (unsafe { vm.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        match vm.inner.abandon_call() {
            Ok(()) => FlickStatus::Ok,
            Err(err) => vm.record_embed_error(&err),
        }
    })
}
