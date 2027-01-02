//! VM lifecycle, handle counters, image loading, export lookup, and host
//! callback registration for `flick-vm-c`.

use std::ffi::{c_char, c_void};
use std::sync::atomic::Ordering;
use std::{ptr, slice};

use flick_vm::embed::{EmbedValue, HostCallOutcome, HostTaskId};
use flick_vm::sandbox::SandboxConfig;

use crate::handles::{FlickConfig, FlickFn, FlickVal, FlickVm, GLOBAL_LIVE_HANDLES, read_c_str};
use crate::{FlickHostAction, FlickHostFn, FlickStatus, ffi_or, ffi_ptr, ffi_status};

static EMPTY_CSTR: &[u8] = b"\0";

/// Returns the total number of live `flick-vm-c` handles process-wide.
#[unsafe(no_mangle)]
pub extern "C" fn flick_vm_global_live_handles() -> usize {
    ffi_or(0, || GLOBAL_LIVE_HANDLES.load(Ordering::Acquire))
}

/// Returns the number of live child handles (functions and VM-returned values)
/// associated with `vm`.
///
/// # Safety
/// If non-null, `vm` must point to a live [`FlickVm`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_live_handles(vm: *const FlickVm) -> usize {
    ffi_or(0, || {
        // SAFETY: Null-checked; caller provides a valid readable `FlickVm` pointer.
        let Some(vm) = (unsafe { vm.as_ref() }) else {
            return 0;
        };
        vm.child_handles.load(Ordering::Acquire)
    })
}

/// Creates a new embedded VM configured with `cfg` (or `SandboxConfig::untrusted()` if `NULL`).
///
/// # Safety
/// If non-null, `cfg` must point to a live [`FlickConfig`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_new(cfg: *const FlickConfig) -> *mut FlickVm {
    ffi_ptr(|| {
        let sandbox = if cfg.is_null() {
            SandboxConfig::untrusted()
        } else {
            // SAFETY: Non-null; caller provides a valid readable `FlickConfig` pointer.
            unsafe { &*cfg }.inner.clone()
        };
        Box::into_raw(Box::new(FlickVm::new(sandbox)))
    })
}

/// Abandons any active call, drops persistent VM roots, and verifies zero heap leaks.
///
/// # Safety
/// If non-null, `vm` must point to a live [`FlickVm`] with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_shutdown(vm: *mut FlickVm) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `vm`.
        let Some(vm) = (unsafe { vm.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        match vm.inner.shutdown() {
            Ok(()) => FlickStatus::Ok,
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Shuts down and frees `vm`. `NULL` is a no-op.
///
/// # Safety
/// If non-null, `vm` must have been created by [`flick_vm_new`] and not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_free(vm: *mut FlickVm) {
    ffi_or((), || {
        if !vm.is_null() {
            // SAFETY: Caller transfers ownership of a pointer created by `flick_vm_new`.
            let _ = unsafe { Box::from_raw(vm) };
        }
    });
}

/// Returns the last error message recorded on `vm` as a borrowed NUL-terminated UTF-8 string.
///
/// # Safety
/// If non-null, `vm` must point to a live [`FlickVm`]; the returned pointer borrows from `vm`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_last_error(vm: *const FlickVm) -> *const c_char {
    ffi_or(EMPTY_CSTR.as_ptr().cast::<c_char>(), || {
        // SAFETY: Null-checked; caller provides a valid readable `FlickVm` pointer.
        let Some(vm) = (unsafe { vm.as_ref() }) else {
            return EMPTY_CSTR.as_ptr().cast::<c_char>();
        };
        vm.last_error.as_ptr()
    })
}

/// Returns the currently live counted-heap bytes inside `vm`.
///
/// # Safety
/// If non-null, `vm` must point to a live [`FlickVm`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_heap_live_bytes(vm: *const FlickVm) -> usize {
    ffi_or(0, || {
        // SAFETY: Null-checked; caller provides a valid readable `FlickVm` pointer.
        let Some(vm) = (unsafe { vm.as_ref() }) else {
            return 0;
        };
        vm.inner.heap_live_bytes()
    })
}

/// Configures the per-drop work budget for `vm` (`0` restores unbounded eager drops).
///
/// # Safety
/// If non-null, `vm` must point to a live [`FlickVm`] with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_set_drop_budget(vm: *mut FlickVm, budget: usize) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `vm`.
        let Some(vm) = (unsafe { vm.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        vm.inner.set_drop_budget((budget > 0).then_some(budget));
        FlickStatus::Ok
    })
}

/// Returns the number of queued deferred drop items waiting to be drained on `vm`.
///
/// # Safety
/// If non-null, `vm` must point to a live [`FlickVm`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_pending_drops(vm: *const FlickVm) -> usize {
    ffi_or(0, || {
        // SAFETY: Null-checked; caller provides a valid readable `FlickVm` pointer.
        let Some(vm) = (unsafe { vm.as_ref() }) else {
            return 0;
        };
        vm.inner.pending_drop_count()
    })
}

/// Drains up to `budget` queued deferred drop items on `vm` (frame-boundary hook).
/// Writes the number of items drained to `*out_drained` when non-null.
///
/// # Safety
/// Non-null `vm` must have exclusive access; if non-null, `out_drained` must be writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_drain_drops(
    vm: *mut FlickVm,
    budget: usize,
    out_drained: *mut usize,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `vm`.
        let Some(vm) = (unsafe { vm.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        match vm.inner.drain_drops(budget) {
            Ok(drained) => {
                if !out_drained.is_null() {
                    // SAFETY: Null-checked; caller provides a valid writable pointer.
                    unsafe { *out_drained = drained };
                }
                FlickStatus::Ok
            }
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Verifies and loads a `.fvm` binary image from memory into `vm`.
///
/// # Safety
/// Non-null `vm` must have exclusive access; when `len > 0`, `bytes` must be readable for `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_load_image_bytes(
    vm: *mut FlickVm,
    bytes: *const u8,
    len: usize,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `vm`.
        let Some(vm) = (unsafe { vm.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        if bytes.is_null() && len > 0 {
            vm.set_error("image bytes pointer is null with non-zero length");
            return FlickStatus::ErrInvalidArg;
        }
        let slice = if len == 0 {
            &[][..]
        } else {
            // SAFETY: Non-null and caller guarantees `len` readable bytes at `bytes`.
            unsafe { slice::from_raw_parts(bytes, len) }
        };
        match vm.inner.load_image_bytes(slice) {
            Ok(_) => FlickStatus::Ok,
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Reads, verifies, and loads a `.fvm` image file from `path` into `vm`.
///
/// # Safety
/// Non-null `vm` must have exclusive access, and non-null `path` must be NUL-terminated UTF-8.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_load_image_file(
    vm: *mut FlickVm,
    path: *const c_char,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `vm`.
        let Some(vm) = (unsafe { vm.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        // SAFETY: `read_c_str` validates non-null and UTF-8.
        let Ok(path_str) = (unsafe { read_c_str(path) }) else {
            vm.set_error("invalid UTF-8 or null image path");
            return FlickStatus::ErrInvalidArg;
        };
        match vm.inner.load_image_file(path_str) {
            Ok(_) => FlickStatus::Ok,
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Looks up an exported callable function on `vm`.
///
/// # Safety
/// Non-null `vm` and `out_fn` must be valid, and `module`/`name` NUL-terminated UTF-8 strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_lookup_export(
    vm: *mut FlickVm,
    module: *const c_char,
    name: *const c_char,
    out_fn: *mut *mut FlickFn,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive access to `vm` and writable `out_fn`.
        let (Some(vm), Some(out_fn)) = (unsafe { vm.as_mut() }, unsafe { out_fn.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        *out_fn = ptr::null_mut();
        vm.clear_error();
        // SAFETY: `read_c_str` validates non-null and UTF-8.
        let (Ok(module_str), Ok(name_str)) =
            (unsafe { read_c_str(module) }, unsafe { read_c_str(name) })
        else {
            vm.set_error("invalid UTF-8 or null module/export name");
            return FlickStatus::ErrInvalidArg;
        };
        match vm.inner.lookup_export(module_str, name_str) {
            Ok(export) => {
                let handle = FlickFn::new(export, vm.child_handles.clone());
                *out_fn = Box::into_raw(Box::new(handle));
                FlickStatus::Ok
            }
            Err(err) => vm.record_embed_error(&err),
        }
    })
}

/// Returns the closed Flick type of `fn_handle` as a borrowed NUL-terminated UTF-8 string.
///
/// # Safety
/// If non-null, `fn_handle` must point to a live [`FlickFn`]; the pointer borrows from it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_fn_type_string(fn_handle: *const FlickFn) -> *const c_char {
    ffi_or(EMPTY_CSTR.as_ptr().cast::<c_char>(), || {
        // SAFETY: Null-checked; caller provides a valid readable `FlickFn` pointer.
        let Some(fn_handle) = (unsafe { fn_handle.as_ref() }) else {
            return EMPTY_CSTR.as_ptr().cast::<c_char>();
        };
        fn_handle.type_cstr.as_ptr()
    })
}

/// Returns the parameter arity of `fn_handle` (or `0` if `NULL`).
///
/// # Safety
/// If non-null, `fn_handle` must point to a live [`FlickFn`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_fn_arity(fn_handle: *const FlickFn) -> usize {
    ffi_or(0, || {
        // SAFETY: Null-checked; caller provides a valid readable `FlickFn` pointer.
        let Some(fn_handle) = (unsafe { fn_handle.as_ref() }) else {
            return 0;
        };
        fn_handle.export.arity()
    })
}

/// Frees a function handle obtained from [`flick_vm_lookup_export`]. `NULL` is a no-op.
///
/// # Safety
/// If non-null, `fn_handle` must have been returned by [`flick_vm_lookup_export`] and not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_fn_free(fn_handle: *mut FlickFn) {
    ffi_or((), || {
        if !fn_handle.is_null() {
            // SAFETY: Caller transfers ownership of a pointer produced by `flick_vm_lookup_export`.
            let _ = unsafe { Box::from_raw(fn_handle) };
        }
    });
}

/// Registers a synchronous or suspending C host callback on `vm`.
///
/// # Safety
/// Non-null `vm` must have exclusive access, `from`/`name`/`signature` must be
/// NUL-terminated UTF-8 strings, and `callback` + `userdata` must remain valid
/// whenever `vm` invokes the host function.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_vm_register_host_fn(
    vm: *mut FlickVm,
    from: *const c_char,
    name: *const c_char,
    signature: *const c_char,
    callback: Option<FlickHostFn>,
    userdata: *mut c_void,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `vm`.
        let Some(vm) = (unsafe { vm.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        vm.clear_error();
        let Some(cb) = callback else {
            vm.set_error("host callback function pointer is null");
            return FlickStatus::ErrInvalidArg;
        };
        // SAFETY: `read_c_str` validates non-null and UTF-8.
        let (Ok(from_str), Ok(name_str), Ok(sig_str)) = (
            unsafe { read_c_str(from) },
            unsafe { read_c_str(name) },
            unsafe { read_c_str(signature) },
        ) else {
            vm.set_error("invalid UTF-8 or null host registration string");
            return FlickStatus::ErrInvalidArg;
        };
        let res = vm
            .inner
            .register_host_fn(from_str, name_str, sig_str, move |ctx, args| {
                if args.iter().any(|arg| arg.as_lease().is_some()) {
                    return Err("a C host function cannot take a lease".to_owned());
                }
                let borrowed_vals: Vec<FlickVal> =
                    args.iter().cloned().map(FlickVal::borrowed).collect();
                let arg_ptrs: Vec<*const FlickVal> =
                    borrowed_vals.iter().map(ptr::from_ref).collect();
                let mut out_result: *mut FlickVal = ptr::null_mut();
                let mut out_task_id: u64 = ctx.next_task_id().as_u64();
                let argv_ptr = if arg_ptrs.is_empty() {
                    ptr::null()
                } else {
                    arg_ptrs.as_ptr()
                };
                // SAFETY: `cb` is a valid C function pointer supplied by the embedder,
                // `argv_ptr` points to `arg_ptrs.len()` valid borrowed `FlickVal` pointers
                // alive for the duration of this call, and `out_result`/`out_task_id` are
                // valid stack out-pointers.
                let action = unsafe {
                    cb(
                        userdata,
                        arg_ptrs.len(),
                        argv_ptr,
                        &raw mut out_result,
                        &raw mut out_task_id,
                    )
                };
                let taken_val = if out_result.is_null() {
                    None
                } else {
                    // SAFETY: Callback contract transfers ownership of an owned `FlickVal`.
                    let mut boxed = unsafe { Box::from_raw(out_result) };
                    Some(boxed.take_value())
                };
                match action {
                    FlickHostAction::Ready => Ok(HostCallOutcome::Ready(
                        taken_val.unwrap_or(EmbedValue::Unit),
                    )),
                    FlickHostAction::Suspend => {
                        Ok(HostCallOutcome::Suspend(HostTaskId::new(out_task_id)))
                    }
                    FlickHostAction::TypedError => Ok(HostCallOutcome::TypedError(
                        taken_val.unwrap_or(EmbedValue::Unit),
                    )),
                    FlickHostAction::Fault => {
                        let msg = taken_val
                            .and_then(|v| match v {
                                EmbedValue::String(s) => Some(s),
                                _ => None,
                            })
                            .unwrap_or_else(|| "host callback fault".to_owned());
                        Ok(HostCallOutcome::Fault(msg))
                    }
                }
            });
        match res {
            Ok(()) => FlickStatus::Ok,
            Err(err) => vm.record_embed_error(&err),
        }
    })
}
