//! `flick_config_*` C API functions.

use flick_vm::sandbox::CapabilitySet;

use crate::handles::FlickConfig;
use crate::{FlickStatus, ffi_or, ffi_ptr, ffi_status};

/// Allocates a new pure untrusted sandbox configuration handle.
#[unsafe(no_mangle)]
pub extern "C" fn flick_config_new() -> *mut FlickConfig {
    ffi_ptr(|| Box::into_raw(Box::new(FlickConfig::new())))
}

/// Frees a configuration handle created by [`flick_config_new`]. `NULL` is a no-op.
///
/// # Safety
/// If non-null, `cfg` must have been allocated by [`flick_config_new`] and not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_config_free(cfg: *mut FlickConfig) {
    ffi_or((), || {
        if !cfg.is_null() {
            // SAFETY: Caller transfers ownership of a pointer produced by `flick_config_new`.
            let _ = unsafe { Box::from_raw(cfg) };
        }
    });
}

/// Replaces the capability mask on `cfg`.
///
/// # Safety
/// If non-null, `cfg` must point to a live [`FlickConfig`] with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_config_set_capabilities(
    cfg: *mut FlickConfig,
    cap_mask: u32,
) -> FlickStatus {
    ffi_status(|| {
        let Some(caps) = u16::try_from(cap_mask)
            .ok()
            .and_then(CapabilitySet::from_bits)
        else {
            return FlickStatus::ErrInvalidArg;
        };
        // SAFETY: Checked for null below; caller owns `cfg` exclusively for this call.
        let Some(cfg) = (unsafe { cfg.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        cfg.inner.capabilities = caps;
        FlickStatus::Ok
    })
}

/// Sets the per-call execution fuel limit on `cfg` (`0` clears the limit).
///
/// # Safety
/// If non-null, `cfg` must point to a live [`FlickConfig`] with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_config_set_fuel(cfg: *mut FlickConfig, fuel: u64) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `cfg`.
        let Some(cfg) = (unsafe { cfg.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        cfg.inner.limits.fuel = (fuel != 0).then_some(fuel);
        FlickStatus::Ok
    })
}

/// Sets the counted heap byte cap on `cfg` (`0` clears the limit).
///
/// # Safety
/// If non-null, `cfg` must point to a live [`FlickConfig`] with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_config_set_heap_bytes(
    cfg: *mut FlickConfig,
    max_bytes: usize,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `cfg`.
        let Some(cfg) = (unsafe { cfg.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        cfg.inner.limits.heap_bytes = (max_bytes != 0).then_some(max_bytes);
        FlickStatus::Ok
    })
}

/// Sets the wall-clock deadline in milliseconds on `cfg` (`0` clears the limit).
///
/// # Safety
/// If non-null, `cfg` must point to a live [`FlickConfig`] with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_config_set_wall_time_ms(
    cfg: *mut FlickConfig,
    wall_time_ms: u64,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `cfg`.
        let Some(cfg) = (unsafe { cfg.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        cfg.inner.limits.wall_time_ms = (wall_time_ms != 0).then_some(wall_time_ms);
        FlickStatus::Ok
    })
}

/// Sets the maximum call-frame stack depth on `cfg` (`0` clears the limit).
///
/// # Safety
/// If non-null, `cfg` must point to a live [`FlickConfig`] with exclusive access.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_config_set_max_stack_depth(
    cfg: *mut FlickConfig,
    max_depth: usize,
) -> FlickStatus {
    ffi_status(|| {
        // SAFETY: Null-checked; caller grants exclusive mutable access to `cfg`.
        let Some(cfg) = (unsafe { cfg.as_mut() }) else {
            return FlickStatus::ErrInvalidArg;
        };
        cfg.inner.limits.max_stack_depth = (max_depth != 0).then_some(max_depth);
        FlickStatus::Ok
    })
}
