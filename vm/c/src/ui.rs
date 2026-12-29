//! Versioned C ABI for the dist-mobile declarative UI host.

use std::ffi::c_char;
use std::sync::atomic::Ordering;
use std::{ptr, slice, str};

use flick_vm::embed::UiApp;

use crate::handles::{GLOBAL_LIVE_HANDLES, read_c_str};
use crate::{ffi_or, ffi_ptr};

/// Closing drops the session while retaining a handle to reject late events.
pub struct FlickUi(Option<UiApp>);

impl Drop for FlickUi {
    fn drop(&mut self) {
        GLOBAL_LIVE_HANDLES.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Version of the native UI ABI supported by this library.
#[unsafe(no_mangle)]
pub extern "C" fn flick_ui_abi_version() -> u32 {
    ffi_or(0, || 1)
}

/// Load an embedded Flick module and render its first snapshot.
///
/// # Safety
/// Non-null inputs must be readable for this call. The module must be a
/// NUL-terminated string, and the image must contain at least `length` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_ui_new(
    image: *const u8,
    length: usize,
    module: *const c_char,
    abi: u32,
) -> *mut FlickUi {
    ffi_ptr(|| {
        if abi != flick_ui_abi_version()
            || image.is_null()
            || length == 0
            || length > isize::MAX as usize
        {
            return ptr::null_mut();
        }
        // SAFETY: Any non-null module name is readable and terminated.
        let Ok(module) = (unsafe { read_c_str(module) }) else {
            return ptr::null_mut();
        };
        // SAFETY: The caller guarantees a readable image for this call.
        let bytes = unsafe { slice::from_raw_parts(image, length) };
        let Ok(app) = UiApp::from_image(bytes, module) else {
            return ptr::null_mut();
        };
        GLOBAL_LIVE_HANDLES.fetch_add(1, Ordering::AcqRel);
        Box::into_raw(Box::new(FlickUi(Some(app))))
    })
}

/// Dispatch a UTF-8 message on a live session.
///
/// # Safety
/// A non-null handle must be exclusively accessible on its creating thread.
/// Non-null message bytes must be distinct from the handle and readable for this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_ui_send(
    ui: *mut FlickUi,
    message: *const u8,
    length: usize,
) -> bool {
    ffi_or(false, || {
        if message.is_null() || length == 0 || length > isize::MAX as usize {
            return false;
        }
        // SAFETY: The caller guarantees exclusive access to any non-null handle.
        let Some(FlickUi(Some(app))) = (unsafe { ui.as_mut() }) else {
            return false;
        };
        // SAFETY: The caller guarantees a readable message of the supplied length.
        let bytes = unsafe { slice::from_raw_parts(message, length) };
        str::from_utf8(bytes).is_ok_and(|event| app.send(event).is_ok())
    })
}

/// Borrow the current snapshot until send, close or free.
///
/// # Safety
/// A non-null handle must be live on its creating thread. A non-null length
/// must be a distinct writable `size_t`. Never modify or free the returned bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_ui_snapshot(ui: *const FlickUi, length: *mut usize) -> *const u8 {
    ffi_or(ptr::null(), || {
        // SAFETY: The caller guarantees a distinct writable output if non-null.
        let Some(length) = (unsafe { length.as_mut() }) else {
            return ptr::null();
        };
        *length = 0;
        // SAFETY: The caller guarantees shared access to any non-null handle.
        let Some(FlickUi(Some(app))) = (unsafe { ui.as_ref() }) else {
            return ptr::null();
        };
        let json = app.snapshot();
        *length = json.len();
        json.as_ptr()
    })
}

/// Release the VM exactly once and keep rejecting late events.
///
/// # Safety
/// A non-null handle must be exclusively accessible on its creating thread.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_ui_close(ui: *mut FlickUi) -> bool {
    ffi_or(false, || {
        // SAFETY: The caller guarantees exclusive access to any non-null handle.
        unsafe { ui.as_mut() }.is_some_and(|ui| ui.0.take().is_some())
    })
}

/// Close if needed and destroy the handle. Accepts null.
///
/// # Safety
/// A non-null handle must be uniquely owned on its creating thread and
/// returned to this function exactly once without outstanding borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_ui_free(ui: *mut FlickUi) {
    ffi_or((), || {
        if !ui.is_null() {
            // SAFETY: The caller transfers the unique handle back to Rust.
            drop(unsafe { Box::from_raw(ui) });
        }
    });
}
