//! The optional dist-mobile ABI. A view owns one handle and borrows its frame.

use std::sync::atomic::Ordering;
use std::{ptr, slice};

use flick_vm::embed::{MobileApp, PointerPhase, PointerResult};

use crate::handles::GLOBAL_LIVE_HANDLES;
use crate::{ffi_or, ffi_ptr};

/// Opaque UI-thread handle for one mobile application.
pub struct FlickMobile(MobileApp);

impl Drop for FlickMobile {
    fn drop(&mut self) {
        GLOBAL_LIVE_HANDLES.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Loads a bundled library and renders its initial frame. Returns null on error.
///
/// # Safety
/// Non-null `bytes` must point to a readable slice of `length` bytes for this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_mobile_new(bytes: *const u8, length: usize) -> *mut FlickMobile {
    ffi_ptr(|| {
        if bytes.is_null() || length == 0 || length > isize::MAX as usize {
            return ptr::null_mut();
        }
        // SAFETY: The caller guarantees readable bytes for the duration of this call.
        let image = unsafe { slice::from_raw_parts(bytes, length) };
        let app = match MobileApp::from_image(image) {
            Ok(app) => app,
            Err(error) => {
                eprintln!("flick mobile: {error}");
                return ptr::null_mut();
            }
        };
        GLOBAL_LIVE_HANDLES.fetch_add(1, Ordering::AcqRel);
        Box::into_raw(Box::new(FlickMobile(app)))
    })
}

/// Sends a tap in logical viewport units.
///
/// # Safety
/// A non-null handle must be live, exclusively borrowed on its creating thread.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_mobile_tap(game: *mut FlickMobile, x: i32, y: i32) -> bool {
    ffi_or(false, || {
        // SAFETY: The caller provides exclusive access, null is handled here.
        let Some(game) = (unsafe { game.as_mut() }) else {
            return false;
        };
        if let Err(error) = game.0.tap(x, y) {
            eprintln!("flick mobile: {error}");
            return false;
        }
        true
    })
}

/// Sends a raw contact sample. Only a completed tap requests tap feedback.
///
/// # Safety
/// A non-null handle must be live, exclusively borrowed on its creating thread.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_mobile_pointer(
    game: *mut FlickMobile,
    phase: i32,
    x: i32,
    y: i32,
) -> i32 {
    ffi_or(-1, || {
        // SAFETY: The caller guarantees exclusive access to any non-null handle.
        let Some(game) = (unsafe { game.as_mut() }) else {
            return -1;
        };
        let phase = match phase {
            0 => PointerPhase::Down,
            1 => PointerPhase::Move,
            2 => PointerPhase::Up,
            3 => PointerPhase::Cancel,
            _ => return -1,
        };
        match game.0.pointer(phase, x, y) {
            Ok(PointerResult::Idle) => 0,
            Ok(PointerResult::Changed) => 1,
            Ok(PointerResult::Tapped) => 2,
            Err(error) => {
                eprintln!("flick mobile: {error}");
                -1
            }
        }
    })
}

/// Borrows the cached frame until a tap, non-idle pointer result or destruction.
///
/// # Safety
/// Non-null arguments must be a live UI-thread handle and a distinct writable
/// `size_t`. The caller must not modify or free the returned bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_mobile_frame(
    game: *const FlickMobile,
    len: *mut usize,
) -> *const u8 {
    ffi_or(ptr::null(), || {
        // SAFETY: Both pointers are null-checked and the caller guarantees validity.
        let Some(len) = (unsafe { len.as_mut() }) else {
            return ptr::null();
        };
        *len = 0;
        // SAFETY: The caller guarantees shared access to any non-null game handle.
        let Some(game) = (unsafe { game.as_ref() }) else {
            return ptr::null();
        };
        let frame = game.0.frame();
        *len = frame.len();
        frame.as_ptr()
    })
}

/// Drops the VM and its cached frame. Accepts null.
///
/// # Safety
/// A non-null handle must have been returned by `flick_mobile_new`, still be
/// live on this thread, and have no outstanding borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flick_mobile_free(game: *mut FlickMobile) {
    ffi_or((), || {
        if !game.is_null() {
            // SAFETY: The caller transfers the unique live handle back to Rust.
            drop(unsafe { Box::from_raw(game) });
        }
    });
}
