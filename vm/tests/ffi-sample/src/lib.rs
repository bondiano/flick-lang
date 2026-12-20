//! A C-ABI library written in Rust: an ordinary `cdylib` whose `extern "C"`
//! functions the VM loads like any C library. It needs no Flick-specific SDK;
//! each function is bound by a `foreign … from "./flick_test_ffi_sample" "<symbol>"`
//! declaration (`c_ffi_sample.rs`, `c_ffi_copies.rs`, `c_ffi_structs.rs` and
//! `c_ffi_registered.rs` in `vm/flick-vm/tests`).

use std::ffi::{CStr, c_char, c_void};
use std::slice;
use std::sync::atomic::{AtomicI32, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};

/// `a + b`, wrapping like Flick's `Int`.
#[unsafe(no_mangle)]
pub extern "C" fn sample_add(a: i32, b: i32) -> i32 {
    a.wrapping_add(b)
}

/// `x * k` when `on`, otherwise `x`: a 64-bit integer, a double and a `bool`.
#[unsafe(no_mangle)]
#[expect(clippy::cast_precision_loss, reason = "the test passes small integers")]
pub extern "C" fn sample_mix(x: i64, k: f64, on: bool) -> f64 {
    let x = x as f64;
    if on { x * k } else { x }
}

/// A `@c "struct"` passed and returned by value.
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct Vec2 {
    pub x: f64,
    pub y: f64,
}

#[unsafe(no_mangle)]
pub extern "C" fn sample_vec2_scale(v: Vec2, k: f64) -> Vec2 {
    Vec2 {
        x: v.x * k,
        y: v.y * k,
    }
}

/// A `@c "struct"` with nested struct fields.
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct Rect {
    pub min: Vec2,
    pub max: Vec2,
    pub tag: u8,
}

#[unsafe(no_mangle)]
pub extern "C" fn sample_rect_area(r: Rect) -> f64 {
    (r.max.x - r.min.x) * (r.max.y - r.min.y) + f64::from(r.tag)
}

#[unsafe(no_mangle)]
pub extern "C" fn sample_rect_grow(r: Rect, by: f64) -> Rect {
    Rect {
        min: Vec2 {
            x: r.min.x - by,
            y: r.min.y - by,
        },
        max: Vec2 {
            x: r.max.x + by,
            y: r.max.y + by,
        },
        tag: r.tag.wrapping_add(1),
    }
}

/// The area of the rectangle at `r`, which the VM lends for the call (`pointer 0`).
///
/// # Safety
///
/// `r` points to a `Rect`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sample_rect_area_at(r: *const Rect) -> f64 {
    // SAFETY: the caller lends a `Rect` for the call.
    unsafe { r.as_ref() }.map_or(-1.0, |r| sample_rect_area(*r))
}

/// The `x` of the rectangle's `min` corner at `r`: unlike the area, it tells
/// `min` from `max`.
///
/// # Safety
///
/// `r` points to a `Rect`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sample_rect_min_x_at(r: *const Rect) -> f64 {
    // SAFETY: the caller lends a `Rect` for the call.
    unsafe { r.as_ref() }.map_or(-1.0, |r| r.min.x)
}

/// Grows the rectangle at `r` by `by` in place (`pointer mut 0`).
///
/// # Safety
///
/// `r` points to a writable `Rect`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sample_rect_grow_at(r: *mut Rect, by: f64) {
    // SAFETY: the caller passes a writable `Rect` for the call.
    if let Some(r) = unsafe { r.as_mut() } {
        *r = sample_rect_grow(*r, by);
    }
}

/// The sum of the `len` bytes at `data`, which the VM lends for the call.
///
/// # Safety
///
/// `data` points to `len` readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sample_sum_bytes(data: *const u8, len: i32) -> i32 {
    let Ok(len) = usize::try_from(len) else {
        return -1;
    };
    if data.is_null() || len == 0 {
        return 0;
    }
    // SAFETY: the caller lends `len` readable bytes at `data` for this call.
    let bytes = unsafe { slice::from_raw_parts(data, len) };
    bytes.iter().map(|&b| i32::from(b)).sum()
}

/// Folds `f` over the `len` bytes at `data` from `init`, calling back into
/// Flick once per byte while it still reads the lent buffer.
///
/// # Safety
///
/// `data` points to `len` readable bytes for the whole call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sample_bytes_fold(
    data: *const u8,
    len: i32,
    init: i32,
    f: Option<extern "C" fn(i32, i32) -> i32>,
) -> i32 {
    let (Some(f), Ok(len)) = (f, usize::try_from(len)) else {
        return init;
    };
    if data.is_null() || len == 0 {
        return init;
    }
    // SAFETY: the caller lends `len` readable bytes at `data` for this call.
    let bytes = unsafe { slice::from_raw_parts(data, len) };
    bytes.iter().fold(init, |acc, &b| f(acc, i32::from(b)))
}

/// The byte length of the NUL-terminated string at `text`.
///
/// # Safety
///
/// `text` points to a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sample_strlen(text: *const c_char) -> i32 {
    if text.is_null() {
        return -1;
    }
    // SAFETY: the caller passes a NUL-terminated string.
    let len = unsafe { CStr::from_ptr(text) }.to_bytes().len();
    i32::try_from(len).unwrap_or(i32::MAX)
}

/// A counter behind an opaque handle whose finalizer is `sample_counter_free`.
#[derive(Debug)]
pub struct Counter {
    value: i32,
}

static LIVE_COUNTERS: AtomicI32 = AtomicI32::new(0);

#[unsafe(no_mangle)]
pub extern "C" fn sample_counter_new(start: i32) -> *mut Counter {
    LIVE_COUNTERS.fetch_add(1, Ordering::SeqCst);
    Box::into_raw(Box::new(Counter { value: start }))
}

/// Adds `n` and returns the new value.
///
/// # Safety
///
/// `counter` came from `sample_counter_new` and is not freed yet.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sample_counter_add(counter: *mut Counter, n: i32) -> i32 {
    // SAFETY: the VM lends a live handle for the call.
    let Some(counter) = (unsafe { counter.as_mut() }) else {
        return 0;
    };
    counter.value = counter.value.wrapping_add(n);
    counter.value
}

/// The finalizer the VM runs once when the last reference to a handle goes.
///
/// # Safety
///
/// `counter` came from `sample_counter_new` and is freed once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sample_counter_free(counter: *mut c_void) {
    if counter.is_null() {
        return;
    }
    // SAFETY: the pointer came from `Box::into_raw` in `sample_counter_new`.
    drop(unsafe { Box::from_raw(counter.cast::<Counter>()) });
    LIVE_COUNTERS.fetch_sub(1, Ordering::SeqCst);
}

/// How many counters are allocated and not yet finalized.
#[unsafe(no_mangle)]
pub extern "C" fn sample_counters_live() -> i32 {
    LIVE_COUNTERS.load(Ordering::SeqCst)
}

/// Folds `f` over `from..=to` from `init`: C calls back into Flick once per step.
#[unsafe(no_mangle)]
pub extern "C" fn sample_fold(
    from: i32,
    to: i32,
    init: i32,
    f: Option<extern "C" fn(i32, i32) -> i32>,
) -> i32 {
    let Some(f) = f else {
        return init;
    };
    (from..=to).fold(init, |acc, x| f(acc, x))
}

/// A handler that C keeps after the call that registers it.
type Handler = extern "C" fn(i32) -> i32;

/// The handler `sample_on` registered, which `sample_fire` calls.
static HANDLER: Mutex<Option<Handler>> = Mutex::new(None);

fn handler() -> MutexGuard<'static, Option<Handler>> {
    HANDLER.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The address of `f`, for comparing handlers.
fn address(f: Option<Handler>) -> usize {
    f.map_or(0, |f| f as usize)
}

/// Registers `f`, which C keeps after the call (`keep 0`).
#[unsafe(no_mangle)]
pub extern "C" fn sample_on(f: Option<Handler>) {
    *handler() = f;
}

/// Calls the registered handler with `x`, or returns -1 without one.
#[unsafe(no_mangle)]
pub extern "C" fn sample_fire(x: i32) -> i32 {
    // the lock is not held while the handler runs, so it may register another
    let f = *handler();
    f.map_or(-1, |f| f(x))
}

/// Unregisters `f` if it is the registered handler (`release 0`).
#[unsafe(no_mangle)]
pub extern "C" fn sample_off(f: Option<Handler>) {
    let mut registered = handler();
    if address(*registered) == address(f) {
        *registered = None;
    }
}

/// Says it unregisters `f` but keeps it, like a buggy library: the VM must
/// still fail cleanly when C calls it later.
#[unsafe(no_mangle)]
pub extern "C" fn sample_off_forgetful(_f: Option<Handler>) {}

/// Forgets the registered handler without calling it.
#[unsafe(no_mangle)]
pub extern "C" fn sample_reset() {
    *handler() = None;
}
