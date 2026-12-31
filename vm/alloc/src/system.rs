//! The audited `unsafe` boundary of `flick-vm-alloc`.
//!
//! # Invariant
//!
//! [`Counting`] hands every call to [`System`] with the arguments it came with
//! and returns what `System` returned, so a block is always given back to the
//! allocator it is from, with the layout it was asked for. The count touches
//! only atomics: it allocates nothing and cannot panic.

#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};

use crate::{add, counting, remove};

/// The allocator of the system, counted once
/// [`start_counting`](crate::start_counting) was called.
#[derive(Debug, Default, Clone, Copy)]
pub struct Counting;

// SAFETY: `System` keeps the contract of the trait, and the invariant above
// says that every call reaches it unchanged.
//
// `inline(never)`, since an optimized build would copy the check and the call to
// every place that allocates, which are 1.5 MB of `flick-vm`.
unsafe impl GlobalAlloc for Counting {
    // SAFETY: the contract is that of `System.alloc`, which the caller keeps.
    #[inline(never)]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if counting() {
            add(layout.size());
        }
        // SAFETY: passed on unchanged.
        unsafe { System.alloc(layout) }
    }

    // SAFETY: the contract is that of `System.alloc_zeroed`.
    #[inline(never)]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if counting() {
            add(layout.size());
        }
        // SAFETY: passed on unchanged.
        unsafe { System.alloc_zeroed(layout) }
    }

    // SAFETY: the contract is that of `System.dealloc`.
    #[inline(never)]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if counting() {
            remove(layout.size());
        }
        // SAFETY: passed on unchanged; `block` is from `System`.
        unsafe { System.dealloc(block, layout) }
    }

    // SAFETY: the contract is that of `System.realloc`.
    #[inline(never)]
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if counting() {
            remove(layout.size());
            add(size);
        }
        // SAFETY: passed on unchanged; `block` is from `System`.
        unsafe { System.realloc(block, layout, size) }
    }
}
