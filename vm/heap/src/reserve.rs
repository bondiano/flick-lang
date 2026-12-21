//! The audited `unsafe` boundary of `flick-vm-heap`: a range of address space
//! reserved up front and committed from its start as the heap grows, so the
//! words in it never move.
//!
//! # Invariant
//!
//! A [`Reservation`] exclusively owns `reserved` bytes of address space starting
//! at `base`. The first `committed` bytes are readable, writable and were zero
//! when committed; the rest are inaccessible. `committed` only grows and never
//! exceeds `reserved`, and both are multiples of [`PAGE`]. The range is
//! released when the reservation drops. Nothing else maps, frees or aliases the
//! range: the safe slices below borrow the reservation, so Rust's borrow rules
//! cover every access made through them.

#![allow(unsafe_code)]

use std::ptr::NonNull;
use std::slice::{from_raw_parts, from_raw_parts_mut};

/// The unit of commitment: a WebAssembly page, so a committed prefix is always
/// a whole number of pages of a linear memory over the same bytes.
pub(crate) const PAGE: usize = 64 * 1024;

const WORD: usize = size_of::<u64>();

pub(crate) struct Reservation {
    base: NonNull<u64>,
    reserved: usize,
    committed: usize,
}

// SAFETY: the reservation is the only owner of its range (see the invariant),
// so moving it to another thread moves the only access path with it.
unsafe impl Send for Reservation {}
// SAFETY: shared references only read, through `words`, which borrows `self`.
unsafe impl Sync for Reservation {}

impl Reservation {
    /// Reserves `reserved` bytes, rounded up to whole pages, with none of them
    /// committed. `None` when the platform has no reservation or refuses this
    /// one, for example under an address-space limit.
    pub(crate) fn new(reserved: usize) -> Option<Self> {
        let reserved = reserved.checked_next_multiple_of(PAGE)?;
        if reserved == 0 {
            return None;
        }
        let base = os::reserve(reserved)?;
        Some(Self {
            base: base.cast(),
            reserved,
            committed: 0,
        })
    }

    /// The bytes the reservation spans.
    pub(crate) const fn reserved(&self) -> usize {
        self.reserved
    }

    /// Makes at least the first `bytes` bytes accessible, rounding up to whole
    /// pages. Returns `false`, changing nothing, when `bytes` exceeds the
    /// reservation or the platform refuses to commit.
    pub(crate) fn commit(&mut self, bytes: usize) -> bool {
        if bytes <= self.committed {
            return true;
        }
        let Some(target) = bytes.checked_next_multiple_of(PAGE) else {
            return false;
        };
        if target > self.reserved {
            return false;
        }
        // SAFETY: `base..base + target` lies inside the range this reservation
        // owns (`target <= reserved`), and committing a prefix that is already
        // partly committed leaves those bytes unchanged.
        let committed = unsafe { os::commit(self.base.cast(), target) };
        if committed {
            self.committed = target;
        }
        committed
    }

    /// The first `len` words, which must be committed.
    pub(crate) fn words(&self, len: usize) -> &[u64] {
        assert!(
            len * WORD <= self.committed,
            "words beyond the committed range"
        );
        // SAFETY: the first `committed` bytes are readable, aligned (page
        // aligned base), initialized (zero when committed, then written only as
        // `u64`s) and owned by `self`, which the returned slice borrows.
        unsafe { from_raw_parts(self.base.as_ptr(), len) }
    }

    /// The first `len` words, mutably; they must be committed.
    pub(crate) fn words_mut(&mut self, len: usize) -> &mut [u64] {
        assert!(
            len * WORD <= self.committed,
            "words beyond the committed range"
        );
        // SAFETY: as in `words`, and `&mut self` makes the borrow exclusive.
        unsafe { from_raw_parts_mut(self.base.as_ptr(), len) }
    }

    /// The address of the first word; stable for the reservation's life.
    pub(crate) fn base_address(&self) -> usize {
        self.base.as_ptr() as usize
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        // SAFETY: `base..base + reserved` is the range `os::reserve` returned,
        // released exactly once, here.
        unsafe { os::release(self.base.cast(), self.reserved) };
    }
}

#[cfg(all(feature = "pinned", unix, target_pointer_width = "64"))]
mod os {
    use std::ffi::c_void;
    use std::ptr::{NonNull, null_mut};

    use rustix::mm::{MapFlags, MprotectFlags, ProtFlags, mmap_anonymous, mprotect, munmap};

    pub(super) fn reserve(bytes: usize) -> Option<NonNull<u8>> {
        #[cfg(any(target_os = "linux", target_os = "android"))]
        let flags = MapFlags::PRIVATE | MapFlags::NORESERVE;
        #[cfg(not(any(target_os = "linux", target_os = "android")))]
        let flags = MapFlags::PRIVATE;
        // SAFETY: a fresh private anonymous mapping at an address the kernel
        // picks aliases no existing memory.
        let base = unsafe { mmap_anonymous(null_mut(), bytes, ProtFlags::empty(), flags) }.ok()?;
        NonNull::new(base.cast())
    }

    /// # Safety
    ///
    /// `base..base + bytes` must lie inside a range `reserve` returned.
    pub(super) unsafe fn commit(base: NonNull<u8>, bytes: usize) -> bool {
        let flags = MprotectFlags::READ | MprotectFlags::WRITE;
        // SAFETY: the caller guarantees the range is ours; anonymous pages read
        // as zero until written.
        unsafe { mprotect(base.as_ptr().cast::<c_void>(), bytes, flags) }.is_ok()
    }

    /// # Safety
    ///
    /// `base..base + bytes` must be exactly a range `reserve` returned, not yet
    /// released, with no live references into it.
    pub(super) unsafe fn release(base: NonNull<u8>, bytes: usize) {
        // SAFETY: guaranteed by the caller.
        let _ = unsafe { munmap(base.as_ptr().cast::<c_void>(), bytes) };
    }
}

#[cfg(all(feature = "pinned", windows, target_pointer_width = "64"))]
mod os {
    use std::ptr::{NonNull, null};

    use windows_sys::Win32::System::Memory::{
        MEM_COMMIT, MEM_RELEASE, MEM_RESERVE, PAGE_NOACCESS, PAGE_READWRITE, VirtualAlloc,
        VirtualFree,
    };

    pub(super) fn reserve(bytes: usize) -> Option<NonNull<u8>> {
        // SAFETY: reserving fresh address space at an address the system picks
        // aliases no existing memory.
        let base = unsafe { VirtualAlloc(null(), bytes, MEM_RESERVE, PAGE_NOACCESS) };
        NonNull::new(base.cast())
    }

    /// # Safety
    ///
    /// `base..base + bytes` must lie inside a range `reserve` returned.
    pub(super) unsafe fn commit(base: NonNull<u8>, bytes: usize) -> bool {
        // SAFETY: the caller guarantees the range is ours; committed pages read
        // as zero until written, and recommitting keeps their contents.
        let at = unsafe { VirtualAlloc(base.as_ptr().cast(), bytes, MEM_COMMIT, PAGE_READWRITE) };
        !at.is_null()
    }

    /// # Safety
    ///
    /// `base` must be a range `reserve` returned, not yet released, with no
    /// live references into it.
    pub(super) unsafe fn release(base: NonNull<u8>, _bytes: usize) {
        // SAFETY: guaranteed by the caller; `MEM_RELEASE` takes size 0.
        let _ = unsafe { VirtualFree(base.as_ptr().cast(), 0, MEM_RELEASE) };
    }
}

/// Targets without a reservation (or builds without the `pinned` feature),
/// `wasm32` and mobile embeddings among them: the heap stays a `Vec`.
#[cfg(not(all(feature = "pinned", target_pointer_width = "64", any(unix, windows))))]
mod os {
    use std::ptr::NonNull;

    pub(super) fn reserve(_bytes: usize) -> Option<NonNull<u8>> {
        None
    }

    /// # Safety
    ///
    /// Never called: `reserve` never succeeds here.
    pub(super) unsafe fn commit(_base: NonNull<u8>, _bytes: usize) -> bool {
        false
    }

    /// # Safety
    ///
    /// Never called: `reserve` never succeeds here.
    pub(super) unsafe fn release(_base: NonNull<u8>, _bytes: usize) {}
}
