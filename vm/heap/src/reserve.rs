//! The audited `unsafe` boundary of `flick-vm-heap`: a range of address space
//! reserved up front and committed from its start as the heap grows, so the
//! words in it never move.
//!
//! # Invariant
//!
//! A [`Reservation`] owns `reserved` bytes of address space starting at the base
//! of its [`Range`]. The first `committed` bytes are readable, writable and were
//! zero when committed; the rest, and the [`GUARD`] bytes after them, are
//! inaccessible. `committed` only grows and never exceeds `reserved`, and both
//! are multiples of [`PAGE`]. The range is released when its last owner drops.
//! The safe slices below borrow the reservation, so Rust's borrow rules cover
//! every access made through them.
//!
//! The only other access path is a [`HeapMemory`], through which WebAssembly
//! reads and writes the same bytes. It shares the range, so the bytes outlive
//! every instance over them, and `native` runs such an instance only while it
//! holds the heap that owns the reservation exclusively: no slice is live then.

#![allow(unsafe_code)]

use std::ptr::NonNull;
use std::slice::{from_raw_parts, from_raw_parts_mut};
use std::sync::Arc;

/// The unit of commitment: a WebAssembly page, so a committed prefix is always
/// a whole number of pages of a linear memory over the same bytes.
pub(crate) const PAGE: usize = 64 * 1024;

/// The inaccessible bytes after a reservation. Compiled WebAssembly adds a
/// static offset to a 32-bit address without checking it, and an access that
/// leaves the reservation this way has to fault. This is Wasmtime's default.
pub(crate) const GUARD: usize = 32 << 20;

const WORD: usize = size_of::<u64>();

/// A mapped range of address space, unmapped on drop.
pub(crate) struct Range {
    base: NonNull<u64>,
    bytes: usize,
}

// SAFETY: a range is an address and a length; reaching its bytes takes one of
// the access paths of the invariant, which state their own rules.
unsafe impl Send for Range {}
// SAFETY: as above; no method of a shared range reads or writes its bytes.
unsafe impl Sync for Range {}

impl Drop for Range {
    fn drop(&mut self) {
        // SAFETY: `base..base + bytes` is the range `os::reserve` returned,
        // released exactly once, here, after its last owner is gone.
        unsafe { os::release(self.base.cast(), self.bytes) };
    }
}

pub(crate) struct Reservation {
    range: Arc<Range>,
    reserved: usize,
    committed: usize,
}

impl Reservation {
    /// Reserves `reserved` bytes, rounded up to whole pages, and the guard after
    /// them, with none of them committed. `None` when the platform has no
    /// reservation or refuses this one, for example under an address-space limit.
    pub(crate) fn new(reserved: usize) -> Option<Self> {
        let reserved = reserved.checked_next_multiple_of(PAGE)?;
        if reserved == 0 {
            return None;
        }
        let bytes = reserved.checked_add(GUARD)?;
        let base = os::reserve(bytes)?.cast();
        Some(Self {
            range: Arc::new(Range { base, bytes }),
            reserved,
            committed: 0,
        })
    }

    /// The bytes the reservation spans.
    pub(crate) const fn reserved(&self) -> usize {
        self.reserved
    }

    /// The bytes that are accessible.
    pub(crate) const fn committed(&self) -> usize {
        self.committed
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
        let committed = unsafe { os::commit(self.range.base.cast(), target) };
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
        unsafe { from_raw_parts(self.range.base.as_ptr(), len) }
    }

    /// The first `len` words, mutably; they must be committed.
    pub(crate) fn words_mut(&mut self, len: usize) -> &mut [u64] {
        assert!(
            len * WORD <= self.committed,
            "words beyond the committed range"
        );
        // SAFETY: as in `words`, and `&mut self` makes the borrow exclusive.
        unsafe { from_raw_parts_mut(self.range.base.as_ptr(), len) }
    }

    /// The address of the first word; stable for the reservation's life.
    pub(crate) fn base_address(&self) -> usize {
        self.range.base.as_ptr() as usize
    }

    /// The range itself, to share with a memory over it.
    #[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
    pub(crate) const fn range(&self) -> &Arc<Range> {
        &self.range
    }
}

/// Gives freed memory back to the system. Compiling a module takes much more of
/// it than the code needs after, and glibc would keep it for the process's life.
#[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
pub fn release_free_memory() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        use std::ffi::c_int;

        // SAFETY: this is glibc's declaration. The function takes any `pad`, locks
        // what it reads, and leaves every live block as it is.
        unsafe extern "C" {
            safe fn malloc_trim(pad: usize) -> c_int;
        }
        malloc_trim(0);
    }
}

/// The words of a pinned heap as the linear memory of an instance.
#[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
pub(crate) struct HeapMemory {
    range: Arc<Range>,
    reserved: usize,
}

#[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
impl HeapMemory {
    /// `None` unless the range has room for `reserved` bytes and `guard` more.
    pub(crate) fn new(range: Arc<Range>, reserved: usize, guard: usize) -> Option<Self> {
        let fits = guard <= GUARD && reserved.checked_add(GUARD) == Some(range.bytes);
        fits.then_some(Self { range, reserved })
    }
}

// SAFETY: the range never moves and outlives the memory, which shares it. The
// memory spans the whole reservation, so code compiled without bounds checks
// either reaches committed bytes or faults: the uncommitted rest and the guard
// are inaccessible. The heap commits pages by itself, so the memory never grows.
#[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
unsafe impl wasmtime::LinearMemory for HeapMemory {
    fn byte_size(&self) -> usize {
        self.reserved
    }

    fn byte_capacity(&self) -> usize {
        self.reserved
    }

    fn grow_to(&mut self, _new_size: usize) -> wasmtime::Result<()> {
        Err(wasmtime::Error::msg("the heap commits its own pages"))
    }

    fn as_ptr(&self) -> *mut u8 {
        self.range.base.as_ptr().cast()
    }
}

/// Hands each new instance the range that [`HeapMemory`] wraps, found by `next`.
#[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
pub(crate) struct HeapMemories {
    pub(crate) next: fn() -> Option<Arc<Range>>,
}

// SAFETY: `HeapMemory::new` refuses a range that is smaller than the reservation
// and guard Wasmtime compiled the module for. Its bytes are not zero, but they
// are initialized, and a heap module declares no contents of its memory.
#[cfg(all(feature = "wasmtime", not(target_arch = "wasm32")))]
unsafe impl wasmtime::MemoryCreator for HeapMemories {
    fn new_memory(
        &self,
        _ty: wasmtime::MemoryType,
        _minimum: usize,
        _maximum: Option<usize>,
        reserved_size_in_bytes: Option<usize>,
        guard_size_in_bytes: usize,
    ) -> Result<Box<dyn wasmtime::LinearMemory>, String> {
        let range = (self.next)().ok_or("an instance over a heap needs a pinned heap")?;
        let reserved = reserved_size_in_bytes.ok_or("a heap memory needs a fixed reservation")?;
        let memory = HeapMemory::new(range, reserved, guard_size_in_bytes)
            .ok_or("the heap's reservation does not match the engine's")?;
        Ok(Box::new(memory))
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
