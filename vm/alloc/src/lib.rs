//! Counts the bytes a process has from its allocator, now and at most.
//!
//! A program that installs [`Counting`] as its global allocator and calls
//! [`start_counting`] gets the numbers; before that, a request costs the check of one
//! flag, and a program that installs nothing gets `None`. The counts belong to
//! the process, so they say something about one run only where the process
//! makes one, as the standalone `flick-vm` does.

mod system;

use std::sync::atomic::{AtomicBool, AtomicIsize, Ordering::Relaxed};

pub use system::Counting;

static ON: AtomicBool = AtomicBool::new(false);
// what was there before the start may be freed after it
static NOW: AtomicIsize = AtomicIsize::new(0);
static MOST: AtomicIsize = AtomicIsize::new(0);
static LOADED: AtomicIsize = AtomicIsize::new(0);
static MOST_TO_LOAD: AtomicIsize = AtomicIsize::new(0);

/// Bytes the allocator has given out and not got back.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Taken {
    pub now: usize,
    pub most: usize,
}

/// Counts from here on.
pub fn start_counting() {
    ON.store(true, Relaxed);
}

/// What the process has taken since the start; `None` when nothing counts.
pub fn taken() -> Option<Taken> {
    read(&NOW, &MOST)
}

/// The program is ready to run: what was taken for it is what [`loaded`] says.
pub fn note_loaded() {
    LOADED.store(NOW.load(Relaxed), Relaxed);
    MOST_TO_LOAD.store(MOST.load(Relaxed), Relaxed);
}

/// What the process had when its program was ready, and at most until then;
/// `None` when nothing counts or no program was.
pub fn loaded() -> Option<Taken> {
    read(&LOADED, &MOST_TO_LOAD).filter(|it| it.most > 0)
}

fn read(now: &AtomicIsize, most: &AtomicIsize) -> Option<Taken> {
    let bytes = |it: &AtomicIsize| it.load(Relaxed).max(0).cast_unsigned();
    let taken = Taken {
        now: bytes(now),
        most: bytes(most),
    };
    // `start_counting` alone does not say that this process counts
    (counting() && MOST.load(Relaxed) > 0).then_some(taken)
}

fn counting() -> bool {
    ON.load(Relaxed)
}

/// `size` is that of a layout, which never exceeds `isize::MAX`.
#[cold]
fn add(size: usize) {
    let size = size.cast_signed();
    MOST.fetch_max(NOW.fetch_add(size, Relaxed).wrapping_add(size), Relaxed);
}

#[cold]
fn remove(size: usize) {
    NOW.fetch_sub(size.cast_signed(), Relaxed);
}
