//! What the storage of a run takes from the system, by use. It is apart from
//! the bytes a heap limit counts, which are those of the live objects.

use std::ops::Add;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use serde::{Deserialize, Serialize};

/// The environment variable that names the file a run writes its memory log to.
pub const MEMORY_LOG: &str = "FLICK_MEMORY";

/// The most bytes each part of a VM's storage had at once. Two parts need not
/// have been at their most at the same time.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct StorageBytes {
    /// The blocks of the objects, used and free. Bytes, strings and arrays are
    /// beside them, and so is everything an object of Reference holds.
    pub objects: usize,
    /// The tables that find objects.
    pub metadata: usize,
    /// What arenas, buffer pools and static areas reserve. A view of a part or
    /// a second handle adds nothing.
    pub backing: usize,
    /// `None` on Reference: its frames own their variables one by one.
    pub machine: Option<MachineBytes>,
}

/// The buffers of the Engine. Only a run of native code uses the stack of the
/// host, which is not among them.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MachineBytes {
    pub frames: usize,
    pub registers: usize,
    pub arguments: usize,
    pub scratch: usize,
    /// The same four of all fibers that wait.
    pub fibers: usize,
}

impl StorageBytes {
    /// The larger of each part.
    #[must_use]
    pub fn most(self, other: Self) -> Self {
        Self {
            objects: self.objects.max(other.objects),
            metadata: self.metadata.max(other.metadata),
            backing: self.backing.max(other.backing),
            machine: match (self.machine, other.machine) {
                (Some(a), Some(b)) => Some(a.most(b)),
                (a, b) => a.or(b),
            },
        }
    }
}

/// Two storages at the same time, of which one may have a machine.
impl Add for StorageBytes {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        Self {
            objects: self.objects + other.objects,
            metadata: self.metadata + other.metadata,
            backing: self.backing + other.backing,
            machine: self.machine.or(other.machine),
        }
    }
}

impl MachineBytes {
    /// The larger of each part.
    #[must_use]
    pub fn most(self, other: Self) -> Self {
        Self {
            frames: self.frames.max(other.frames),
            registers: self.registers.max(other.registers),
            arguments: self.arguments.max(other.arguments),
            scratch: self.scratch.max(other.scratch),
            fibers: self.fibers.max(other.fibers),
        }
    }

    /// All four buffers of one fiber.
    #[must_use]
    pub const fn sum(self) -> usize {
        self.frames + self.registers + self.arguments + self.scratch
    }
}

/// What the blocks of one heap reserve: now, and the most at once.
#[derive(Debug, Default)]
pub(crate) struct Reserved {
    now: AtomicUsize,
    most: AtomicUsize,
}

/// The count of a heap, made with its first block: primitives run on heaps that
/// live for one call and must not ask the system for anything.
pub(crate) type Count = Option<Arc<Reserved>>;

impl Reserved {
    pub(crate) fn now(count: &Count) -> usize {
        (count.as_ref()).map_or(0, |it| it.now.load(Ordering::Relaxed))
    }

    pub(crate) fn most(count: &Count) -> usize {
        (count.as_ref()).map_or(0, |it| it.most.load(Ordering::Relaxed))
    }
}

/// The bytes of one block in the count of its heap, for as long as it lives.
#[derive(Debug)]
pub(crate) struct Charge {
    heap: Arc<Reserved>,
    bytes: usize,
}

impl Charge {
    pub(crate) fn new(heap: &Arc<Reserved>, bytes: usize) -> Self {
        let now = heap.now.fetch_add(bytes, Ordering::Relaxed) + bytes;
        heap.most.fetch_max(now, Ordering::Relaxed);
        Self {
            heap: Arc::clone(heap),
            bytes,
        }
    }
}

impl Clone for Charge {
    fn clone(&self) -> Self {
        Self::new(&self.heap, self.bytes)
    }
}

impl Drop for Charge {
    fn drop(&mut self) {
        self.heap.now.fetch_sub(self.bytes, Ordering::Relaxed);
    }
}

/// Two equal blocks may be of two heaps.
impl PartialEq for Charge {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl Eq for Charge {}
