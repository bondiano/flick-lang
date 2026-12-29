//! The heap as the linear memory of native regions.

use std::any::Any;

#[cfg(all(feature = "wasmtime-heap", not(target_arch = "wasm32")))]
use flick_vm_heap::{HeapWords, native::WordHeap};

use super::heap::FlatHeap;
use super::native_objects::Kept;
use super::native_strings::NewTexts;

/// Compiled code instantiated over this heap. Creating an instance costs more
/// than a short call, and a heap outlives the machines that run on it.
#[derive(Default)]
pub(crate) struct NativeSlot {
    instance: Option<Box<dyn Any + Send>>,
    /// The first word of the block native code keeps its state in; 0 before the
    /// first call that makes objects.
    pub(super) state: usize,
    /// The first word after the objects that were there before the running call.
    pub(super) start: usize,
    /// The free blocks the running call took from the heap, in order. The last
    /// ones can still be in the log of the state block.
    pub(super) taken: Vec<u32>,
    pub(super) texts: NewTexts,
    /// The bytes of texts that the running call had the host read.
    pub(super) read: usize,
    /// What the functions that the running call left kept.
    pub(super) kept: Vec<Kept>,
}

#[cfg(all(feature = "wasmtime-heap", not(target_arch = "wasm32")))]
impl WordHeap for FlatHeap {
    fn words(&self) -> &HeapWords {
        &self.words
    }
}

impl FlatHeap {
    /// Gives the words a fixed address, which an instance over them needs.
    /// `false` when the platform has no address range to give.
    pub fn pin_words(&mut self) -> bool {
        self.words.pin()
    }

    /// The address of the words, `None` unless they are pinned.
    #[must_use]
    pub fn base_address(&self) -> Option<usize> {
        self.words.base_address()
    }

    /// Takes out what [`Self::put_native_instance`] left here.
    pub fn take_native_instance(&mut self) -> Option<Box<dyn Any + Send>> {
        self.native.instance.take()
    }

    /// Keeps an instance over this heap for the next call.
    pub fn put_native_instance(&mut self, instance: Box<dyn Any + Send>) {
        self.native.instance = Some(instance);
    }
}
