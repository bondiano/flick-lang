//! The heap as the linear memory of native regions.

#[cfg(all(feature = "native-heap", not(target_arch = "wasm32")))]
use std::any::Any;

#[cfg(all(feature = "native-heap", not(target_arch = "wasm32")))]
use flick_vm_heap::HeapWords;
#[cfg(all(feature = "native-heap", not(target_arch = "wasm32")))]
use flick_vm_heap::native::WordHeap;

#[cfg(all(feature = "native-heap", not(target_arch = "wasm32")))]
use super::heap::FlatHeap;

/// Compiled code instantiated over this heap. Creating an instance costs more
/// than a short call, and a heap outlives the machines that run on it.
#[derive(Default)]
pub(crate) struct NativeSlot {
    #[cfg(all(feature = "native-heap", not(target_arch = "wasm32")))]
    instance: Option<Box<dyn Any + Send>>,
}

#[cfg(all(feature = "native-heap", not(target_arch = "wasm32")))]
impl WordHeap for FlatHeap {
    fn words(&self) -> &HeapWords {
        &self.words
    }
}

#[cfg(all(feature = "native-heap", not(target_arch = "wasm32")))]
impl FlatHeap {
    /// Gives the words a fixed address, which an instance over them needs.
    /// `false` when the platform has no address range to give.
    pub fn pin_words(&mut self) -> bool {
        self.words.pin()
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
