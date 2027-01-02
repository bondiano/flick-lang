//! Instances of WebAssembly modules whose linear memory is a pinned heap.
//!
//! A [`HeapInstance`] belongs to one heap: its memory is the heap's own words, so
//! compiled code reads and writes objects in place. The heap moves into the
//! instance's store for the time of a call. Imports reach it there, and nothing
//! outside can hold a slice of the words while compiled code runs.

use std::cell::RefCell;
use std::mem;
use std::sync::Arc;

use wasmtime::{Config, Instance, InstancePre, Store};

use crate::HeapWords;
pub use crate::reserve::release_free_memory;
use crate::reserve::{HeapMemories, Range};

thread_local! {
    /// The heap of the instance this thread is creating: an engine has one
    /// memory creator for all its instances, and it gets no argument of ours.
    static NEXT: RefCell<Option<Arc<Range>>> = const { RefCell::new(None) };
}

/// A heap that keeps its words in a [`HeapWords`].
pub trait WordHeap: Default + 'static {
    /// The heap's words.
    fn words(&self) -> &HeapWords;
}

/// Makes every memory an engine's modules define a pinned heap. The modules
/// must declare it as `(memory 0 65536)`: the heap commits its own pages.
pub fn use_heap_memory(config: &mut Config) {
    config.with_host_memory(Arc::new(HeapMemories {
        next: || NEXT.take(),
    }));
}

/// An instance over the words of one heap.
pub struct HeapInstance<H: 'static> {
    store: Store<H>,
    instance: Instance,
    range: Arc<Range>,
}

impl<H: WordHeap> HeapInstance<H> {
    /// Instantiates `module` over the words of `heap`, which must be pinned.
    ///
    /// # Errors
    ///
    /// When the heap is not pinned or the module does not instantiate.
    pub fn new(module: &InstancePre<H>, heap: &H) -> Result<Self, String> {
        let range = heap.words().range().ok_or("the heap is not pinned")?;
        let mut store = Store::new(module.module().engine(), H::default());
        NEXT.set(Some(Arc::clone(range)));
        let instance = module.instantiate(&mut store);
        NEXT.set(None);
        Ok(Self {
            store,
            instance: instance.map_err(|err| err.to_string())?,
            range: Arc::clone(range),
        })
    }

    /// Whether this instance runs over the words `heap` has now. A heap that
    /// outgrew its reservation has moved away.
    pub fn is_over(&self, heap: &H) -> bool {
        heap.words()
            .range()
            .is_some_and(|range| Arc::ptr_eq(range, &self.range))
    }

    /// Runs `body` with `heap` moved into the store, and moves it back after.
    /// `None`, without running `body`, when the instance is not over `heap`.
    pub fn with<R>(
        &mut self,
        heap: &mut H,
        body: impl FnOnce(&mut Store<H>, &Instance) -> R,
    ) -> Option<R> {
        if !self.is_over(heap) {
            return None;
        }
        let entered = Entered::new(&mut self.store, heap);
        Some(body(entered.store, &self.instance))
    }
}

/// A heap swapped into its store, swapped back on drop so that a panic in an
/// import leaves the caller with its heap.
struct Entered<'a, H: 'static> {
    store: &'a mut Store<H>,
    heap: &'a mut H,
}

impl<'a, H> Entered<'a, H> {
    fn new(store: &'a mut Store<H>, heap: &'a mut H) -> Self {
        mem::swap(store.data_mut(), heap);
        Self { store, heap }
    }
}

impl<H> Drop for Entered<'_, H> {
    fn drop(&mut self) {
        mem::swap(self.store.data_mut(), self.heap);
    }
}

#[cfg(test)]
mod tests;
