//! Target-independent live cache and `RegionInvalidator` for compiled native regions.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

use flick_core::ir::memory::Name;

use crate::engine::native::Prepared;
use crate::session::RegionInvalidator;

/// Opaque identifier for a compiled native region entry in [`NativeRegionCache`].
pub type RegionId = u64;

#[derive(Debug)]
struct CachedRegionEntry {
    key: (Name, Option<Name>),
    prepared: Arc<Prepared>,
    deps: BTreeSet<Name>,
}

#[derive(Debug, Default)]
struct CacheState {
    next_id: RegionId,
    regions: BTreeMap<RegionId, CachedRegionEntry>,
    key_index: BTreeMap<(Name, Option<Name>), RegionId>,
    binding_to_regions: BTreeMap<Name, Vec<RegionId>>,
    invalidations: u64,
}

/// Thread-safe, target-independent cache of compiled native images wired into
/// `VmSession` as a [`RegionInvalidator`].
#[derive(Debug, Clone, Default)]
pub struct NativeRegionCache {
    inner: Arc<Mutex<CacheState>>,
}

impl NativeRegionCache {
    /// Creates an empty [`NativeRegionCache`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Looks up a valid cached [`Prepared`] image for `(entry, root)`.
    #[must_use]
    pub fn get(&self, entry: &Name, root: Option<&Name>) -> Option<Arc<Prepared>> {
        let state = self.inner.lock().expect("region cache lock poisoned");
        let id = state
            .key_index
            .get(&(entry.clone(), root.cloned()))
            .copied()?;
        state.regions.get(&id).map(|e| Arc::clone(&e.prepared))
    }

    /// Inserts or replaces a compiled [`Prepared`] image and registers all
    /// forward and transitive dependencies (`deps`) for invalidation.
    pub fn insert(
        &self,
        entry: Name,
        root: Option<Name>,
        prepared: Arc<Prepared>,
        mut deps: BTreeSet<Name>,
    ) -> RegionId {
        deps.insert(entry.clone());
        if let Some(root_name) = &root {
            deps.insert(root_name.clone());
        }
        for name in &prepared.bytecode.global_names {
            deps.insert(name.clone());
        }
        let mut state = self.inner.lock().expect("region cache lock poisoned");
        let key = (entry, root);
        if let Some(old_id) = state.key_index.remove(&key) {
            remove_region_entry(&mut state, old_id);
        }
        state.next_id = state.next_id.saturating_add(1);
        let id = state.next_id;
        for dep in &deps {
            state
                .binding_to_regions
                .entry(dep.clone())
                .or_default()
                .push(id);
        }
        state.key_index.insert(key.clone(), id);
        state.regions.insert(
            id,
            CachedRegionEntry {
                key,
                prepared,
                deps,
            },
        );
        id
    }

    /// Evicts all cached region entries immediately, dropping their backend handles.
    pub fn clear(&self) {
        let mut state = self.inner.lock().expect("region cache lock poisoned");
        state.regions.clear();
        state.key_index.clear();
        state.binding_to_regions.clear();
    }

    /// Returns the number of currently valid cached region images.
    #[must_use]
    pub fn len(&self) -> usize {
        self.inner
            .lock()
            .expect("region cache lock poisoned")
            .regions
            .len()
    }

    /// Returns `true` if no region images are currently cached.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the number of invalidation transactions that evicted at least one region.
    #[must_use]
    pub fn invalidations(&self) -> u64 {
        self.inner
            .lock()
            .expect("region cache lock poisoned")
            .invalidations
    }
}

impl RegionInvalidator for NativeRegionCache {
    fn invalidate(&mut self, bindings: &[Name]) {
        if bindings.is_empty() {
            return;
        }
        let mut state = self.inner.lock().expect("region cache lock poisoned");
        let mut to_remove = BTreeSet::new();
        for name in bindings {
            if let Some(ids) = state.binding_to_regions.get(name) {
                for &id in ids {
                    to_remove.insert(id);
                }
            }
        }
        if to_remove.is_empty() {
            return;
        }
        for id in to_remove {
            remove_region_entry(&mut state, id);
        }
        state.invalidations = state.invalidations.saturating_add(1);
    }
}

fn remove_region_entry(state: &mut CacheState, id: RegionId) {
    let Some(entry) = state.regions.remove(&id) else {
        return;
    };
    state.key_index.remove(&entry.key);
    for dep in &entry.deps {
        if let Some(ids) = state.binding_to_regions.get_mut(dep) {
            ids.retain(|&other| other != id);
            if ids.is_empty() {
                state.binding_to_regions.remove(dep);
            }
        }
    }
}
