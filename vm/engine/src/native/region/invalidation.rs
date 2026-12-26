//! Target-independent live cache and `RegionInvalidator` for compiled native regions.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

use flick_core::ir::memory::Name;
use flick_vm_core::RegionInvalidator;
use flick_vm_core::flat::abi_bridge::BOUNDARY_ABI_VERSION;

use crate::native::Prepared;

/// Opaque identifier for a compiled native region entry in [`NativeRegionCache`].
pub type RegionId = u64;

#[derive(Debug)]
struct CachedRegionEntry {
    key: (Name, Option<Name>),
    prepared: Arc<Prepared>,
    deps: BTreeSet<Name>,
}

#[derive(Debug)]
struct CacheState {
    next_id: RegionId,
    generation: u64,
    abi_version: u32,
    regions: BTreeMap<RegionId, CachedRegionEntry>,
    key_index: BTreeMap<(Name, Option<Name>), RegionId>,
    binding_to_regions: BTreeMap<Name, Vec<RegionId>>,
    invalidations: u64,
    evictions: u64,
    stale_rejections: u64,
}

impl Default for CacheState {
    fn default() -> Self {
        Self {
            next_id: 0,
            generation: 1,
            abi_version: BOUNDARY_ABI_VERSION,
            regions: BTreeMap::new(),
            key_index: BTreeMap::new(),
            binding_to_regions: BTreeMap::new(),
            invalidations: 0,
            evictions: 0,
            stale_rejections: 0,
        }
    }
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

    /// Returns the current cache generation (bumped on invalidation, eviction,
    /// ABI version change, or clear).
    #[must_use]
    pub fn generation(&self) -> u64 {
        self.inner
            .lock()
            .expect("region cache lock poisoned")
            .generation
    }

    /// Returns the currently active boundary ABI version for cached regions.
    #[must_use]
    pub fn abi_version(&self) -> u32 {
        self.inner
            .lock()
            .expect("region cache lock poisoned")
            .abi_version
    }

    /// Inserts a background-compiled image only if neither the cache generation
    /// nor the boundary ABI version changed while it was compiling; otherwise
    /// discards the stale result and increments [`Self::stale_rejections`].
    #[must_use]
    pub fn try_insert_for_generation(
        &self,
        entry: Name,
        root: Option<Name>,
        prepared: Arc<Prepared>,
        mut deps: BTreeSet<Name>,
        expected_generation: u64,
        expected_abi_version: u32,
    ) -> Option<RegionId> {
        deps.insert(entry.clone());
        if let Some(root_name) = &root {
            deps.insert(root_name.clone());
        }
        for name in &prepared.bytecode.global_names {
            deps.insert(name.clone());
        }
        let mut state = self.inner.lock().expect("region cache lock poisoned");
        if state.generation != expected_generation || state.abi_version != expected_abi_version {
            state.stale_rejections = state.stale_rejections.saturating_add(1);
            return None;
        }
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
        Some(id)
    }

    /// Evicts a single cached region entry by [`RegionId`] and bumps generation.
    pub fn evict(&self, id: RegionId) -> bool {
        let mut state = self.inner.lock().expect("region cache lock poisoned");
        if !state.regions.contains_key(&id) {
            return false;
        }
        remove_region_entry(&mut state, id);
        state.evictions = state.evictions.saturating_add(1);
        state.generation = state.generation.saturating_add(1);
        true
    }

    /// Advances the active ABI version, discarding all cached entries built for
    /// older boundary contracts.
    pub fn bump_abi_version(&self) -> u32 {
        let mut state = self.inner.lock().expect("region cache lock poisoned");
        let evicted = state.regions.len() as u64;
        state.regions.clear();
        state.key_index.clear();
        state.binding_to_regions.clear();
        state.evictions = state.evictions.saturating_add(evicted);
        state.abi_version = state.abi_version.saturating_add(1);
        state.generation = state.generation.saturating_add(1);
        state.abi_version
    }

    /// Evicts all cached region entries immediately, dropping their backend handles.
    pub fn clear(&self) {
        let mut state = self.inner.lock().expect("region cache lock poisoned");
        let evicted = state.regions.len() as u64;
        state.regions.clear();
        state.key_index.clear();
        state.binding_to_regions.clear();
        state.evictions = state.evictions.saturating_add(evicted);
        state.generation = state.generation.saturating_add(1);
    }

    /// Returns the number of evicted region entries.
    #[must_use]
    pub fn evictions(&self) -> u64 {
        self.inner
            .lock()
            .expect("region cache lock poisoned")
            .evictions
    }

    /// Returns the number of stale compilation results rejected before install.
    #[must_use]
    pub fn stale_rejections(&self) -> u64 {
        self.inner
            .lock()
            .expect("region cache lock poisoned")
            .stale_rejections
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
        state.generation = state.generation.saturating_add(1);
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
