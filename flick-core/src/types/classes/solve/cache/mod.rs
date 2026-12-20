//! Bounded, context-sensitive in-memory memoization for class-constraint
//! closure construction and entailment.
//!
//! Three generation-keyed caches complement (without duplicating) persistent
//! module-interface invalidation:
//! 1. [`ClosureCache`]: reuses superclass-closed assumptions (`Rc<ClosedGivens>`)
//!    across wanted constraints sharing identical meta-free givens, local
//!    dictionaries, and GADT equalities.
//! 2. [`GroundCache`]: reuses closed, assumption-free ground `Outcome::Solved`
//!    derivations across scopes whenever no atomic or quantified assumption in
//!    the querying scope mentions any class used by the cached derivation (or
//!    the goal is a monotonic compiler-owned ownership predicate).
//! 3. [`ScopedCache`]: reuses meta-free `Outcome::Solved` derivations under an
//!    alpha-canonical solver context (goal, ordinary and quantified givens,
//!    evidence-leaf identity, exclusions, and GADT equalities) via hygienic
//!    [`TemplateDict`] rebinding.
//!
//! Never cached: unresolved metavariables (`Type::Meta` / `Atom::Meta`),
//! blocked type-level applications (`Index::Apply`), `Type::Error`,
//! `Dict::Error`, `Dict::Site`, `AllFields`, row equalities, private storage
//! regions, or any non-`Solved` outcome (`Stuck`, `Missing`, `Conflict`,
//! `Budget`). Every cache clears on `Env::generation` changes, enforces strict
//! entry and AST node caps via FIFO eviction, and preserves `Limits::depth`
//! via tracked `sub_depth`.

mod ops;
mod remap;
mod template;
mod walk;

#[cfg(any(test, not(target_arch = "wasm32")))]
use std::cell::Cell;
use std::cell::RefCell;
use std::collections::{HashMap, VecDeque};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use super::ClosedGivens;
use crate::types::classes::Dict;
use crate::types::ty::Type;
use crate::types::unify::Equality;
pub(super) use ops::{EntailCacheBegin, EntailCacheGuard};
pub(super) use template::ContextSummary;
use template::{ScopedKey, TemplateDict};
use walk::{equalities_match_pairs, hash_dict, is_cacheable_type};

/// Maximum distinct closure entries retained per checker instance.
pub(in crate::types::classes) const MAX_CLOSURE_ENTRIES: usize = 128;
/// Maximum total AST nodes across closure input givens, locals, and equalities.
const MAX_CLOSURE_KEY_NODES: usize = 8192;
/// Maximum distinct ground entailment entries retained per checker instance.
pub(in crate::types::classes) const MAX_GROUND_ENTRIES: usize = 4096;
/// Maximum distinct scoped entailment entries retained per checker instance.
pub(in crate::types::classes) const MAX_SCOPED_ENTRIES: usize = 4096;
/// Maximum AST nodes in a single cached goal constraint.
const MAX_GOAL_NODES: usize = 512;
/// Maximum total AST nodes across a cached [`ClosedGivens`] context.
const MAX_CONTEXT_NODES: usize = 16384;
/// Maximum nodes in a cached dictionary expression.
const MAX_CACHED_DICT_NODES: usize = 2048;

/// Controls whether in-memory solver memoization is active (used by
/// cache-on vs cache-off differential tests).
#[cfg(test)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::types) enum CacheMode {
    #[default]
    Enabled,
    Disabled,
}

/// Deterministic solver cache counters for native telemetry and tests.
#[cfg(any(test, not(target_arch = "wasm32")))]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(in crate::types) struct CacheCounters {
    pub closure_hits: u64,
    #[cfg(test)]
    pub ground_hits: u64,
    #[cfg(test)]
    pub ground_misses: u64,
    #[cfg(test)]
    pub ground_inserts: u64,
    pub scoped_hits: u64,
    pub scoped_misses: u64,
    pub scoped_inserts: u64,
    pub evictions: u64,
    #[cfg(test)]
    pub env_clears: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::types::classes::solve) struct ClosureKey {
    givens: Vec<Type>,
    local: Vec<(Type, Dict)>,
    equalities: Vec<(u32, Type)>,
}

impl Hash for ClosureKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.givens.hash(state);
        self.local.len().hash(state);
        for (ty, dict) in &self.local {
            ty.hash(state);
            hash_dict(dict, state);
        }
        self.equalities.hash(state);
    }
}

#[derive(Debug, Default)]
struct ClosureCache {
    env_generation: u64,
    last: Option<(ClosureKey, Rc<ClosedGivens>)>,
    entries: HashMap<ClosureKey, Rc<ClosedGivens>>,
    order: VecDeque<ClosureKey>,
}

impl ClosureCache {
    fn sync_generation(&mut self, env_generation: u64) -> bool {
        if self.env_generation == env_generation {
            return false;
        }
        let had = !self.entries.is_empty() || self.last.is_some();
        self.clear();
        self.env_generation = env_generation;
        had
    }

    fn clear(&mut self) {
        self.last = None;
        self.entries.clear();
        self.order.clear();
    }

    fn get_last(
        &self,
        env_generation: u64,
        givens: &[Type],
        local: &[(Type, Dict)],
        equalities: &[Equality],
    ) -> Option<Rc<ClosedGivens>> {
        if self.env_generation != env_generation {
            return None;
        }
        let (key, value) = self.last.as_ref()?;
        if key.givens.as_slice() == givens
            && key.local.as_slice() == local
            && equalities_match_pairs(&key.equalities, equalities)
        {
            Some(Rc::clone(value))
        } else {
            None
        }
    }

    fn get(&mut self, key: &ClosureKey) -> Option<Rc<ClosedGivens>> {
        let value = self.entries.get(key).cloned()?;
        self.last = Some((key.clone(), Rc::clone(&value)));
        Some(value)
    }

    fn insert(&mut self, key: ClosureKey, value: Rc<ClosedGivens>) -> bool {
        if self.entries.contains_key(&key) {
            self.last = Some((key, value));
            return false;
        }
        let mut evicted = false;
        while self.entries.len() >= MAX_CLOSURE_ENTRIES {
            if let Some(oldest) = self.order.pop_front() {
                self.entries.remove(&oldest);
                evicted = true;
            } else {
                break;
            }
        }
        self.last = Some((key.clone(), Rc::clone(&value)));
        self.order.push_back(key.clone());
        self.entries.insert(key, value);
        evicted
    }
}

/// Cached closed, assumption-free ground derivation.
#[derive(Debug, Clone)]
struct GroundEntry {
    pub dict: Dict,
    pub sub_depth: u32,
    pub is_ownership: bool,
    pub classes_used: Vec<(String, String)>,
}

#[derive(Debug, Default)]
struct GroundCache {
    env_generation: u64,
    entries: HashMap<Type, GroundEntry>,
    order: VecDeque<Type>,
}

impl GroundCache {
    fn sync_generation(&mut self, env_generation: u64) -> bool {
        if self.env_generation == env_generation {
            return false;
        }
        let had = !self.entries.is_empty();
        self.clear();
        self.env_generation = env_generation;
        had
    }

    fn clear(&mut self) {
        self.entries.clear();
        self.order.clear();
    }

    fn get(&self, key: &Type) -> Option<&GroundEntry> {
        self.entries.get(key)
    }

    fn contains_key(&self, key: &Type) -> bool {
        self.entries.contains_key(key)
    }

    fn insert(&mut self, key: Type, entry: GroundEntry) -> (bool, bool) {
        if self.entries.contains_key(&key) {
            return (false, false);
        }
        let mut evicted = false;
        while self.entries.len() >= MAX_GROUND_ENTRIES {
            if let Some(oldest) = self.order.pop_front() {
                self.entries.remove(&oldest);
                evicted = true;
            } else {
                break;
            }
        }
        self.order.push_back(key.clone());
        self.entries.insert(key, entry);
        (true, evicted)
    }
}

/// Dictionary template whose scope-dependent evidence leaves are abstracted as

#[derive(Debug, Clone)]
struct ScopedEntry {
    pub template: TemplateDict,
    pub sub_depth: u32,
}

#[derive(Debug, Default)]
struct ScopedCache {
    env_generation: u64,
    entries: HashMap<ScopedKey, ScopedEntry>,
    order: VecDeque<ScopedKey>,
}

impl ScopedCache {
    fn sync_generation(&mut self, env_generation: u64) -> bool {
        if self.env_generation == env_generation {
            return false;
        }
        let had = !self.entries.is_empty();
        self.clear();
        self.env_generation = env_generation;
        had
    }

    fn clear(&mut self) {
        self.entries.clear();
        self.order.clear();
    }

    fn get(&self, key: &ScopedKey) -> Option<&ScopedEntry> {
        self.entries.get(key)
    }

    fn insert(&mut self, key: ScopedKey, entry: ScopedEntry) -> (bool, bool) {
        if self.entries.contains_key(&key) {
            return (false, false);
        }
        let mut evicted = false;
        while self.entries.len() >= MAX_SCOPED_ENTRIES {
            if let Some(oldest) = self.order.pop_front() {
                self.entries.remove(&oldest);
                evicted = true;
            } else {
                break;
            }
        }
        self.order.push_back(key.clone());
        self.entries.insert(key, entry);
        (true, evicted)
    }
}

/// Container holding all three bounded solver caches and deterministic metrics.
#[derive(Debug, Default)]
pub(in crate::types::classes) struct SolverCache {
    #[cfg(test)]
    pub(in crate::types::classes) mode: CacheMode,
    closure: RefCell<ClosureCache>,
    ground: GroundCache,
    scoped: ScopedCache,
    #[cfg(any(test, not(target_arch = "wasm32")))]
    closure_hits: Cell<u64>,
    #[cfg(any(test, not(target_arch = "wasm32")))]
    closure_evictions: Cell<u64>,
    #[cfg(test)]
    closure_env_clears: Cell<u64>,
    #[cfg(any(test, not(target_arch = "wasm32")))]
    counters: CacheCounters,
}

impl SolverCache {
    #[cfg(test)]
    fn is_disabled(&self) -> bool {
        self.mode == CacheMode::Disabled
    }

    fn sync_entail_generation(&mut self, env_generation: u64) {
        let cleared_ground = self.ground.sync_generation(env_generation);
        let cleared_scoped = self.scoped.sync_generation(env_generation);
        #[cfg(test)]
        if cleared_ground || cleared_scoped {
            self.counters.env_clears = self.counters.env_clears.saturating_add(1);
        }
        #[cfg(not(test))]
        let _ = (cleared_ground, cleared_scoped);
    }

    fn get_ground(&self, key: &Type) -> Option<&GroundEntry> {
        self.ground.get(key)
    }

    fn contains_ground(&self, key: &Type) -> bool {
        self.ground.contains_key(key)
    }

    #[cfg(test)]
    fn record_ground_hit(&mut self) {
        self.counters.ground_hits = self.counters.ground_hits.saturating_add(1);
    }

    #[cfg(test)]
    fn record_ground_miss(&mut self) {
        self.counters.ground_misses = self.counters.ground_misses.saturating_add(1);
    }

    fn insert_ground(&mut self, key: Type, entry: GroundEntry) -> bool {
        let (inserted, evicted) = self.ground.insert(key, entry);
        #[cfg(test)]
        if inserted {
            self.counters.ground_inserts = self.counters.ground_inserts.saturating_add(1);
        }
        #[cfg(any(test, not(target_arch = "wasm32")))]
        if evicted {
            self.counters.evictions = self.counters.evictions.saturating_add(1);
        }
        #[cfg(all(not(test), target_arch = "wasm32"))]
        let _ = evicted;
        inserted
    }

    fn get_scoped(&self, key: &ScopedKey) -> Option<&ScopedEntry> {
        self.scoped.get(key)
    }

    #[cfg(any(test, not(target_arch = "wasm32")))]
    fn record_scoped_hit(&mut self) {
        self.counters.scoped_hits = self.counters.scoped_hits.saturating_add(1);
    }

    #[cfg(any(test, not(target_arch = "wasm32")))]
    fn record_scoped_miss(&mut self) {
        self.counters.scoped_misses = self.counters.scoped_misses.saturating_add(1);
    }

    fn insert_scoped(&mut self, key: ScopedKey, entry: ScopedEntry) -> bool {
        let (inserted, evicted) = self.scoped.insert(key, entry);
        #[cfg(any(test, not(target_arch = "wasm32")))]
        {
            if inserted {
                self.counters.scoped_inserts = self.counters.scoped_inserts.saturating_add(1);
            }
            if evicted {
                self.counters.evictions = self.counters.evictions.saturating_add(1);
            }
        }
        #[cfg(all(not(test), target_arch = "wasm32"))]
        let _ = evicted;
        inserted
    }

    pub(in crate::types::classes::solve) fn lookup_closure(
        &self,
        env_generation: u64,
        givens: &[Type],
        local: &[(Type, Dict)],
        equalities: &[Equality],
    ) -> ClosureProbe {
        #[cfg(test)]
        if self.is_disabled() {
            return ClosureProbe::Skip;
        }
        {
            let cache = self.closure.borrow();
            if let Some(hit) = cache.get_last(env_generation, givens, local, equalities) {
                #[cfg(any(test, not(target_arch = "wasm32")))]
                self.closure_hits
                    .set(self.closure_hits.get().saturating_add(1));
                return ClosureProbe::Hit(hit);
            }
        }
        let mut budget = MAX_CLOSURE_KEY_NODES;
        for g in givens {
            if !is_cacheable_type(g, &mut budget) {
                return ClosureProbe::Skip;
            }
        }
        for (ty, _) in local {
            if !is_cacheable_type(ty, &mut budget) {
                return ClosureProbe::Skip;
            }
        }
        let mut eq_pairs = Vec::with_capacity(equalities.len());
        for eq in equalities {
            if !is_cacheable_type(&eq.ty, &mut budget) {
                return ClosureProbe::Skip;
            }
            eq_pairs.push((eq.skolem, eq.ty.clone()));
        }
        let key = ClosureKey {
            givens: givens.to_vec(),
            local: local.to_vec(),
            equalities: eq_pairs,
        };
        let mut cache = self.closure.borrow_mut();
        let cleared = cache.sync_generation(env_generation);
        #[cfg(test)]
        if cleared {
            self.closure_env_clears
                .set(self.closure_env_clears.get().saturating_add(1));
        }
        #[cfg(not(test))]
        let _ = cleared;
        if let Some(hit) = cache.get(&key) {
            #[cfg(any(test, not(target_arch = "wasm32")))]
            self.closure_hits
                .set(self.closure_hits.get().saturating_add(1));
            return ClosureProbe::Hit(hit);
        }
        ClosureProbe::Miss(key)
    }

    pub(in crate::types::classes::solve) fn store_closure(
        &self,
        env_generation: u64,
        key: ClosureKey,
        value: Rc<ClosedGivens>,
    ) {
        #[cfg(test)]
        if self.is_disabled() {
            return;
        }
        let mut cache = self.closure.borrow_mut();
        let cleared = cache.sync_generation(env_generation);
        #[cfg(test)]
        if cleared {
            self.closure_env_clears
                .set(self.closure_env_clears.get().saturating_add(1));
        }
        #[cfg(not(test))]
        let _ = cleared;
        let evicted = cache.insert(key, value);
        #[cfg(any(test, not(target_arch = "wasm32")))]
        if evicted {
            self.closure_evictions
                .set(self.closure_evictions.get().saturating_add(1));
        }
        #[cfg(all(not(test), target_arch = "wasm32"))]
        let _ = evicted;
    }

    #[cfg(any(test, not(target_arch = "wasm32")))]
    pub(in crate::types) fn snapshot_counters(&self) -> CacheCounters {
        let mut out = self.counters;
        out.closure_hits = self.closure_hits.get();
        out.evictions = out.evictions.saturating_add(self.closure_evictions.get());
        #[cfg(test)]
        {
            out.env_clears = out.env_clears.saturating_add(self.closure_env_clears.get());
        }
        out
    }

    #[cfg(test)]
    pub(in crate::types::classes) fn lens(&self) -> (usize, usize, usize) {
        (
            self.closure.borrow().entries.len(),
            self.ground.entries.len(),
            self.scoped.entries.len(),
        )
    }
}

pub(in crate::types::classes::solve) enum ClosureProbe {
    Skip,
    Hit(Rc<ClosedGivens>),
    Miss(ClosureKey),
}

#[test]
fn erased_witness_keys_preserve_the_wrapper_and_visit_the_inner_type() {
    let erased = |ty| Type::Erased(Box::new(ty));
    let witness = erased(Type::Skolem(42));
    assert!(walk::is_strictly_ground(&erased(Type::Tuple(vec![]))));
    assert!(!walk::is_strictly_ground(&witness));
    assert!(!is_cacheable_type(&erased(Type::Error), &mut 2));
    assert!(!is_cacheable_type(&witness, &mut 1));

    let mut ids = Vec::new();
    assert!(walk::collect_cacheable_skolems(&witness, &mut ids, &mut 2));
    assert_eq!(ids, [42]);
    let mut canonical = Vec::new();
    assert_eq!(
        remap::remap_skolems(&witness, &mut canonical, &mut 2),
        Some(erased(Type::Skolem(0)))
    );
    assert_eq!(canonical, ids);
}

#[test]
fn scoped_cache_skips_oversized_goals_at_the_node_limit() {
    // The L4 alias in tests/check/fail/classes/resolution.fl expands to 256 lists.
    let list = Type::con("Std", "List");
    let goal = (0..256).fold(Type::Skolem(42), |arg, _| Type::app(list.clone(), arg));
    let mut budget = MAX_GOAL_NODES;
    assert!(remap::remap_skolems(&goal, &mut Vec::new(), &mut budget).is_none());
    assert_eq!(budget, 0);
}
