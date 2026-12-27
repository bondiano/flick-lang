//! Deterministic priority-queue worklist and VM-profile budget admission for
//! polymorphic specialization (`#2565`).

use std::cmp::{Ordering, Reverse};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use flick_ir::vm_profile::ValidatedVmProfile;

use super::classify::{Classification, ItemEntry, ProgramIndex};
use super::types::DefKey;
use super::work::WorkItem;

/// Deterministic priority queue over pending specialization [`WorkItem`]s.
///
/// Orders higher `priority` first and breaks ties strictly by insertion
/// sequence (`Reverse(seq)`). When no VM profile is active (`priority == 0`
/// everywhere), pop order is byte-for-byte identical to FIFO [`VecDeque`].
#[derive(Default)]
pub(crate) struct WorkQueue {
    heap: BinaryHeap<PrioritizedWork>,
    next_seq: u64,
}

impl WorkQueue {
    pub(crate) fn push(&mut self, priority: u64, item: WorkItem) {
        let seq = self.next_seq;
        self.next_seq = self.next_seq.saturating_add(1);
        self.heap.push(PrioritizedWork {
            priority,
            seq,
            item,
        });
    }

    pub(crate) fn pop(&mut self) -> Option<WorkItem> {
        self.heap.pop().map(|entry| entry.item)
    }
}

struct PrioritizedWork {
    priority: u64,
    seq: u64,
    item: WorkItem,
}

impl PartialEq for PrioritizedWork {
    fn eq(&self, other: &Self) -> bool {
        self.priority == other.priority && self.seq == other.seq
    }
}

impl Eq for PrioritizedWork {}

impl PartialOrd for PrioritizedWork {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for PrioritizedWork {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.priority, Reverse(self.seq)).cmp(&(other.priority, Reverse(other.seq)))
    }
}

/// Profile-guided hotness ranking and graceful budget admission policy.
pub(crate) struct ProfilePriority<'p> {
    profile: &'p ValidatedVmProfile,
    /// Hotness score for every specializable definition with observed activity
    /// in the validated profile, used to reserve budget slots for hotter calls
    /// ahead of colder ones even when cold calls appear earlier in source order.
    ranked_hot_defs: BTreeMap<DefKey, u64>,
    admitted_defs: BTreeSet<DefKey>,
}

impl<'p> ProfilePriority<'p> {
    pub(crate) fn new(
        profile: &'p ValidatedVmProfile,
        index: &ProgramIndex<'_>,
        classification: &Classification,
    ) -> Option<Self> {
        if !profile.usable || profile.matched.is_empty() {
            return None;
        }
        let mut ranked_hot_defs = BTreeMap::new();
        for (def, entry) in &index.items {
            if classification.fallback_reason(def).is_some() {
                continue;
            }
            let specializable = match entry {
                ItemEntry::Value {
                    type_params, dicts, ..
                } => !type_params.is_empty() || !dicts.is_empty(),
                ItemEntry::Instance { .. } => true,
                _ => false,
            };
            if !specializable {
                continue;
            }
            let score = profile.hotness_score(&def.0, &def.1);
            if score > 0 {
                ranked_hot_defs.insert(def.clone(), score);
            }
        }
        Some(Self {
            profile,
            ranked_hot_defs,
            admitted_defs: BTreeSet::new(),
        })
    }

    /// Returns the deterministic priority score for `def` (higher pops first).
    pub(crate) fn score(&self, def: &DefKey) -> u64 {
        self.profile.hotness_score(&def.0, &def.1)
    }

    /// Returns `true` when admitting `def` as a specialized instance would
    /// exceed `max_instances` or starve a strictly hotter unadmitted reachable
    /// definition of its remaining specialization slot.
    pub(crate) fn should_defer_to_fallback(
        &self,
        def: &DefKey,
        total_specialized: usize,
        max_instances: usize,
    ) -> bool {
        if total_specialized >= max_instances {
            return true;
        }
        let remaining = max_instances - total_specialized;
        let cur_score = self.score(def);
        let hotter_waiting = self
            .ranked_hot_defs
            .iter()
            .filter(|&(other, &other_score)| {
                other != def && !self.admitted_defs.contains(other) && other_score > cur_score
            })
            .count();
        hotter_waiting >= remaining
    }

    /// Records that `def` received at least one specialized instance.
    pub(crate) fn mark_admitted(&mut self, def: &DefKey) {
        self.admitted_defs.insert(def.clone());
    }
}
