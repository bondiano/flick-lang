//! Serializable deterministic execution and heap counters for standalone VM runs.

use serde::{Deserialize, Serialize};

use crate::tier0::Stats as HeapStats;
use crate::tier2::ExecutionCounters;

use super::profile::Tier1Metrics;

/// Deterministic execution and heap counters collected during an instrumented VM run.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunStats {
    pub tier: String,
    pub instructions_dispatched: u64,
    pub allocations: u64,
    pub frees: u64,
    pub dups: u64,
    pub drops: u64,
    pub reuses: u64,
    pub frames: u64,
    pub native_calls: u64,
    pub region_calls: u64,
    pub loop_bailouts: u64,
    pub region_bailouts: u64,
    pub guard_fallbacks: u64,
}

impl RunStats {
    /// Builds [`RunStats`] from heap statistics, tier-1 instrumentation metrics,
    /// and tier-2 native execution counters.
    #[must_use]
    pub fn from_parts(
        tier: &str,
        heap: HeapStats,
        vm: Tier1Metrics,
        tier2: &ExecutionCounters,
    ) -> Self {
        let mut stats = Self {
            tier: tier.to_owned(),
            instructions_dispatched: vm.dispatches,
            allocations: 0,
            frees: 0,
            dups: 0,
            drops: 0,
            reuses: 0,
            frames: vm.frames,
            native_calls: tier2.native_calls,
            region_calls: tier2.region_calls,
            loop_bailouts: tier2.loop_bailouts,
            region_bailouts: tier2.region_bailouts,
            guard_fallbacks: vm.guard_fallbacks,
        };
        stats.refresh_heap(heap);
        stats
    }

    /// Builds [`RunStats`] from heap statistics alone (used for tier 0 runs).
    #[must_use]
    pub fn from_heap_only(tier: &str, heap: HeapStats) -> Self {
        let mut stats = Self {
            tier: tier.to_owned(),
            ..Self::default()
        };
        stats.refresh_heap(heap);
        stats
    }

    /// Refreshes heap counters from `heap` (for example, after dropping the
    /// returned value and running `Heap::finish`).
    pub fn refresh_heap(&mut self, heap: HeapStats) {
        self.allocations = usize_to_u64(heap.allocations);
        self.frees = usize_to_u64(heap.frees);
        self.dups = usize_to_u64(heap.dups);
        self.drops = usize_to_u64(heap.drops);
        self.reuses = usize_to_u64(heap.reuses);
    }
}

fn usize_to_u64(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}
