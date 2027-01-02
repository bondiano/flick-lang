//! Serializable deterministic execution and heap counters for standalone VM runs.

use serde::{Deserialize, Serialize};

use crate::native::ExecutionCounters;
#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::GpuRunStats;
use flick_vm_core::{Heap, Stats as HeapStats, StorageBytes};

use super::profile::EngineMetrics;

/// Deterministic execution and heap counters collected during an instrumented VM run.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunStats {
    /// `reference` or `engine`.
    pub tier: String,
    /// Whether the Engine ran with native code.
    pub native: bool,
    pub instructions_dispatched: u64,
    pub allocations: u64,
    pub frees: u64,
    pub dups: u64,
    pub drops: u64,
    pub reuses: u64,
    /// High-water mark of live counted VM heap objects during execution.
    #[serde(default)]
    pub peak_live_objects: u64,
    /// High-water mark of tracked VM heap bytes during execution.
    #[serde(default)]
    pub peak_live_bytes: u64,
    /// The most each part of the VM's storage took, live or not.
    #[serde(default)]
    pub storage: StorageBytes,
    pub frames: u64,
    pub native_calls: u64,
    pub region_calls: u64,
    pub loop_bailouts: u64,
    pub region_bailouts: u64,
    pub guard_fallbacks: u64,
    /// Number of bounded transient collection sessions entered.
    #[serde(default)]
    pub transient_sessions_entered: u64,
    /// Number of in-place collection edits inside transient sessions.
    #[serde(default)]
    pub transient_in_place_edits: u64,
    /// Number of collection nodes copied on first write inside transient sessions.
    #[serde(default)]
    pub transient_copied_nodes: u64,
    /// Native GPU counters and adapter metadata when the program executed GPU operations.
    #[cfg(not(target_arch = "wasm32"))]
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gpu: Option<GpuRunStats>,
}

impl RunStats {
    /// Builds the [`RunStats`] of an Engine run, `native` saying whether it
    /// ran with native code, from heap statistics, the interpreter's metrics
    /// and the native-code counters.
    #[must_use]
    pub fn from_parts(
        native: bool,
        heap: HeapStats,
        vm: EngineMetrics,
        counters: &ExecutionCounters,
    ) -> Self {
        let mut stats = Self {
            tier: "engine".to_owned(),
            native,
            instructions_dispatched: vm.dispatches,
            allocations: 0,
            frees: 0,
            dups: 0,
            drops: 0,
            reuses: 0,
            peak_live_objects: 0,
            peak_live_bytes: 0,
            storage: StorageBytes::default(),
            frames: vm.frames,
            native_calls: counters.native_calls,
            region_calls: counters.region_calls,
            loop_bailouts: counters.loop_bailouts,
            region_bailouts: counters.region_bailouts,
            guard_fallbacks: vm.guard_fallbacks,
            transient_sessions_entered: 0,
            transient_in_place_edits: 0,
            transient_copied_nodes: 0,
            #[cfg(not(target_arch = "wasm32"))]
            gpu: None,
        };
        stats.refresh_heap(heap);
        stats
    }

    /// Builds [`RunStats`] from heap statistics alone, for a run on `tier`
    /// (`reference` or `engine`) that executed no bytecode.
    #[must_use]
    pub fn from_heap_only(tier: &str, native: bool, heap: HeapStats) -> Self {
        let mut stats = Self {
            tier: tier.to_owned(),
            native,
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
        self.peak_live_objects = usize_to_u64(heap.peak_live_objects);
        self.transient_sessions_entered = usize_to_u64(heap.transient_sessions_entered);
        self.transient_in_place_edits = usize_to_u64(heap.transient_in_place_edits);
        self.transient_copied_nodes = usize_to_u64(heap.transient_copied_nodes);
    }

    /// Updates the high-water marks of the heap's live bytes and storage.
    pub fn refresh_peaks(&mut self, heap: &Heap) {
        self.peak_live_bytes = self
            .peak_live_bytes
            .max(usize_to_u64(heap.peak_live_bytes()));
        self.storage = heap.storage();
    }

    /// Attaches native GPU execution counters collected during the run.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn set_gpu(&mut self, gpu: Option<GpuRunStats>) {
        self.gpu = gpu;
    }
}

fn usize_to_u64(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}
