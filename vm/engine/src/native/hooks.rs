//! Deterministic execution counters and bailout test hooks for native code.

use std::collections::BTreeMap;

/// Reason a native compiled integer loop bailed out and replayed on the Engine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BailoutKind {
    /// An integer parameter or initial cell contents was not a 32-bit `Int`.
    NonIntInput,
    /// A cell or local variable handle was invalid, closed, or foreign.
    InvalidCell,
    /// Two cell/variable parameters aliased the same underlying heap object.
    AliasedCell,
    /// Remaining VM fuel budget was insufficient to complete the native loop.
    FuelBudget,
    /// Cooperative fiber scheduling, pending interrupt, or step mode required bytecode execution.
    SchedulerActive,
    /// The compiled Cranelift loop trapped at runtime.
    Trap,
    /// A caller-installed bailout test hook forced replay on the Engine.
    ForcedHook,
}

impl BailoutKind {
    /// Returns every distinct bailout kind in deterministic order.
    pub const ALL: [Self; 7] = [
        Self::NonIntInput,
        Self::InvalidCell,
        Self::AliasedCell,
        Self::FuelBudget,
        Self::SchedulerActive,
        Self::Trap,
        Self::ForcedHook,
    ];
}

/// Reason a native compiled pure region bailed out and replayed on the Engine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RegionBailoutKind {
    /// A runtime type/layout/closure/scheduler/fuel guard failed.
    Guard,
    /// The compiled Cranelift region trapped at runtime.
    Trap,
    /// The 64 MiB linear-memory bump arena reached its hard limit.
    ArenaLimit,
    /// An input or output value could not be represented in the region ABI.
    UnrepresentableValue,
    /// An external `CellHandle` identity check failed or was invalid/foreign.
    CellIdentity,
}

impl RegionBailoutKind {
    /// Returns every distinct region bailout kind in deterministic order.
    pub const ALL: [Self; 5] = [
        Self::Guard,
        Self::Trap,
        Self::ArenaLimit,
        Self::UnrepresentableValue,
        Self::CellIdentity,
    ];
}

/// Deterministic execution counters collected during a native run.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExecutionCounters {
    /// Number of invocations of Cranelift-compiled native loops.
    pub native_calls: u64,
    /// Total number of loop bailouts that replayed cleanly on the Engine.
    pub loop_bailouts: u64,
    /// Total number of Engine bytecode instructions dispatched.
    pub instructions_dispatched: u64,
    /// Per-reason breakdown of `loop_bailouts`.
    pub bailouts_by_kind: BTreeMap<BailoutKind, u64>,
    /// Number of invocations of Cranelift-compiled pure regions.
    pub region_calls: u64,
    /// Total number of pure region bailouts that replayed cleanly on the Engine.
    pub region_bailouts: u64,
    /// Per-reason breakdown of `region_bailouts`.
    pub region_bailouts_by_kind: BTreeMap<RegionBailoutKind, u64>,
    /// Heap objects copied into and out of region memory, for calls that then
    /// bailed out too. An object reached twice is copied twice; scalars and
    /// cells cost none.
    pub region_copies: u64,
    /// Region calls that ran over the heap itself, without copies.
    pub region_heap_calls: u64,
    /// The words the heap took up at the end, those of free blocks included.
    pub heap_words: usize,
    /// The objects a run left in its heap, which should be none.
    pub left_objects: usize,
    /// Native C calls made through `foreign … from "<library>"` bindings.
    pub ffi_calls: u64,
    /// Values copied to make those calls: an exported or imported string,
    /// struct or closure, a C string, a pinned byte buffer, and a string or
    /// struct read back from C. Scalars, handles, pointers and `Bytes`, which
    /// C borrows in place from the flat heap, cost none.
    pub ffi_copies: u64,
}

impl ExecutionCounters {
    /// Records one native loop bailout of `kind`.
    #[cfg(feature = "wasm-region-emit")]
    pub(crate) fn record_bailout(&mut self, kind: BailoutKind) {
        self.loop_bailouts += 1;
        *self.bailouts_by_kind.entry(kind).or_insert(0) += 1;
    }

    /// Returns how many bailouts of `kind` occurred during execution.
    #[must_use]
    pub fn bailouts_of(&self, kind: BailoutKind) -> u64 {
        self.bailouts_by_kind.get(&kind).copied().unwrap_or(0)
    }

    /// Records one pure region bailout of `kind`.
    #[cfg(feature = "wasm-region-emit")]
    pub(crate) fn record_region_bailout(&mut self, kind: RegionBailoutKind) {
        self.region_bailouts += 1;
        *self.region_bailouts_by_kind.entry(kind).or_insert(0) += 1;
    }

    /// Returns how many region bailouts of `kind` occurred during execution.
    #[must_use]
    pub fn region_bailouts_of(&self, kind: RegionBailoutKind) -> u64 {
        self.region_bailouts_by_kind
            .get(&kind)
            .copied()
            .unwrap_or(0)
    }

    /// Adds the counts of a later part of the same execution.
    pub(crate) fn merge(&mut self, other: &Self) {
        self.native_calls += other.native_calls;
        self.loop_bailouts += other.loop_bailouts;
        self.instructions_dispatched += other.instructions_dispatched;
        self.region_calls += other.region_calls;
        self.region_bailouts += other.region_bailouts;
        self.region_copies += other.region_copies;
        self.region_heap_calls += other.region_heap_calls;
        self.heap_words = self.heap_words.max(other.heap_words);
        self.left_objects += other.left_objects;
        self.ffi_calls += other.ffi_calls;
        self.ffi_copies += other.ffi_copies;
        for (kind, count) in &other.bailouts_by_kind {
            *self.bailouts_by_kind.entry(*kind).or_insert(0) += count;
        }
        for (kind, count) in &other.region_bailouts_by_kind {
            *self.region_bailouts_by_kind.entry(*kind).or_insert(0) += count;
        }
    }
}

/// Test hook controlling forced bailouts during native loop execution.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum BailoutHook {
    /// Normal execution with no forced bailouts.
    #[default]
    None,
    /// Force a pre-call bailout with the given [`BailoutKind`] before touching any cells.
    ForceBeforeCall(BailoutKind),
    /// Trigger an actual WebAssembly `unreachable` trap inside the compiled Cranelift loop.
    ForceWasmTrap,
    /// Cap the native loop iteration budget to `max_iters`, forcing a mid-loop
    /// [`BailoutKind::FuelBudget`] bailout from compiled native code while leaving all cells untouched.
    ForceFuelBailoutAfter(u64),
}

/// Test hook controlling forced bailouts during native pure region execution.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum RegionBailoutHook {
    /// Normal execution with no forced bailouts.
    #[default]
    None,
    /// Force a pre-call bailout with the given [`RegionBailoutKind`] before entering Wasm.
    ForceBeforeCall(RegionBailoutKind),
    /// Trigger an actual WebAssembly `unreachable` trap inside the compiled pure region.
    ForceWasmTrap,
    /// Force the compiled pure region entry wrapper to trigger a runtime `Guard` bailout inside Wasm.
    ForceWasmGuard,
    /// Force the 64 MiB linear-memory arena allocator to hit [`RegionBailoutKind::ArenaLimit`].
    ForceArenaLimit,
    /// Force nothing, but run every region with an arena and none over the heap.
    OnlyArena,
}
