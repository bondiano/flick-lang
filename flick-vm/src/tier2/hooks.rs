//! Deterministic execution counters and bailout test hooks for tier 2.

use std::collections::BTreeMap;

/// Reason a tier-2 compiled integer loop bailed out and replayed on tier 1.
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
    /// A caller-installed bailout test hook forced replay on tier 1.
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

/// Deterministic execution counters collected during a tier-2 run.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExecutionCounters {
    /// Number of invocations of Cranelift-compiled native loops.
    pub native_calls: u64,
    /// Total number of loop bailouts that replayed cleanly on tier 1.
    pub loop_bailouts: u64,
    /// Total number of tier-1 bytecode instructions dispatched.
    pub instructions_dispatched: u64,
    /// Per-reason breakdown of `loop_bailouts`.
    pub bailouts_by_kind: BTreeMap<BailoutKind, u64>,
}

impl ExecutionCounters {
    /// Records one native loop bailout of `kind`.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) fn record_bailout(&mut self, kind: BailoutKind) {
        self.loop_bailouts += 1;
        *self.bailouts_by_kind.entry(kind).or_insert(0) += 1;
    }

    /// Returns how many bailouts of `kind` occurred during execution.
    #[must_use]
    pub fn bailouts_of(&self, kind: BailoutKind) -> u64 {
        self.bailouts_by_kind.get(&kind).copied().unwrap_or(0)
    }
}

/// Test hook controlling forced bailouts during tier-2 native loop execution.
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
