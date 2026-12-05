//! Tier-2 Cranelift pure region dispatch and zero-leak tier-1 bailout replay.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use std::sync::atomic::Ordering;

use super::machine::{Machine, RegVal};
use crate::tier2::region::runtime::{RegionRunOutcome, execute_region_entry};
use crate::tier2::{BailoutHook, RegionBailoutHook, RegionBailoutKind};

impl Machine<'_, '_> {
    #[inline]
    pub(super) fn has_tier2_region(&self, code: usize) -> bool {
        self.tier2
            .as_ref()
            .is_some_and(|t2| t2.regions.has_entry(code))
    }

    pub(super) fn record_tier2_region_bailout(&mut self, kind: RegionBailoutKind) {
        if let Some(t2) = self.tier2.as_mut() {
            t2.counters.record_region_bailout(kind);
        }
    }

    fn has_active_scheduler_or_zero_fuel(&self) -> bool {
        #[cfg(feature = "native-host")]
        let has_wall_deadline = self.test_wall_deadline.is_some();
        #[cfg(not(feature = "native-host"))]
        let has_wall_deadline = false;
        let has_external_interrupt = self
            .external_interrupt
            .as_ref()
            .is_some_and(|flag| flag.load(Ordering::Acquire));
        !self.run_queue.is_empty()
            || (!self.test_clock_mode && !self.timers.is_empty())
            || self.interrupt_requested.is_some()
            || has_wall_deadline
            || has_external_interrupt
            || self.fuel == 0
    }

    /// Attempts to execute pure function/entry `code` via the compiled Tier-2
    /// core WebAssembly module.
    ///
    /// On `Some(result)`, `self.fuel` is updated to the remaining fuel after the
    /// native execution; caller must release `args` via `Heap::drop_values`.
    /// On `None`, `self.fuel`, `self.heap`, and `args` remain untouched so Tier 1
    /// replays the call with its original unmodified inputs.
    pub(super) fn try_run_tier2_region(&mut self, code: usize, args: &[RegVal]) -> Option<RegVal> {
        if self.debug_blocks_native() {
            return None;
        }
        let (meta, instance, hook) = {
            let t2 = self.tier2.as_ref()?;
            let meta = t2.regions.entry_for(code)?;
            if t2.hook != BailoutHook::None
                || (t2.region_hook != RegionBailoutHook::ForceWasmTrap
                    && t2.trapped_regions.contains(&code))
                || (t2.region_hook != RegionBailoutHook::ForceArenaLimit
                    && t2.arena_limited_regions.contains(&code))
                || (t2.region_hook == RegionBailoutHook::None
                    && t2.heavy_boundary_regions.contains(&code))
                || meta
                    .integer_loop_candidates
                    .iter()
                    .any(|&loop_code| t2.loops.get(loop_code).is_some())
            {
                return None;
            }
            let instance = t2.regions.instance()?;
            (meta, instance, t2.region_hook)
        };
        if let RegionBailoutHook::ForceBeforeCall(kind) = hook {
            self.record_tier2_region_bailout(kind);
            return None;
        }
        if self.has_active_scheduler_or_zero_fuel() {
            self.record_tier2_region_bailout(RegionBailoutKind::Guard);
            return None;
        }
        if let Some(t2) = self.tier2.as_mut() {
            t2.counters.region_calls += 1;
        }

        match execute_region_entry(
            instance,
            meta,
            self.heap,
            self.image,
            self.execution,
            &self.globals,
            args,
            self.fuel,
            hook,
        ) {
            RegionRunOutcome::Completed {
                result,
                remaining_fuel,
                heavy_boundary,
            } => {
                if let Some(inst) = self.instrumentation.as_deref_mut() {
                    inst.metrics.native_region_entries += 1;
                }
                if heavy_boundary
                    && hook == RegionBailoutHook::None
                    && let Some(t2) = self.tier2.as_mut()
                {
                    t2.heavy_boundary_regions.insert(code);
                }
                self.fuel = remaining_fuel;
                Some(result)
            }
            RegionRunOutcome::Bailout {
                kind,
                heavy_boundary,
            } => {
                if kind == RegionBailoutKind::Trap
                    && hook != RegionBailoutHook::ForceWasmTrap
                    && let Some(t2) = self.tier2.as_mut()
                {
                    t2.trapped_regions.insert(code);
                } else if kind == RegionBailoutKind::ArenaLimit
                    && hook != RegionBailoutHook::ForceArenaLimit
                    && let Some(t2) = self.tier2.as_mut()
                {
                    t2.arena_limited_regions.insert(code);
                } else if heavy_boundary
                    && hook == RegionBailoutHook::None
                    && let Some(t2) = self.tier2.as_mut()
                {
                    t2.heavy_boundary_regions.insert(code);
                }
                self.record_tier2_region_bailout(kind);
                None
            }
        }
    }
}
