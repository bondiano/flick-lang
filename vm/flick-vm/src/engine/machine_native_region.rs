//! native pure-region dispatch and zero-leak Engine bailout replay.

#![cfg(feature = "wasm-region-emit")]

use std::sync::atomic::Ordering;

use super::machine::{Machine, RegVal, SliceBudget};
use crate::engine::native::region::runtime::{RegionRunOutcome, execute_region_entry};
use crate::engine::native::{BailoutHook, RegionBailoutHook, RegionBailoutKind};
use crate::sandbox::WallDeadline;

/// Maximum fuel granted to one pure-region Wasm invocation while a wall-clock
/// deadline is active (~5-20 ms in native/browser Wasm), so wall deadlines are
/// observed promptly without disabling native code under default sandboxes.
const NATIVE_REGION_WALL_MAX_FUEL: u64 = 2_000_000;

/// Fuel allowance per remaining wall-clock millisecond so tight deadlines
/// (e.g. 1-50 ms tests) bail out promptly before overshooting.
const NATIVE_REGION_WALL_FUEL_PER_MS: u64 = 20_000;

/// Minimum fuel slice granted to a pure-region call during cooperative stepping
/// (still strictly bounded by `self.fuel` and any wall-clock cap) so whole pure
/// entries such as the MTL planner finish in one Wasm call instead of thrashing
/// across small cooperative slices.
const COOP_REGION_MIN_FUEL: u64 = 2_000_000;

impl Machine<'_, '_> {
    #[inline]
    pub(super) fn has_native_region(&self, code: usize) -> bool {
        self.native
            .as_ref()
            .is_some_and(|t2| t2.regions.has_entry(code))
    }

    pub(super) fn record_native_region_bailout(&mut self, kind: RegionBailoutKind) {
        if let Some(t2) = self.native.as_mut() {
            t2.counters.record_region_bailout(kind);
        }
    }

    fn has_active_scheduler_or_zero_fuel(&self) -> bool {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let has_wall_deadline = self.test_wall_deadline.is_some();
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        let has_wall_deadline = false;
        let has_external_interrupt = self
            .attn
            .external_interrupt()
            .is_some_and(|flag| flag.load(Ordering::Acquire));
        let sandbox_expired = self
            .sandbox
            .wall_deadline
            .as_ref()
            .is_some_and(WallDeadline::is_expired);
        !self.run_queue.is_empty()
            || (!self.test_clock_mode && !self.timers.is_empty())
            || self.attn.interrupt_requested().is_some()
            || has_wall_deadline
            || sandbox_expired
            || has_external_interrupt
            || self.fuel == 0
    }

    /// Attempts to execute pure function/entry `code` via the compiled native
    /// core WebAssembly module.
    ///
    /// On `Some(result)`, `self.fuel` is reduced by the consumed fuel; caller
    /// must release `args` via `Heap::drop_values`.
    /// On `None`, `self.fuel`, `self.heap`, and `args` remain untouched so the Engine
    /// replays the call with its original unmodified inputs.
    #[expect(
        clippy::too_many_lines,
        reason = "checks guards, computes fuel/stack budgets, dispatches region, and handles outcomes"
    )]
    pub(super) fn try_run_native_region(
        &mut self,
        code: usize,
        args: &[RegVal],
        added_frames: usize,
    ) -> Option<RegVal> {
        if self.debug_blocks_native() || self.sandbox.abort.is_some() {
            return None;
        }
        let (meta, hook, entry_has_loop) = {
            let t2 = self.native.as_ref()?;
            let meta = t2.regions.entry_for(code)?;
            if (t2.hook != BailoutHook::None && t2.region_hook == RegionBailoutHook::None)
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
            (
                meta,
                t2.region_hook,
                !meta.integer_loop_candidates.is_empty(),
            )
        };
        if let RegionBailoutHook::ForceBeforeCall(kind) = hook {
            self.record_native_region_bailout(kind);
            return None;
        }
        if self.has_active_scheduler_or_zero_fuel() {
            self.record_native_region_bailout(RegionBailoutKind::Guard);
            return None;
        }
        let force_instantiate = hook != RegionBailoutHook::None;
        let handle = self
            .native
            .as_ref()?
            .regions
            .resolve_handle(force_instantiate, entry_has_loop)?;

        let mut region_fuel = self.fuel;
        if let SliceBudget::Active { remaining, .. } = self.slice_budget {
            region_fuel = region_fuel.min(remaining.max(COOP_REGION_MIN_FUEL));
        }
        if let Some(deadline) = &self.sandbox.wall_deadline {
            let rem_ms = deadline.remaining_ms();
            if rem_ms == 0 {
                self.record_native_region_bailout(RegionBailoutKind::Guard);
                return None;
            }
            let wall_cap = rem_ms
                .saturating_mul(NATIVE_REGION_WALL_FUEL_PER_MS)
                .min(NATIVE_REGION_WALL_MAX_FUEL);
            region_fuel = region_fuel.min(wall_cap);
        }
        if region_fuel == 0 {
            self.record_native_region_bailout(RegionBailoutKind::Guard);
            return None;
        }

        let stack_budget = self.sandbox.max_stack_depth.map_or(i32::MAX, |limit| {
            i32::try_from(limit.saturating_sub(self.frames.len().saturating_add(added_frames)))
                .unwrap_or(i32::MAX)
        });

        if let Some(t2) = self.native.as_mut() {
            t2.counters.region_calls += 1;
        }

        match execute_region_entry(
            handle,
            meta,
            self.heap,
            self.image,
            self.execution,
            &self.globals,
            args,
            region_fuel,
            stack_budget,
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
                    && let Some(t2) = self.native.as_mut()
                {
                    t2.heavy_boundary_regions.insert(code);
                }
                if region_fuel != u64::MAX {
                    let consumed = region_fuel.saturating_sub(remaining_fuel);
                    if self.fuel != u64::MAX {
                        self.fuel = self.fuel.saturating_sub(consumed);
                    }
                    if let SliceBudget::Active { remaining, .. } = &mut self.slice_budget {
                        *remaining = remaining.saturating_sub(consumed);
                    }
                }
                Some(result)
            }
            RegionRunOutcome::Bailout {
                kind,
                heavy_boundary,
            } => {
                if kind == RegionBailoutKind::Trap
                    && hook != RegionBailoutHook::ForceWasmTrap
                    && let Some(t2) = self.native.as_mut()
                {
                    t2.trapped_regions.insert(code);
                } else if kind == RegionBailoutKind::ArenaLimit
                    && hook != RegionBailoutHook::ForceArenaLimit
                    && let Some(t2) = self.native.as_mut()
                {
                    t2.arena_limited_regions.insert(code);
                } else if heavy_boundary
                    && hook == RegionBailoutHook::None
                    && let Some(t2) = self.native.as_mut()
                {
                    t2.heavy_boundary_regions.insert(code);
                }
                self.record_native_region_bailout(kind);
                None
            }
        }
    }
}
