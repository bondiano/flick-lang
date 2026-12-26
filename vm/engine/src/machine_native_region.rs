//! native pure-region dispatch and zero-leak Engine bailout replay.

#![cfg(feature = "wasm-region-emit")]

use std::sync::atomic::Ordering;

use super::machine::{Machine, RegVal, SliceBudget};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use crate::native::region::heap::run::HeapRun;
use crate::native::region::runtime::{RegionRunOutcome, execute_region_entry};
use crate::native::{BailoutHook, RegionBailoutHook, RegionBailoutKind};
use flick_vm_core::sandbox::WallDeadline;

/// Consecutive native bailouts before a region entry is disabled for the run.
const CONSECUTIVE_BAILOUT_LIMIT: u32 = 3;

/// Minimum calls before evaluating a region entry's overall bailout rate (>= 50%).
const MIN_CALLS_FOR_BAILOUT_RATE: u64 = 8;

/// Minimum completed calls before evaluating work-to-boundary-copy ratio.
const MIN_CALLS_FOR_WORK_RATIO: u64 = 4;

/// Minimum average boundary nodes per call before applying the work-to-copy ratio check.
const MIN_AVG_BOUNDARY_FOR_RATIO: u64 = 32;

/// Minimum Wasm fuel units required per boundary node on medium/large boundaries.
const WORK_PER_BOUNDARY_NODE: u64 = 2;

/// Minimum calls before disabling a tiny non-loop region whose per-call work
/// does not amortize Wasm boundary-crossing overhead.
const MIN_CALLS_FOR_TINY_WORK: u64 = 12_288;

/// Minimum average Wasm fuel consumed per call to keep entering a high-frequency region.
const MIN_FUEL_PER_CALL: u64 = 48;

/// The same for a region over the heap, whose entry copies no arguments.
/// Reading a record pays for the entry from about 10 units of fuel.
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
const MIN_FUEL_PER_HEAP_CALL: u64 = 12;

const FLAG_DISABLED_BACKOFF: u8 = 1 << 0;
const FLAG_DISABLED_TRAP: u8 = 1 << 1;
const FLAG_DISABLED_ARENA: u8 = 1 << 2;
/// The entry still runs with an arena.
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
const FLAG_DISABLED_HEAP: u8 = 1 << 3;

#[derive(Debug, Clone, Default)]
struct RegionBackoffEntry {
    calls: u64,
    bailouts: u64,
    consecutive_bailouts: u32,
    total_fuel: u64,
    total_boundary_nodes: u64,
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    consecutive_heap_bailouts: u32,
}

/// Per-run adaptive backoff state for compiled pure-region entries.
#[derive(Debug, Default)]
pub(super) struct RegionBackoffTable {
    flags: Vec<u8>,
    entries: Vec<RegionBackoffEntry>,
}

impl RegionBackoffTable {
    #[inline]
    fn is_disabled(&self, code: usize, hook: RegionBailoutHook) -> bool {
        let Some(&flags) = self.flags.get(code) else {
            return false;
        };
        if flags == 0 {
            return false;
        }
        (hook != RegionBailoutHook::ForceWasmTrap && (flags & FLAG_DISABLED_TRAP) != 0)
            || (hook != RegionBailoutHook::ForceArenaLimit && (flags & FLAG_DISABLED_ARENA) != 0)
            || (hook == RegionBailoutHook::None && (flags & FLAG_DISABLED_BACKOFF) != 0)
    }

    fn ensure_slot(&mut self, code: usize) -> (&mut u8, &mut RegionBackoffEntry) {
        if code >= self.flags.len() {
            self.flags.resize(code + 1, 0);
            self.entries
                .resize_with(code + 1, RegionBackoffEntry::default);
        }
        (&mut self.flags[code], &mut self.entries[code])
    }

    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    fn skips_heap(&self, code: usize) -> bool {
        self.flags
            .get(code)
            .is_some_and(|flags| flags & FLAG_DISABLED_HEAP != 0)
    }

    /// Notes whether a call over the heap went through, and stops trying after
    /// several in a row that did not.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    fn record_over_heap(&mut self, code: usize, completed: bool) {
        let (flags, entry) = self.ensure_slot(code);
        if completed {
            entry.consecutive_heap_bailouts = 0;
            return;
        }
        entry.consecutive_heap_bailouts += 1;
        if entry.consecutive_heap_bailouts >= CONSECUTIVE_BAILOUT_LIMIT {
            *flags |= FLAG_DISABLED_HEAP;
        }
    }

    fn record_completed(
        &mut self,
        code: usize,
        fuel_consumed: u64,
        min_fuel: u64,
        boundary_nodes: usize,
        heavy_boundary: bool,
        hook: RegionBailoutHook,
    ) {
        if hook != RegionBailoutHook::None {
            return;
        }
        let (flags, entry) = self.ensure_slot(code);
        entry.calls += 1;
        entry.consecutive_bailouts = 0;
        entry.total_fuel = entry.total_fuel.saturating_add(fuel_consumed);
        entry.total_boundary_nodes = entry
            .total_boundary_nodes
            .saturating_add(u64::try_from(boundary_nodes).unwrap_or(u64::MAX));
        if heavy_boundary
            || (entry.calls >= MIN_CALLS_FOR_WORK_RATIO
                && entry.total_boundary_nodes
                    >= entry.calls.saturating_mul(MIN_AVG_BOUNDARY_FOR_RATIO)
                && entry.total_fuel
                    < entry
                        .total_boundary_nodes
                        .saturating_mul(WORK_PER_BOUNDARY_NODE))
            || (entry.calls >= MIN_CALLS_FOR_TINY_WORK
                && entry.total_fuel < entry.calls.saturating_mul(min_fuel))
        {
            *flags |= FLAG_DISABLED_BACKOFF;
        }
    }

    fn record_bailout(
        &mut self,
        code: usize,
        kind: RegionBailoutKind,
        heavy_boundary: bool,
        hook: RegionBailoutHook,
    ) {
        let (flags, entry) = self.ensure_slot(code);
        if kind == RegionBailoutKind::Trap && hook != RegionBailoutHook::ForceWasmTrap {
            *flags |= FLAG_DISABLED_TRAP;
        } else if kind == RegionBailoutKind::ArenaLimit
            && hook != RegionBailoutHook::ForceArenaLimit
        {
            *flags |= FLAG_DISABLED_ARENA;
        }
        if hook != RegionBailoutHook::None {
            return;
        }
        entry.calls += 1;
        entry.bailouts += 1;
        entry.consecutive_bailouts = entry.consecutive_bailouts.saturating_add(1);
        if heavy_boundary
            || entry.consecutive_bailouts >= CONSECUTIVE_BAILOUT_LIMIT
            || (entry.calls >= MIN_CALLS_FOR_BAILOUT_RATE
                && entry.bailouts.saturating_mul(2) >= entry.calls)
        {
            *flags |= FLAG_DISABLED_BACKOFF;
        }
    }
}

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
        let Some(t2) = self.native.as_ref() else {
            return false;
        };
        t2.regions.has_entry(code)
            && !t2.regions.is_compiling()
            && (t2.hook == BailoutHook::None || t2.region_hook != RegionBailoutHook::None)
            && !t2.region_backoff.is_disabled(code, t2.region_hook)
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
                || t2.region_backoff.is_disabled(code, t2.region_hook)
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

        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        let over_heap = (self.run_over_heap(code, args, region_fuel, stack_budget))
            .map(|outcome| (outcome, MIN_FUEL_PER_HEAP_CALL));
        #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
        let over_heap = None;
        let ((outcome, min_fuel), copies) = if let Some(run) = over_heap {
            (run, 0)
        } else {
            let (outcome, copies) = execute_region_entry(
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
            );
            ((outcome, MIN_FUEL_PER_CALL), copies)
        };
        if let Some(t2) = self.native.as_mut() {
            t2.counters.region_copies += copies;
        }
        match outcome {
            RegionRunOutcome::Completed {
                result,
                remaining_fuel,
                fuel_consumed,
                boundary_nodes,
                heavy_boundary,
            } => {
                if let Some(inst) = self.instrumentation.as_deref_mut() {
                    inst.metrics.native_region_entries += 1;
                }
                if let Some(t2) = self.native.as_mut() {
                    t2.region_backoff.record_completed(
                        code,
                        fuel_consumed,
                        min_fuel,
                        boundary_nodes,
                        heavy_boundary,
                        hook,
                    );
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
                if let Some(t2) = self.native.as_mut() {
                    t2.region_backoff
                        .record_bailout(code, kind, heavy_boundary, hook);
                }
                self.record_native_region_bailout(kind);
                None
            }
        }
    }
    /// Runs entry `code` over the heap itself. `None` when it has to run with an
    /// arena: it does not only read, or it met something that is not there.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    fn run_over_heap(
        &mut self,
        code: usize,
        args: &[RegVal],
        fuel: u64,
        stack_budget: i32,
    ) -> Option<RegionRunOutcome> {
        let t2 = self.native.as_mut()?;
        let regions = t2.regions.heap()?;
        let entry = regions.entry(code, args)?;
        // the hooks force the bailouts of an arena
        if t2.region_hook != RegionBailoutHook::None || t2.region_backoff.skips_heap(code) {
            return None;
        }
        // a region counts no fuel from `i64::MAX`, and the backoff needs the count
        let budget = i64::try_from(fuel).map_or(i64::MAX - 1, |fuel| fuel.min(i64::MAX - 1));
        let run = regions.run(
            entry,
            self.heap,
            self.execution,
            &mut self.globals,
            args,
            budget,
            stack_budget,
        );
        let bailout = |kind| {
            Some(RegionRunOutcome::Bailout {
                kind,
                heavy_boundary: false,
            })
        };
        match run {
            HeapRun::Completed(result, left) => {
                t2.region_backoff.record_over_heap(code, true);
                t2.counters.region_heap_calls += 1;
                let consumed = u64::try_from(budget - left).unwrap_or(0);
                Some(RegionRunOutcome::Completed {
                    result,
                    remaining_fuel: if fuel == u64::MAX {
                        fuel
                    } else {
                        fuel - consumed
                    },
                    fuel_consumed: consumed,
                    boundary_nodes: 0,
                    heavy_boundary: false,
                })
            }
            // more memory does not help a region that ran out of fuel
            HeapRun::Bailout(left) if left <= 0 => bailout(RegionBailoutKind::Guard),
            HeapRun::Trap => bailout(RegionBailoutKind::Trap),
            HeapRun::Bailout(_) | HeapRun::Unavailable => {
                t2.region_backoff.record_over_heap(code, false);
                None
            }
        }
    }
}
