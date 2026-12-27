//! Calls of native regions, and what the Engine does with one that ends early.

#![cfg(feature = "wasm-region-emit")]

use std::mem;
use std::sync::atomic::Ordering;

use flick_vm_core::Error;
use flick_vm_core::sandbox::WallDeadline;
use flick_vm_kernel::scheduler::SchedulerHost;
use flick_vm_kernel::value::KernelValue;

use super::machine::{End, Frame, Machine, RegVal, SliceBudget};
use super::machine_native::NativeRuntime;
use super::machine_state::LoopState;
use crate::native::region::heap::exits::LeftFrame;
use crate::native::region::heap::run::{Call, HeapRun};
use crate::native::region::layout::{HOOK_FORCE_GUARD, HOOK_FORCE_TRAP};
use crate::native::{BailoutHook, RegionBailoutHook, RegionBailoutKind};

/// Consecutive native bailouts before a region entry is disabled for the run.
const CONSECUTIVE_BAILOUT_LIMIT: u32 = 3;

/// Minimum calls before evaluating a region entry's overall bailout rate (>= 50%).
const MIN_CALLS_FOR_BAILOUT_RATE: u64 = 8;

/// Minimum calls before disabling a tiny non-loop region whose per-call work
/// does not amortize Wasm boundary-crossing overhead.
const MIN_CALLS_FOR_TINY_WORK: u64 = 12_288;

/// Minimum average Wasm fuel consumed per call to keep entering a high-frequency
/// region. Reading a record pays for the entry from about 10 units of fuel.
const MIN_FUEL_PER_CALL: u64 = 12;

/// The same two while units grow. What calls a small function is compiled once the
/// interpreter has run that function often, and then nothing has to enter it.
const MIN_CALLS_WHILE_GROWING: u64 = 64;
const MIN_FUEL_WHILE_GROWING: u64 = 48;

const FLAG_DISABLED_BACKOFF: u8 = 1 << 0;
const FLAG_DISABLED_TRAP: u8 = 1 << 1;
/// Its calls did too little to pay for entering it.
const FLAG_TINY: u8 = 1 << 2;

#[derive(Debug, Clone, Default)]
struct RegionBackoffEntry {
    calls: u64,
    bailouts: u64,
    consecutive_bailouts: u32,
    total_fuel: u64,
}

/// Per-run adaptive backoff state for compiled pure-region entries.
#[derive(Debug, Default)]
pub(super) struct RegionBackoffTable {
    is_growing: bool,
    flags: Vec<u8>,
    entries: Vec<RegionBackoffEntry>,
}

/// The other hooks end every call.
const fn counts_for_backoff(hook: RegionBailoutHook) -> bool {
    matches!(
        hook,
        RegionBailoutHook::None | RegionBailoutHook::LimitFuel(_)
    )
}

impl RegionBackoffTable {
    pub(super) fn new(is_growing: bool) -> Self {
        Self {
            is_growing,
            ..Self::default()
        }
    }

    /// Forgets all but the calls that are not worth it, as another unit can be left
    /// at other places.
    pub(super) fn start_again(&mut self) {
        for (flags, entry) in self.flags.iter_mut().zip(&mut self.entries) {
            *flags &= FLAG_TINY;
            *entry = RegionBackoffEntry::default();
        }
    }

    #[inline]
    fn is_disabled(&self, code: usize, hook: RegionBailoutHook) -> bool {
        let Some(&flags) = self.flags.get(code) else {
            return false;
        };
        if flags == 0 {
            return false;
        }
        (hook != RegionBailoutHook::ForceWasmTrap && (flags & FLAG_DISABLED_TRAP) != 0)
            || (counts_for_backoff(hook) && (flags & (FLAG_DISABLED_BACKOFF | FLAG_TINY)) != 0)
    }

    fn ensure_slot(&mut self, code: usize) -> (&mut u8, &mut RegionBackoffEntry) {
        if code >= self.flags.len() {
            self.flags.resize(code + 1, 0);
            self.entries
                .resize_with(code + 1, RegionBackoffEntry::default);
        }
        (&mut self.flags[code], &mut self.entries[code])
    }

    fn record_completed(&mut self, code: usize, fuel_consumed: u64, hook: RegionBailoutHook) {
        if !counts_for_backoff(hook) {
            return;
        }
        let (min_calls, min_fuel) = if self.is_growing {
            (MIN_CALLS_WHILE_GROWING, MIN_FUEL_WHILE_GROWING)
        } else {
            (MIN_CALLS_FOR_TINY_WORK, MIN_FUEL_PER_CALL)
        };
        let (flags, entry) = self.ensure_slot(code);
        entry.calls += 1;
        entry.consecutive_bailouts = 0;
        entry.total_fuel = entry.total_fuel.saturating_add(fuel_consumed);
        if entry.calls >= min_calls && entry.total_fuel < entry.calls.saturating_mul(min_fuel) {
            *flags |= FLAG_TINY;
        }
    }

    fn record_bailout(&mut self, code: usize, kind: RegionBailoutKind, hook: RegionBailoutHook) {
        let (flags, entry) = self.ensure_slot(code);
        if kind == RegionBailoutKind::Trap && hook != RegionBailoutHook::ForceWasmTrap {
            *flags |= FLAG_DISABLED_TRAP;
        }
        if !counts_for_backoff(hook) {
            return;
        }
        entry.calls += 1;
        entry.bailouts += 1;
        entry.consecutive_bailouts = entry.consecutive_bailouts.saturating_add(1);
        if entry.consecutive_bailouts >= CONSECUTIVE_BAILOUT_LIMIT
            || (entry.calls >= MIN_CALLS_FOR_BAILOUT_RATE
                && entry.bailouts.saturating_mul(2) >= entry.calls)
        {
            *flags |= FLAG_DISABLED_BACKOFF;
        }
    }
}

/// Maximum fuel granted to one pure-region Wasm invocation while a wall-clock
/// deadline is active or another fiber waits (~5-20 ms in native/browser Wasm), so
/// that deadlines, timers and other fibers are not kept waiting for long.
const NATIVE_REGION_WALL_MAX_FUEL: u64 = 2_000_000;

/// Fuel allowance per remaining wall-clock millisecond so tight deadlines
/// (e.g. 1-50 ms tests) bail out promptly before overshooting.
const NATIVE_REGION_WALL_FUEL_PER_MS: u64 = 20_000;

/// The fuel of one call while other fibers are ready or wait for a timer, some
/// tens of microseconds. Each of them can wait that long for every busy fiber.
const NATIVE_REGION_SHARED_FUEL: u64 = 20_000;

/// Minimum fuel slice granted to a pure-region call during cooperative stepping
/// (still strictly bounded by `self.fuel` and any wall-clock cap) so whole pure
/// entries such as the MTL planner finish in one Wasm call instead of thrashing
/// across small cooperative slices.
const COOP_REGION_MIN_FUEL: u64 = 2_000_000;

/// The fuel from which on a call was worth it, even if the interpreter had to
/// finish it. Making its frames costs about as much.
const MIN_FUEL_BEFORE_LEAVING: u64 = 1_000;

/// How a call of a region ended.
pub(super) enum RegionResult {
    Returned(RegVal),
    /// The error it raised.
    Raised(RegVal),
    /// What the interpreter goes on with.
    Left(Vec<LeftFrame>),
}

impl NativeRuntime<'_> {
    #[inline]
    fn take_newest(&mut self) {
        let version = self.regions.version();
        if version != self.version {
            self.version = version;
            self.unit = self.regions.newest();
            // what left the old one can be native in this one
            self.region_backoff.start_again();
        }
    }
}

impl Machine<'_, '_> {
    #[inline]
    pub(super) fn has_native_region(&mut self, code: usize) -> bool {
        let Some(native) = self.native.as_mut() else {
            return false;
        };
        native.take_newest();
        let is_native = (native.unit.as_ref()).is_some_and(|unit| unit.has_entry(code))
            && (native.hook == BailoutHook::None || native.region_hook != RegionBailoutHook::None)
            && !native.region_backoff.is_disabled(code, native.region_hook);
        if !is_native {
            self.count_call(code);
        }
        is_native
    }

    /// Counts a call of `code` that the interpreter runs. The last frame is that of
    /// the caller.
    #[inline]
    pub(super) fn count_call(&self, code: usize) {
        if let Some(native) = &self.native
            && native.regions.count_call(code)
        {
            let callers = self.frames.iter().rev().map(|frame| frame.code);
            native.regions.compile_next(code, callers);
        }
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
        // with a virtual clock, what others do next must not depend on when the
        // native code was ready
        (self.others_wait() && (!self.s_uses_live_clock() || self.is_first_turn()))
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
    /// must go on with `finish_native_region`.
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
    ) -> Option<RegionResult> {
        if self.debug_blocks_native() || self.sandbox.abort.is_some() {
            return None;
        }
        let (entry, hook) = {
            let t2 = self.native.as_ref()?;
            let (entry, meta) = t2.unit.as_ref()?.entry_for(code)?;
            if (t2.hook != BailoutHook::None && t2.region_hook == RegionBailoutHook::None)
                || t2.region_backoff.is_disabled(code, t2.region_hook)
                || meta
                    .integer_loop_candidates
                    .iter()
                    .any(|&loop_code| t2.loops.get(loop_code).is_some())
            {
                return None;
            }
            (entry, t2.region_hook)
        };
        if let RegionBailoutHook::ForceBeforeCall(kind) = hook {
            self.record_native_region_bailout(kind);
            return None;
        }
        if self.has_active_scheduler_or_zero_fuel() {
            self.record_native_region_bailout(RegionBailoutKind::Guard);
            return None;
        }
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
        if self.others_wait() {
            region_fuel = region_fuel.min(NATIVE_REGION_SHARED_FUEL);
        } else if !self.parked_fibers.is_empty() {
            region_fuel = region_fuel.min(NATIVE_REGION_WALL_MAX_FUEL);
        }
        if let RegionBailoutHook::LimitFuel(most) = hook {
            region_fuel = region_fuel.min(most);
        }
        if region_fuel == 0 {
            self.record_native_region_bailout(RegionBailoutKind::Guard);
            return None;
        }

        let stack_budget = self.sandbox.max_stack_depth.map_or(i32::MAX, |limit| {
            i32::try_from(limit.saturating_sub(self.frames.len().saturating_add(added_frames)))
                .unwrap_or(i32::MAX)
        });

        let native = self.native.as_mut()?;
        native.counters.region_calls += 1;
        let regions = native.unit.as_ref()?.regions();

        // a region counts no fuel from `i64::MAX`, and the backoff needs the count
        let fuel = i64::try_from(region_fuel).map_or(i64::MAX - 1, |fuel| fuel.min(i64::MAX - 1));
        let mut call = Call {
            execution: self.execution,
            globals: &mut self.globals,
            refs: &mut self.cells,
            args,
            fuel,
            stack_budget,
            hook_flags: match hook {
                RegionBailoutHook::ForceWasmTrap => HOOK_FORCE_TRAP,
                RegionBailoutHook::ForceWasmGuard => HOOK_FORCE_GUARD,
                _ => 0,
            },
        };
        let (result, left) = match regions.run(entry, self.heap, &mut call) {
            HeapRun::Completed(result, left) => (RegionResult::Returned(result), left),
            HeapRun::Raised(error, left) => (RegionResult::Raised(error), left),
            HeapRun::Left(frames, left) => (RegionResult::Left(frames), left),
            failed => {
                let kind = if matches!(failed, HeapRun::Trap) {
                    RegionBailoutKind::Trap
                } else {
                    RegionBailoutKind::Guard
                };
                if let Some(t2) = self.native.as_mut() {
                    t2.region_backoff.record_bailout(code, kind, hook);
                }
                self.record_native_region_bailout(kind);
                return None;
            }
        };
        let consumed = u64::try_from(fuel - left).unwrap_or(0);
        if let Some(inst) = self.instrumentation.as_deref_mut() {
            inst.metrics.native_region_entries += 1;
        }
        if self.s_uses_live_clock() && !self.is_first_turn() {
            // the others get their turn, as after so many steps
            let steps = u32::try_from(consumed).unwrap_or(u32::MAX);
            self.quantum = self.quantum.saturating_sub(steps);
        }
        let is_left = matches!(result, RegionResult::Left(_));
        if let Some(t2) = self.native.as_mut() {
            if is_left && consumed < MIN_FUEL_BEFORE_LEAVING {
                (t2.region_backoff).record_bailout(code, RegionBailoutKind::Left, hook);
            } else {
                t2.region_backoff.record_completed(code, consumed, hook);
            }
            t2.counters.region_completed += u64::from(!is_left);
        }
        if is_left {
            self.record_native_region_bailout(RegionBailoutKind::Left);
        }
        if self.fuel != u64::MAX {
            self.fuel = self.fuel.saturating_sub(consumed);
        }
        if region_fuel != u64::MAX
            && let SliceBudget::Active { remaining, .. } = &mut self.slice_budget
        {
            *remaining = remaining.saturating_sub(consumed);
        }
        Some(result)
    }

    /// Whether another fiber is ready or waits for a timer.
    fn others_wait(&self) -> bool {
        !self.run_queue.is_empty() || (!self.test_clock_mode && !self.timers.is_empty())
    }

    /// Whether an interruption still waits for the first steps of the fiber, which
    /// native code does not count.
    fn is_first_turn(&self) -> bool {
        let fiber = self.fiber_table.get(&self.active_fiber);
        fiber.is_some_and(|fiber| fiber.first_turn.is_some())
    }

    /// Runs the loop of `state` natively from its next turn on, until it ends or
    /// had its share of the fuel. `None` when the interpreter has to run the turn
    /// after that.
    pub(super) fn try_run_native_turns(
        &mut self,
        state: &LoopState,
    ) -> Result<Option<RegionResult>, Error> {
        let Some(native) = self.native.as_mut() else {
            return Ok(None);
        };
        native.take_newest();
        let entry = (native.unit.as_ref()).and_then(|unit| unit.loop_entry(state.code, state.id));
        let Some(code) = entry else {
            self.count_call(state.code);
            return Ok(None);
        };
        let can_enter = self.pending_handler.is_none() && !self.is_first_turn();
        if !can_enter || !self.has_native_region(code) {
            return Ok(None);
        }
        let Some(result) = self.try_run_native_region(code, &state.args, 1) else {
            return Ok(None);
        };
        let is_between_turns = match &result {
            RegionResult::Returned(value) => value.is_uninit(),
            RegionResult::Raised(_) => false,
            RegionResult::Left(frames) => frames.is_empty(),
        };
        if !is_between_turns {
            return Ok(Some(result));
        }
        self.collect_refs()?;
        // the next step looks for interruptions, timers and answers of the host
        self.quantum = 0;
        Ok(None)
    }

    /// Goes on after a region that had `args`: with `end`, or with that of the
    /// frame when the region took its place.
    pub(super) fn finish_native_region(
        &mut self,
        result: RegionResult,
        args: Vec<RegVal>,
        end: Option<End>,
    ) -> Result<(), Error> {
        let mut roots = Vec::new();
        for arg in args {
            KernelValue::push_roots(arg, &mut roots);
        }
        self.heap.drop_values(roots)?;
        // the region can have made some
        self.collect_refs()?;
        match (result, end) {
            (RegionResult::Returned(value), Some(end)) => {
                self.pending = Some(value);
                self.deliver_end(end)
            }
            (RegionResult::Returned(value), None) => self.return_reg(value),
            (RegionResult::Left(frames), end) => {
                self.push_left(frames, end);
                Ok(())
            }
            (RegionResult::Raised(error), end) => {
                self.scratch.push(error);
                self.raise_ordinary()?;
                end.map_or(Ok(()), |end| self.fail_end(end))
            }
        }
    }

    /// Puts the functions a region was in on the stack. The first one gets `end`,
    /// or else the place of the running frame.
    pub(super) fn push_left(&mut self, frames: Vec<LeftFrame>, end: Option<End>) {
        let mut end = end.or_else(|| {
            let frame = self.frames.pop()?;
            self.registers.truncate(frame.base);
            Some(frame.end)
        });
        for left in frames {
            if left.pc == 0 {
                self.count_call(left.code);
            }
            let function = &self.image.functions[left.code];
            let base = self.registers.len();
            if let Some(need) = function.reserve {
                self.reserve_stack(need, self.frames.len(), base);
            }
            self.registers
                .resize_with(base + function.slots, || RegVal::UNINIT);
            for (slot, value) in left.slots {
                self.registers[base + slot] = value;
            }
            let end = mem::replace(&mut end, left.next).expect("a function that waits");
            let mut frame = Frame::new(left.code, base, self.current_evidence, end);
            frame.pc = left.pc;
            for var in left.vars {
                frame.push_var(var);
            }
            for iterator in left.iterators {
                frame.push_iterator(iterator);
            }
            self.frames.push(frame);
        }
    }
}
