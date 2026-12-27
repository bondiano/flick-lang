//! Which entries of native code the Engine stops to enter.

#![cfg(feature = "wasm-region-emit")]

use crate::native::{RegionBailoutHook, RegionBailoutKind};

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

const FLAG_DISABLED_BACKOFF: u8 = 1 << 0;
const FLAG_DISABLED_TRAP: u8 = 1 << 1;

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
    flags: Vec<u8>,
    entries: Vec<RegionBackoffEntry>,
}

/// The other hooks end every call.
pub(super) const fn counts_for_backoff(hook: RegionBailoutHook) -> bool {
    matches!(
        hook,
        RegionBailoutHook::None | RegionBailoutHook::LimitFuel(_)
    )
}

impl RegionBackoffTable {
    #[inline]
    pub(super) fn is_disabled(&self, code: usize, hook: RegionBailoutHook) -> bool {
        let Some(&flags) = self.flags.get(code) else {
            return false;
        };
        if flags == 0 {
            return false;
        }
        (hook != RegionBailoutHook::ForceWasmTrap && (flags & FLAG_DISABLED_TRAP) != 0)
            || (counts_for_backoff(hook) && (flags & FLAG_DISABLED_BACKOFF) != 0)
    }

    fn ensure_slot(&mut self, code: usize) -> (&mut u8, &mut RegionBackoffEntry) {
        if code >= self.flags.len() {
            self.flags.resize(code + 1, 0);
            self.entries
                .resize_with(code + 1, RegionBackoffEntry::default);
        }
        (&mut self.flags[code], &mut self.entries[code])
    }

    pub(super) fn record_completed(
        &mut self,
        code: usize,
        fuel_consumed: u64,
        hook: RegionBailoutHook,
    ) {
        if !counts_for_backoff(hook) {
            return;
        }
        let (flags, entry) = self.ensure_slot(code);
        entry.calls += 1;
        entry.consecutive_bailouts = 0;
        entry.total_fuel = entry.total_fuel.saturating_add(fuel_consumed);
        if entry.calls >= MIN_CALLS_FOR_TINY_WORK
            && entry.total_fuel < entry.calls.saturating_mul(MIN_FUEL_PER_CALL)
        {
            *flags |= FLAG_DISABLED_BACKOFF;
        }
    }

    pub(super) fn record_bailout(
        &mut self,
        code: usize,
        kind: RegionBailoutKind,
        hook: RegionBailoutHook,
    ) {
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
