//! Caller-supplied fuel and allocation accounting hooks shared across all VM tiers.

use crate::heap::{Error, Heap};

/// Fuel and allocation accounting hook supplied by any VM tier calling into
/// the VM primitive library or heap shape transitions.
pub trait Accounting {
    /// Charges `work` units of execution fuel before performing metered work.
    /// Exhaustion must return [`Error::OutOfFuel`] without over-consuming.
    fn charge_fuel(&mut self, work: usize) -> Result<(), Error>;

    /// Notified after a primitive call when the [`Heap`] observed new
    /// allocations or frees during that call.
    fn record_allocation_delta(&mut self, _allocations: usize, _frees: usize) {}
}

/// Short alias for trait-object fuel accounting inside VM crates.
pub type Fuel<'a> = &'a mut dyn Accounting;

/// Charges `amount` units of fuel through the caller's [`Accounting`] hook.
pub fn charge(hooks: Fuel<'_>, amount: usize) -> Result<(), Error> {
    hooks.charge_fuel(amount)
}

/// Runs `f` while reporting any [`Heap`] allocation/free deltas to `hooks`.
pub fn with_alloc_accounting<R>(
    heap: &mut Heap,
    hooks: Fuel<'_>,
    f: impl FnOnce(&mut Heap, Fuel<'_>) -> Result<R, Error>,
) -> Result<R, Error> {
    let before = heap.stats();
    let result = f(heap, hooks);
    let after = heap.stats();
    let alloc_delta = after.allocations.saturating_sub(before.allocations);
    let free_delta = after.frees.saturating_sub(before.frees);
    if alloc_delta > 0 || free_delta > 0 {
        hooks.record_allocation_delta(alloc_delta, free_delta);
    }
    result
}

/// Exact `u64` fuel counter adapter used by Reference and Engine executors.
pub struct FuelCounter<'a>(pub &'a mut u64);

impl Accounting for FuelCounter<'_> {
    fn charge_fuel(&mut self, work: usize) -> Result<(), Error> {
        let amount = u64::try_from(work).map_err(|_| Error::OutOfFuel)?;
        *self.0 = self.0.checked_sub(amount).ok_or(Error::OutOfFuel)?;
        Ok(())
    }
}

/// Unmetered accounting adapter for standalone `execute(Function)` and
/// unfueled unit probes.
pub struct Unmetered;

impl Accounting for Unmetered {
    fn charge_fuel(&mut self, _work: usize) -> Result<(), Error> {
        Ok(())
    }
}

/// Diagnostic accounting adapter that records cumulative fuel charged and
/// heap allocation/free deltas while delegating to a `u64` fuel counter.
pub struct CountingHooks<'a> {
    fuel: &'a mut u64,
    pub fuel_charged: u64,
    pub allocations_observed: usize,
    pub frees_observed: usize,
}

impl<'a> CountingHooks<'a> {
    pub fn new(fuel: &'a mut u64) -> Self {
        Self {
            fuel,
            fuel_charged: 0,
            allocations_observed: 0,
            frees_observed: 0,
        }
    }
}

impl Accounting for CountingHooks<'_> {
    fn charge_fuel(&mut self, work: usize) -> Result<(), Error> {
        let amount = u64::try_from(work).map_err(|_| Error::OutOfFuel)?;
        *self.fuel = self.fuel.checked_sub(amount).ok_or(Error::OutOfFuel)?;
        self.fuel_charged = self.fuel_charged.saturating_add(amount);
        Ok(())
    }

    fn record_allocation_delta(&mut self, allocations: usize, frees: usize) {
        self.allocations_observed += allocations;
        self.frees_observed += frees;
    }
}
