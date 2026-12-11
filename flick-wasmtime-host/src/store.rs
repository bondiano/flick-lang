//! Store fuel, transfer-budget, and epoch preparation helpers.

use wasmtime::{Store, UpdateDeadline};

/// Configures instruction fuel on `store`.
pub fn prepare_fuel<T>(store: &mut Store<T>, fuel: u64) -> wasmtime::Result<()> {
    store.set_fuel(fuel)
}

/// Configures `store`'s epoch deadline callback to continue executing until a
/// [`crate::Cancellation`] attaches to it.
pub fn prepare_epoch<T>(store: &mut Store<T>) {
    store.epoch_deadline_callback(|_| Ok(UpdateDeadline::Continue(1)));
    store.set_epoch_deadline(1);
}

/// Configures instruction fuel, component-lifting transfer fuel (`output`),
/// and default epoch deadline continuation on `store`.
///
/// The transfer budget is separate from instruction fuel and is checked
/// while lifting guest data, before allocating the complete Rust result.
#[cfg(feature = "component-model")]
pub fn prepare<T>(store: &mut Store<T>, fuel: u64, output: usize) -> wasmtime::Result<()> {
    prepare_fuel(store, fuel)?;
    store.set_hostcall_fuel(output);
    prepare_epoch(store);
    Ok(())
}
