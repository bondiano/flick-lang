//! Regions whose linear memory is the VM heap itself: they read objects in
//! place, so nothing is copied in or out.
//!
//! A region is compiled this way when no function it can reach writes memory or
//! allocates. Reference counts stay as they are during a call: the caller holds
//! the arguments, so everything reachable from them stays alive.

mod direct;
pub(super) mod emit;
mod module;
pub(crate) mod run;
pub(super) mod select;

/// Imports of a module over the heap, in the order of their indices.
const IMP_FIELD_SLOT: u32 = 0;
const IMP_CLOSURE_CODE: u32 = 1;
