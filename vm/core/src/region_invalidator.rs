//! Live hot-swap invalidation hook shared between `flick-vm-engine`'s
//! `NativeRegionCache` and `flick-vm::session`.

use flick_core::ir::memory::Name;

/// Hook notified whenever a live hot swap commits so prepared code caches and
/// compiled native regions invalidate affected bindings.
pub trait RegionInvalidator: Send {
    /// Invalidates any prepared or compiled region depending on `bindings`
    /// (containing every swapped binding and all of its transitive dependents).
    fn invalidate(&mut self, bindings: &[Name]);
}
