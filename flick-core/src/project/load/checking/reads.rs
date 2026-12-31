//! Which modules take of others only the values that their texts name.

#[cfg(test)]
use std::sync::atomic::Ordering;

use super::{Checking, Loaded};
use crate::types::named::takes_modules;

impl Checking<'_> {
    #[cfg(test)]
    pub(super) fn stop_at(&self, loaded: &Loaded) {
        let at = self.cache.and_then(|cache| cache.stops_at.as_ref());
        if at == Some(&loaded.path) {
            let stop = self.stop.expect("a run that can stop");
            stop.store(true, Ordering::Relaxed);
        }
    }

    /// Whether the check of `loaded` finds the values of other modules by
    /// names of its text alone.
    pub(super) fn takes_by_name(&self, loaded: &Loaded) -> bool {
        loaded.virtual_of.is_none()
            && loaded.scope_of.is_none()
            && loaded.member_of.is_none()
            && loaded.syntax.applications.is_empty()
            && loaded.syntax.inline_imports.is_empty()
            && !loaded.has_proofs()
            && !loaded.has_laws()
            && !self.proves_contracts(loaded)
            && !takes_modules(&loaded.parse.tree)
            && !(loaded.expansion.as_ref()).is_some_and(|expansion| takes_modules(&expansion.tree))
    }
}
