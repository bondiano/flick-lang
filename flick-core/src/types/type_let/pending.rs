//! Calls written or instantiated where they wait: once their unknowns are
//! solved, one may reject its input, which is reported where it was written.

use std::mem;

use super::eval::{self, Stop};
use crate::diagnostics::{Code, Diagnostic, codes};
use crate::types::Checker;
use crate::types::ty::Type;

impl Checker<'_> {
    /// Prefer the underlying reduction error when comparing computed types:
    /// a domain error is `T096`, a limit or the budget `T100`; a call that
    /// waits is no error of its own.
    pub(in crate::types) fn index_mismatch(
        &self,
        left: &Type,
        right: &Type,
    ) -> Option<(Code, String)> {
        [left, right]
            .into_iter()
            .filter(|ty| self.is_type_computation(ty))
            .find_map(|ty| match self.checked_index_head(ty).err()? {
                Stop::Domain(why) => Some((codes::T096, why)),
                Stop::Limit(why) => Some((codes::T100, why)),
                Stop::Budget => Some((codes::T100, self.reduction_over_budget(ty))),
                Stop::Stuck => None,
            })
    }

    /// The message of a reduction of `ty` past its budget.
    pub(in crate::types) fn reduction_over_budget(&self, ty: &Type) -> String {
        format!(
            "reducing `{}` takes more than {} steps, or nests too deeply: compute less, or in a tail call",
            self.show(ty),
            eval::STEPS
        )
    }

    /// Reduces once more each call that waited where it was written or
    /// instantiated: one that rejects its input now is reported there.
    pub(in crate::types) fn check_pending_indices(&mut self) {
        let mut errors = Vec::new();
        for (ty, span) in mem::take(&mut self.indices.pending) {
            let found = match self.index_normal(&self.zonk(&ty)) {
                Err(Stop::Domain(why)) => (codes::T096, why),
                Err(Stop::Limit(why)) => (codes::T100, why),
                Err(Stop::Budget) => (codes::T100, self.reduction_over_budget(&ty)),
                _ => continue,
            };
            if !errors.contains(&(span, found.clone())) {
                errors.push((span, found));
            }
        }
        for (span, (code, message)) in errors {
            let known =
                |d: &Diagnostic| d.code == code && d.span == Some(span) && d.message == message;
            if !self.diagnostics.iter().any(known) {
                self.error(code, span, message);
            }
        }
    }
}
