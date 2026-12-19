//! `p as name` pattern binding and ownership rules (`#2280`).

use super::{Checker, Pat};
use crate::syntax::cst::Node;
use crate::types::ownership::{DiscardReason, MoveErrorReason, OwnershipCheck};
use crate::types::ty::Type;

impl Checker<'_> {
    /// Binds `inner` against `ty` (preserving any GADT refinements), suppresses
    /// discard checks for wildcards/omitted record fields whose value stays owned
    /// by `alias`, checks `Dup` on any inner binders that coexist with `alias`,
    /// and binds `alias` to `ty`.
    pub(super) fn as_pattern(&mut self, children: &[&Node], ty: &Type) -> Pat {
        let Some(&inner) = children.first() else {
            return Pat::Wild;
        };
        let locals_mark = self.cx.locals.len();
        let checks_mark = self.cx.ownership.checks.len();
        let pat = self.bind_pattern(inner, ty);
        let Some(&alias) = children.get(1) else {
            return pat;
        };
        self.suppress_as_pattern_discards(checks_mark);
        let alias_span = self.span(alias);
        let inner_end = self.cx.locals.len();
        for i in locals_mark..inner_end {
            let first = self
                .local_binding_span(i)
                .unwrap_or_else(|| self.span(inner));
            self.record_use_after_move(i, first, alias_span, MoveErrorReason::AsPatternAlias);
        }
        let _ = self.bind_pattern(alias, ty);
        pat
    }

    pub(in crate::types) fn suppress_as_pattern_discards(&mut self, checks_mark: usize) {
        let mut idx = checks_mark;
        while idx < self.cx.ownership.checks.len() {
            if matches!(
                self.cx.ownership.checks[idx],
                OwnershipCheck::UnconsumedLinear {
                    reason: DiscardReason::WildcardPattern | DiscardReason::OmittedRecordFields,
                    ..
                }
            ) {
                self.cx.ownership.checks.remove(idx);
            } else {
                idx += 1;
            }
        }
    }
}
