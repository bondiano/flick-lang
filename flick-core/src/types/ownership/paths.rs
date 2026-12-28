//! A loan of a field of a view, `borrow_owned lo.inner (...)`. The field is
//! lent in place: nothing is taken out of the view. An exclusive one steps
//! the view's region, and the view stays frozen while its callback runs
//! (`FLICK-T119`): it is not named there, and its region is no step of the
//! callback.

use super::borrow::ActiveBorrow;
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::fields;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::ty::Type;

/// A view frozen while an exclusive loan of one of its fields lives.
#[derive(Debug, Clone)]
pub(in crate::types) struct FrozenView {
    pub local: usize,
    pub region: Type,
    /// Where the loan starts.
    pub origin: Span,
}

impl Checker<'_> {
    /// The local whose field path `receiver` is, as in `lo.inner`, and the
    /// range of the path.
    pub(super) fn lent_path(&self, receiver: &Node) -> Option<(usize, (u32, u32))> {
        let mut node = receiver;
        while node.kind == K::ParenExpr {
            node = node.nodes().next()?;
        }
        if node.kind != K::FieldExpr {
            return None;
        }
        let (root, steps) = fields::steps(node);
        if steps.iter().any(|step| fields::is_optional(step)) {
            return None;
        }
        Some((self.field_receiver_local(root?)?, node.range()))
    }

    /// A named receiver or a section parameter, including the implicit
    /// receiver of each field in `.{ a; b }`. Storage reads borrow either.
    pub(super) fn field_receiver_local(&self, receiver: &Node) -> Option<usize> {
        if matches!(receiver.kind, K::HoleExpr | K::PlaceholderExpr) {
            let key = receiver.range();
            return self
                .cx
                .hole_locals
                .iter()
                .rev()
                .find(|(range, _)| *range == key)
                .map(|&(_, local)| local);
        }
        self.direct_local_target(receiver)
    }

    /// Whether the field read at `span` is part of the path a loan lends.
    pub(in crate::types) fn reads_lent_path(&self, span: Span) -> bool {
        self.cx
            .ownership
            .lending_path
            .is_some_and(|(start, end)| start <= span.start && span.end <= end)
    }

    /// Steps the region of the view whose field an exclusive loan lends,
    /// and freezes the view until the callback returns.
    pub(super) fn freeze_path(&mut self, borrow: &ActiveBorrow) {
        let Some((local, _)) = borrow.path.filter(|_| borrow.exclusive) else {
            return;
        };
        let ty = self.cx.locals[local].ty.clone();
        let Some(region) = self.storage_shape(&ty).and_then(|s| s.region().cloned()) else {
            return;
        };
        // inside a shared loan's callback the loan itself is reported
        if self.cx.stage.storage.loan.is_none_or(|loan| loan.exclusive) {
            self.require_local(&region, borrow.origin);
        }
        self.cx.ownership.frozen.push(FrozenView {
            local,
            region,
            origin: borrow.origin,
        });
    }

    /// Ends the freeze `freeze_path` started.
    pub(super) fn thaw_path(&mut self, borrow: &ActiveBorrow) {
        let frozen = &mut self.cx.ownership.frozen;
        if frozen
            .last()
            .is_some_and(|view| view.origin == borrow.origin)
        {
            frozen.pop();
        }
    }

    /// Whether `region` is the region of a frozen view.
    pub(in crate::types) fn frozen_region(&self, region: &Type) -> bool {
        self.frozen_origin(region).is_some()
    }

    fn frozen_origin(&self, region: &Type) -> Option<Span> {
        let region = self.store.resolve(region);
        let frozen = &self.cx.ownership.frozen;
        let view = frozen
            .iter()
            .find(|view| self.store.resolve(&view.region) == region);
        view.map(|view| view.origin)
    }

    /// Reports a use of a frozen view (`FLICK-T119`).
    pub(in crate::types) fn frozen_use(&mut self, local: usize, span: Span) -> bool {
        let frozen = &self.cx.ownership.frozen;
        let Some(origin) = frozen
            .iter()
            .find(|view| view.local == local)
            .map(|view| view.origin)
        else {
            return false;
        };
        let name = self.display_local_name(local, span);
        let message = format!(
            "`{name}` is frozen while a field of it is lent to a callback: it cannot be used until the callback returns"
        );
        self.frozen_conflict(&message, span, origin);
        true
    }

    /// Reports a step on the region of a frozen view, through any view of
    /// that region (`FLICK-T119`).
    pub(in crate::types) fn frozen_step(&mut self, region: &Type, span: Span) -> bool {
        let Some(origin) = self.frozen_origin(region) else {
            return false;
        };
        // a frozen view named in the step is reported where it is named
        let named = self.diagnostics.iter().any(|d| {
            d.code == codes::T119
                && d.span
                    .is_some_and(|at| span.start <= at.start && at.end <= span.end)
        });
        if named {
            return true;
        }
        self.frozen_conflict(
            "this uses the storage of a view whose field is lent to a callback; the view is frozen until the callback returns",
            span,
            origin,
        );
        true
    }

    fn frozen_conflict(&mut self, message: &str, span: Span, origin: Span) {
        let diagnostic = Diagnostic::error(codes::T119, message, span)
            .with_related(origin, "the loan starts here");
        self.diagnostics.push(diagnostic);
    }
}
