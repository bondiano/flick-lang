//! The region of a callback loan: its view stays inside the callback
//! (`FLICK-T118`), and a loan started inside another's callback steps or
//! reads the views around it.

use super::MoveState;
use super::borrow::ActiveBorrow;
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::effects::Stage;
use crate::types::local_storage::Loan;
use crate::types::ty::Type;
use crate::types::unify::Mismatch;

impl Checker<'_> {
    /// Marks the body stage of a loan's callback. Started right inside
    /// another loan's callback, not in a `mut` block of it, an exclusive
    /// loan's callback also steps every region that one steps, and a shared
    /// loan's callback reads every region that one steps or reads.
    pub(in crate::types) fn loan_stage(&mut self, lambda: &Node, stage: &mut Stage) {
        let Some((range, exclusive, origin)) = self.cx.regions.pending_loan else {
            return;
        };
        if range != lambda.range() {
            return;
        }
        self.cx.regions.pending_loan = None;
        let blocks = self.cx.regions.open_storage.len();
        let around = &self.cx.stage.storage;
        if around.loan.is_some_and(|loan| loan.blocks == blocks) {
            // a frozen view's region is no step of the callbacks inside its loan
            let open = |regions: &[Type]| -> Vec<Type> {
                let open = regions.iter().filter(|region| !self.frozen_region(region));
                open.cloned().collect()
            };
            if exclusive {
                // the innermost region stays last
                let mut bound = open(&around.bound);
                bound.append(&mut stage.storage.bound);
                stage.storage.bound = bound;
            } else {
                stage.storage.reads = open(&[around.bound.as_slice(), &around.reads].concat());
            }
        }
        stage.storage.loan = Some(Loan {
            exclusive,
            origin,
            blocks,
        });
    }

    /// A loan started inside the callback of another. An exclusive loan's
    /// callback runs it as a local step, unless a `mut` block of its own is
    /// open; a shared loan's pure callback cannot start an exclusive loan
    /// (`FLICK-T119`). `false` outside any callback.
    pub(in crate::types) fn nested_loan(&mut self, borrow: &ActiveBorrow) -> bool {
        let blocks = self.cx.regions.open_storage.len();
        match self.cx.stage.storage.loan {
            Some(Loan {
                exclusive: false,
                origin,
                ..
            }) if borrow.exclusive => {
                // a re-lent owner is reported where it is named
                if !matches!(borrow.prev_state, Some(MoveState::Borrowed { .. })) {
                    self.shared_conflict(
                        "an exclusive loan cannot start inside the callback of a shared loan, which is pure",
                        borrow.origin,
                        origin,
                    );
                }
                true
            }
            Some(loan) if loan.exclusive && loan.blocks == blocks => {
                self.cx.runtime = true;
                true
            }
            _ => false,
        }
    }

    /// Whether a mutable field of the view in `region` is read in a shared
    /// loan's callback, whose views around it allow reads.
    pub(in crate::types) fn shared_read(&mut self, region: Option<&Type>) -> bool {
        let Some(region) = region.filter(|region| self.readable(region)) else {
            return false;
        };
        self.observe_storage(region);
        true
    }

    /// Reports a write to the storage of a view around a shared loan's
    /// callback, which only reads them (`FLICK-T119`).
    pub(in crate::types) fn shared_write(&mut self, region: &Type, span: Span) -> bool {
        let Some(loan) = self.cx.stage.storage.loan.filter(|_| self.readable(region)) else {
            return false;
        };
        self.shared_conflict(
            "the callback of a shared loan may read the views around it, but not change them",
            span,
            loan.origin,
        );
        true
    }

    fn readable(&self, region: &Type) -> bool {
        let region = self.store.resolve(region);
        self.cx
            .stage
            .storage
            .reads
            .iter()
            .any(|read| self.store.resolve(read) == region)
    }

    fn shared_conflict(&mut self, message: &str, span: Span, origin: Span) {
        let diagnostic = Diagnostic::error(codes::T119, message, span)
            .with_related(origin, "the loan starts here");
        self.diagnostics.push(diagnostic);
    }

    /// Opens the region `skolem` of the loan named `name` as private storage,
    /// so a closure or a value that reaches the view keeps it in its type.
    pub(in crate::types) fn open_loan(&mut self, skolem: u32, name: &str) {
        if let Some(&(_, at, _)) = self.cx.ownership.loans.iter().find(|(n, ..)| n == name) {
            self.cx.regions.storage_blocks.push((skolem, at));
        }
    }

    /// The result of a loan call. The callback's value must not hold the
    /// loan's region (`FLICK-T118`); the call's result then holds nothing of
    /// it, whatever the callback needed live while it ran.
    pub(in crate::types) fn loan_result(
        &mut self,
        borrow: &ActiveBorrow,
        callback: &Node,
        result: Type,
    ) -> Type {
        let name = format!("borrow@{}", borrow.call_range.0);
        let region = self.typing.borrow_regions.iter().find(|(_, n)| **n == name);
        let Some((&region, _)) = region else {
            return result;
        };
        let loan = Type::Skolem(region);
        if let Some(body) = callback_body(callback)
            && let Some(held) = self.cx.regions.storage_values.get(&body.range())
            && held
                .entries
                .iter()
                .any(|(_, atom)| self.store.resolve(atom) == loan)
        {
            let span = self.span(last_value(body));
            self.loan_escape(region, "the callback's result holds its view", span);
        }
        let Type::Bounded { ty, captures } = result else {
            return result;
        };
        let Type::Row(mut row) = *captures else {
            return Type::Bounded { ty, captures };
        };
        row.entries
            .retain(|(_, atom)| self.store.resolve(atom) != loan);
        if row.entries.is_empty() && row.tail.is_none() {
            return *ty;
        }
        Type::Bounded {
            ty,
            captures: Box::new(Type::Row(row)),
        }
    }

    /// Reports a value that would take a callback loan's region out of its
    /// callback (`FLICK-T118`, or `FLICK-T134` for a lease's slot); `false`
    /// when `skolem` is no loan's region.
    pub(in crate::types) fn loan_escape(&mut self, skolem: u32, head: &str, span: Span) -> bool {
        let Some(name) = self.typing.borrow_regions.get(&skolem) else {
            return false;
        };
        let origin = self.cx.ownership.loans.iter().find(|(n, ..)| n == name);
        // the value is reported once, where the unifier or a closure saw it first
        if self
            .diagnostics
            .iter()
            .any(|d| (d.code == codes::T118 || d.code == codes::T134) && d.span == Some(span))
        {
            return true;
        }
        let (code, lent) = if origin.is_some_and(|&(.., lease)| lease) {
            (codes::T134, "the slot of a lease")
        } else {
            (codes::T118, "the view of a borrowed `Owned` record")
        };
        let mut diagnostic = Diagnostic::error(
            code,
            format!("{head}: {lent} cannot outlive the callback it is lent to"),
            span,
        );
        if let Some(&(_, at, _)) = origin {
            diagnostic = diagnostic.with_related(at, "the loan starts here");
        }
        self.diagnostics.push(diagnostic);
        true
    }

    /// Reports a closure that takes a loan's region along into a type that
    /// was still unknown where the closure was written (`FLICK-T118`).
    pub(in crate::types) fn closure_loan_escape(
        &mut self,
        mismatch: &Mismatch,
        span: Span,
    ) -> bool {
        let mut reason = mismatch;
        while let Mismatch::Observed { reason: inner, .. } = reason {
            reason = inner;
        }
        match reason {
            Mismatch::Escape(skolem) => {
                self.loan_escape(*skolem, "this closure holds the view", span)
            }
            _ => false,
        }
    }
}

/// The lambda or section written as a callback argument, inside any
/// parentheses.
pub(super) fn callback_lambda(callback: &Node) -> Option<&Node> {
    let mut node = callback;
    while node.kind == K::ParenExpr {
        node = node.nodes().next()?;
    }
    matches!(node.kind, K::FunExpr | K::SectionExpr | K::ProjectionExpr).then_some(node)
}

/// The body of a lambda written as a callback argument.
fn callback_body(callback: &Node) -> Option<&Node> {
    callback_lambda(callback)?
        .nodes()
        .find(|n| n.kind == K::Block)
}

/// The expression whose value a block gives.
fn last_value(block: &Node) -> &Node {
    let mut node = block;
    while node.kind == K::Block
        && let Some(last) = node.nodes().last()
    {
        node = last;
    }
    node
}
