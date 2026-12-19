//! Deferred (`task`/`lazy`) capture checks, `defer`/`errdefer` cleanup handoff,
//! and bounded synchronous callback borrows (`borrow_owned` / `borrow_read`).

use super::{DiscardReason, MoveErrorReason, MoveState, OwnershipCheck};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::classes::Outcome;
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;
use crate::types::typing::Ref;
use crate::types::unify::Mismatch;

/// State saved while checking the arguments of a bounded `borrow_owned` / `borrow_read` call.
pub(in crate::types) struct ActiveBorrow {
    pub exclusive: bool,
    pub local: Option<usize>,
    pub prev_state: Option<MoveState>,
    pub call_range: (u32, u32),
    /// Where the loan starts: the call up to its receiver.
    pub origin: Span,
}

impl Checker<'_> {
    /// Returns true when `ty` is already definitively known to lack `Discard`
    /// under the current givens.
    pub(in crate::types) fn definitely_not_discard(&mut self, ty: &Type) -> bool {
        if lang::module_of(Lang::Discard).is_none() {
            return false;
        }
        let zonked = self.zonk(ty);
        if matches!(zonked, Type::Error) {
            return false;
        }
        let givens = self.ownership_givens(&self.classes.givens.clone());
        matches!(
            self.check_ownership(&zonked, &givens, Lang::Discard, &mut Vec::new(), 0),
            Outcome::Missing(..)
        )
    }

    /// Leaves a `task` or `lazy` deferred body, checking captures and returning
    /// whether the resulting `Eff`/`Lazy` should be wrapped in `Once`.
    pub(in crate::types) fn ownership_leave_deferred(
        &mut self,
        is_lazy: bool,
        result_ty: &Type,
        has_expected: bool,
        expecting_once: bool,
        span: Span,
    ) -> bool {
        if !is_lazy {
            return self.ownership_leave_closure(span);
        }
        let Some(frame) = self.cx.ownership.closures.pop() else {
            return false;
        };
        self.ownership_leave_locals(frame.outer_mark, span);
        self.cx.ownership.states = frame.saved_outer;
        self.cx.ownership.diverged = frame.saved_diverged;
        self.ownership_sync();

        let mut linear_captures = Vec::new();
        for &(outer_idx, use_span) in &frame.captured {
            self.ownership_use_local(outer_idx, use_span);
            if let Some(local) = self.cx.locals.get(outer_idx)
                && !matches!(local.ty, Type::Error)
            {
                let cap_ty = local.ty.clone();
                if self.definitely_not_discard(&cap_ty) {
                    linear_captures.push((outer_idx, use_span));
                }
            }
        }
        if linear_captures.is_empty() || self.definitely_not_discard(result_ty) {
            return false;
        }
        if expecting_once {
            return false;
        }
        if !has_expected && lang::module_of(Lang::Once).is_some() {
            return true;
        }
        for (outer_idx, use_span) in linear_captures {
            let Some(local) = self.cx.locals.get(outer_idx) else {
                continue;
            };
            let name = Some(self.display_local_name(outer_idx, use_span));
            let ty = local.ty.clone();
            let bound_at = self.local_binding_span(outer_idx);
            let givens = self.snapshot_ownership_givens();
            self.cx
                .ownership
                .checks
                .push(OwnershipCheck::UnconsumedLinear {
                    name,
                    ty,
                    bound_at,
                    exit_span: span,
                    reason: DiscardReason::LazyCapture,
                    other_branch_move: Some(use_span),
                    givens,
                });
        }
        false
    }

    /// Leaves an unconditional `defer { body }` cleanup block, atomically moving
    /// captured owners into scope cleanup and rejecting competing `errdefer` captures.
    pub(in crate::types) fn ownership_leave_defer(&mut self, span: Span) {
        let Some(frame) = self.cx.ownership.closures.pop() else {
            return;
        };
        self.ownership_leave_locals(frame.outer_mark, span);
        self.cx.ownership.states = frame.saved_outer;
        self.cx.ownership.diverged = frame.saved_diverged;
        self.ownership_sync();

        for &(outer_idx, use_span) in &frame.captured {
            if let Some(&(_, prev_span, _)) = self
                .cx
                .ownership
                .errdefer_guards
                .iter()
                .find(|&&(idx, _, _)| idx == outer_idx)
            {
                self.record_use_after_move(
                    outer_idx,
                    prev_span,
                    use_span,
                    MoveErrorReason::CompetingCleanup,
                );
                self.cx
                    .ownership
                    .errdefer_guards
                    .retain(|&(idx, _, _)| idx != outer_idx);
            }
            self.ownership_use_local(outer_idx, use_span);
        }
    }

    /// Leaves an `errdefer { body }` cleanup block. Outer captures remain `Live`
    /// along the normal path, cannot already be moved or guarded by another
    /// cleanup, and cannot be moved before a subsequent runtime effect in the scope.
    pub(in crate::types) fn ownership_leave_errdefer(
        &mut self,
        scope_idx: Option<usize>,
        span: Span,
    ) {
        let Some(frame) = self.cx.ownership.closures.pop() else {
            return;
        };
        self.ownership_leave_locals(frame.outer_mark, span);
        self.cx.ownership.states = frame.saved_outer;
        self.cx.ownership.diverged = frame.saved_diverged;
        self.ownership_sync();

        for &(outer_idx, use_span) in &frame.captured {
            if let Some(&(_, prev_span, _)) = self
                .cx
                .ownership
                .errdefer_guards
                .iter()
                .find(|&&(idx, _, _)| idx == outer_idx)
            {
                self.record_use_after_move(
                    outer_idx,
                    prev_span,
                    use_span,
                    MoveErrorReason::CompetingCleanup,
                );
                self.cx
                    .ownership
                    .errdefer_guards
                    .retain(|&(idx, _, _)| idx != outer_idx);
            }
            match self
                .cx
                .ownership
                .states
                .get(outer_idx)
                .copied()
                .unwrap_or(MoveState::Live)
            {
                MoveState::Live => {
                    if let Some(scope_idx) = scope_idx {
                        self.cx
                            .ownership
                            .errdefer_guards
                            .push((outer_idx, use_span, scope_idx));
                    }
                }
                MoveState::Moved(first) | MoveState::MaybeMoved(first) => {
                    self.record_use_after_move(outer_idx, first, use_span, MoveErrorReason::Moved);
                }
                MoveState::Borrowed { span: loan, .. } => {
                    self.record_use_after_move(
                        outer_idx,
                        loan,
                        use_span,
                        MoveErrorReason::Borrowed,
                    );
                }
            }
        }
    }

    /// Drops `errdefer` ownership guards when their owning `scope` exits.
    pub(in crate::types) fn ownership_leave_scope(&mut self, scope_idx: usize) {
        self.cx
            .ownership
            .errdefer_guards
            .retain(|&(_, _, idx)| idx != scope_idx);
    }

    /// Checks whether any binding guarded by an active `errdefer` was already
    /// moved before performing a runtime/fallible operation at `op_span`.
    pub(in crate::types) fn ownership_check_errdefer_effect(&mut self, op_span: Span) {
        if self.cx.ownership.errdefer_guards.is_empty() {
            return;
        }
        self.ownership_sync();
        let guards = self.cx.ownership.errdefer_guards.clone();
        for (local_idx, errdefer_span, _) in guards {
            if let Some(state) = self.cx.ownership.states.get(local_idx).copied()
                && !matches!(state, MoveState::Live | MoveState::Borrowed { .. })
            {
                self.record_use_after_move(
                    local_idx,
                    errdefer_span,
                    op_span,
                    MoveErrorReason::ErrdeferRace,
                );
            }
        }
    }

    /// Effective move state of local `index`, consulting enclosing closure
    /// snapshots when `index` is an outer local read inside a nested closure.
    pub(in crate::types) fn effective_move_state(&self, index: usize) -> Option<MoveState> {
        for frame in self.cx.ownership.closures.iter().rev() {
            if index < frame.outer_mark {
                return frame.saved_outer.get(index).copied();
            }
        }
        self.cx.ownership.states.get(index).copied()
    }

    /// Detects a direct 2+-arg call to `Prelude.borrow_owned` (`Some(true)`) or
    /// `Prelude.borrow_read` (`Some(false)`).
    pub(in crate::types) fn begin_borrow_call(
        &mut self,
        head: &Node,
        args: &[&Node],
    ) -> Option<ActiveBorrow> {
        if args.len() < 2 {
            return None;
        }
        let mut callee = head;
        while callee.kind == K::ParenExpr {
            callee = callee.nodes().next()?;
        }
        let Ref::Value { module, name } = self.typing.names.get(&callee.range())? else {
            return None;
        };
        let exclusive = if lang::is(Lang::BorrowOwned, module, name) {
            true
        } else if lang::is(Lang::BorrowRead, module, name) {
            false
        } else {
            return None;
        };
        self.ownership_sync();
        let local = self.direct_local_target(args[0]);
        let prev_state = local.and_then(|i| self.effective_move_state(i));
        Some(ActiveBorrow {
            exclusive,
            local,
            prev_state,
            call_range: (head.range().0, args[1].range().1),
            origin: Span::new(self.file, head.range().0, args[0].range().1),
        })
    }

    /// Prepares receiver argument 0 of a borrow call (allowing nested shared borrows).
    pub(in crate::types) fn before_borrow_receiver(&mut self, borrow: &ActiveBorrow) {
        if !borrow.exclusive
            && let (
                Some(idx),
                Some(MoveState::Borrowed {
                    exclusive: false, ..
                }),
            ) = (borrow.local, borrow.prev_state)
        {
            self.cx.ownership.allowing_shared_borrow = Some(idx);
        }
    }

    /// Freezes the borrowed local receiver after arg 0 and arms pending borrow region
    /// tracking for callback argument 1.
    pub(in crate::types) fn after_borrow_receiver(&mut self, borrow: &ActiveBorrow) {
        self.cx.ownership.allowing_shared_borrow = None;
        if let Some(idx) = borrow.local {
            let can_borrow = match borrow.prev_state {
                Some(MoveState::Live) => true,
                Some(MoveState::Borrowed {
                    exclusive: false, ..
                }) => !borrow.exclusive,
                _ => false,
            };
            if can_borrow {
                let span = borrow.origin;
                self.ownership_sync();
                if let Some(slot) = self.cx.ownership.states.get_mut(idx) {
                    *slot = MoveState::Borrowed {
                        span,
                        exclusive: borrow.exclusive,
                    };
                }
                if let Some(loop_frame) = self.cx.ownership.loops.last_mut() {
                    loop_frame.moved_outer.retain(|(i, _)| *i != idx);
                }
                if let Some(closure) = self.cx.ownership.closures.last_mut()
                    && closure.sync_borrow
                    && idx < closure.outer_mark
                {
                    closure.captured.retain(|(i, _)| *i != idx);
                }
            }
        }
    }

    /// Arms fresh borrow region tracking right before checking callback argument 1.
    pub(in crate::types) fn before_borrow_callback(&mut self, borrow: &ActiveBorrow) {
        let region_name = format!("borrow@{}", borrow.call_range.0);
        self.cx
            .ownership
            .loans
            .push((region_name.clone(), borrow.origin));
        self.cx.regions.pending_borrow = Some((borrow.call_range, region_name, borrow.exclusive));
        self.cx.ownership.in_borrow_callback = true;
    }

    /// Restores the borrowed receiver's state after callback argument 1 finishes.
    pub(in crate::types) fn after_borrow_callback(&mut self, borrow: &ActiveBorrow) {
        self.cx.regions.pending_borrow = None;
        self.cx.ownership.in_borrow_callback = false;
        if let (Some(idx), Some(prev)) = (borrow.local, borrow.prev_state) {
            self.ownership_sync();
            let in_outer_closure = self
                .cx
                .ownership
                .closures
                .last()
                .is_some_and(|c| idx < c.outer_mark);
            if let Some(slot) = self.cx.ownership.states.get_mut(idx) {
                *slot = if in_outer_closure {
                    MoveState::Live
                } else {
                    prev
                };
            }
        }
    }

    /// Opens the region `skolem` of the loan named `name` as private storage,
    /// so a closure or a value that reaches the view keeps it in its type.
    pub(in crate::types) fn open_loan(&mut self, skolem: u32, name: &str) {
        if let Some(&(_, at)) = self.cx.ownership.loans.iter().find(|(n, _)| n == name) {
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
    /// callback (`FLICK-T118`); `false` when `skolem` is no loan's region.
    pub(in crate::types) fn loan_escape(&mut self, skolem: u32, head: &str, span: Span) -> bool {
        let Some(name) = self.typing.borrow_regions.get(&skolem) else {
            return false;
        };
        let origin = self.cx.ownership.loans.iter().find(|(n, _)| n == name);
        // the value is reported once, where the unifier or a closure saw it first
        if self
            .diagnostics
            .iter()
            .any(|d| d.code == codes::T118 && d.span == Some(span))
        {
            return true;
        }
        let mut diagnostic = Diagnostic::error(
            codes::T118,
            format!(
                "{head}: the view of a borrowed `Owned` record cannot outlive the callback it is lent to"
            ),
            span,
        );
        if let Some(&(_, at)) = origin {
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

/// The body of a lambda written as a callback argument.
fn callback_body(callback: &Node) -> Option<&Node> {
    let mut node = callback;
    while node.kind == K::ParenExpr {
        node = node.nodes().next()?;
    }
    (node.kind == K::FunExpr)
        .then(|| node.nodes().find(|n| n.kind == K::Block))
        .flatten()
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
