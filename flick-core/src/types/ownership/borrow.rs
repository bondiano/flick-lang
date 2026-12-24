//! Deferred (`task`/`lazy`) capture checks, `defer`/`errdefer` cleanup handoff,
//! and bounded synchronous callback borrows (`borrow_owned` / `borrow_read`).

use super::loans::callback_lambda;
use super::{DiscardReason, Lender, MoveErrorReason, MoveState, OwnershipCheck};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::classes::Outcome;
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;
use crate::types::typing::Ref;

/// State saved while checking the arguments of a bounded `borrow_owned` / `borrow_read` call.
pub(in crate::types) struct ActiveBorrow {
    pub exclusive: bool,
    /// A lease's loan of its slot rather than a loan of an `Owned` record.
    pub lease: bool,
    pub local: Option<usize>,
    pub prev_state: Option<MoveState>,
    pub call_range: (u32, u32),
    /// Where the loan starts: the call up to its receiver.
    pub origin: Span,
    /// The lambda or section written as the callback, if it is one.
    pub lambda: Option<(u32, u32)>,
    /// The local view and the range of a receiver written as a field path
    /// of it.
    pub path: Option<(usize, (u32, u32))>,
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
        self.ownership_leave_captures(&frame.captured, span);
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
        self.ownership_leave_captures(&frame.captured, span);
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
        self.ownership_leave_captures(&frame.captured, span);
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
                MoveState::Borrowed {
                    span: loan, lender, ..
                } => {
                    self.record_use_after_move(
                        outer_idx,
                        loan,
                        use_span,
                        MoveErrorReason::Lent(lender),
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
    /// A closure starts its outer locals `Live`, so a `Live` snapshot defers
    /// to the closures around it: an owner lent two callbacks out is lent.
    pub(in crate::types) fn effective_move_state(&self, index: usize) -> Option<MoveState> {
        let mut live = None;
        for frame in self.cx.ownership.closures.iter().rev() {
            if index < frame.outer_mark {
                match frame.saved_outer.get(index).copied() {
                    Some(MoveState::Live) => live = Some(MoveState::Live),
                    state => return state,
                }
            }
        }
        live.or_else(|| self.cx.ownership.states.get(index).copied())
    }

    /// Detects a direct 2+-arg call to `Prelude.borrow_owned` or
    /// `BufferPool.borrow` (exclusive) or `Prelude.borrow_read` (shared).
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
        let lease = lang::is(Lang::BorrowLease, module, name);
        let exclusive = if lease || lang::is(Lang::BorrowOwned, module, name) {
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
            lease,
            local,
            prev_state,
            call_range: (head.range().0, args[1].range().1),
            origin: Span::new(self.file, head.range().0, args[0].range().1),
            lambda: callback_lambda(args[1]).map(Node::range),
            path: self.lent_path(args[0]),
        })
    }

    /// Prepares receiver argument 0 of a borrow call (allowing nested shared borrows).
    pub(in crate::types) fn before_borrow_receiver(&mut self, borrow: &ActiveBorrow) {
        self.cx.ownership.lending_path = borrow.path.map(|(_, path)| path);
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
        self.cx.ownership.lending_path = None;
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
                        lender: if borrow.lease {
                            Lender::Lease
                        } else {
                            Lender::Callback
                        },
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
            .push((region_name.clone(), borrow.origin, borrow.lease));
        self.cx.regions.pending_borrow = Some((borrow.call_range, region_name, borrow.exclusive));
        self.cx.regions.pending_loan = borrow
            .lambda
            .map(|range| (range, borrow.exclusive, borrow.origin));
        self.cx.ownership.in_borrow_callback = true;
        self.freeze_path(borrow);
    }

    /// Restores the borrowed receiver's state after callback argument 1 finishes.
    pub(in crate::types) fn after_borrow_callback(&mut self, borrow: &ActiveBorrow) {
        self.thaw_path(borrow);
        self.cx.regions.pending_loan = None;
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
}
