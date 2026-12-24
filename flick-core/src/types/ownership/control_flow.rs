//! Branch joins, loops, closures, partial application, `let ... else`, and
//! delimited continuation (`try`/`resume`/`abort`) ownership flow.

use std::mem;

use super::{
    ClosureFrame, DiscardReason, LoopOwnershipFrame, MoveErrorReason, MoveState, OwnershipCheck,
    OwnershipSnapshot, ResumeFrame, ResumeViolation, TryFrame,
};
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::types::env::Form;
use crate::types::gadt::scheme::built;
use crate::types::lang::{self, Lang};
use crate::types::mutation::Binding;
use crate::types::patterns::{Ctor, Pat};
use crate::types::ty::Type;
use crate::types::{Checker, Match, match_type};

/// A local binding live across a handled effect call inside a `try` body.
#[derive(Debug, Clone)]
pub(in crate::types) struct LiveObligation {
    pub index: usize,
    pub name: String,
    pub ty: Type,
    pub bound_at: Option<Span>,
    pub op_span: Span,
    pub givens: Vec<Type>,
}

impl Checker<'_> {
    pub(in crate::types) fn ownership_snapshot(&mut self) -> OwnershipSnapshot {
        self.ownership_sync();
        OwnershipSnapshot {
            states: self.cx.ownership.states.clone(),
            diverged: self.cx.ownership.diverged,
        }
    }

    pub(in crate::types) fn ownership_restore(&mut self, snap: &OwnershipSnapshot) {
        self.cx.ownership.states.clone_from(&snap.states);
        self.cx.ownership.diverged = snap.diverged;
        self.ownership_sync();
    }

    /// Joins `branches` starting from `before`. Diverging branches do not force
    /// continuing branches to discard live obligations.
    pub(in crate::types) fn ownership_join_branches(
        &mut self,
        before: &OwnershipSnapshot,
        branches: &[OwnershipSnapshot],
        join_span: Span,
    ) {
        let continuing: Vec<&OwnershipSnapshot> = branches.iter().filter(|b| !b.diverged).collect();
        if continuing.is_empty() {
            self.ownership_restore(before);
            self.cx.ownership.diverged = true;
            return;
        }
        let len = before.states.len().min(self.cx.locals.len());
        let mut joined = before.states.clone();
        joined.truncate(len);
        for (i, slot) in joined.iter_mut().enumerate().take(len) {
            if before.states[i] != MoveState::Live {
                continue;
            }
            let mut moved_span = None;
            let mut any_live = false;
            let mut all_moved = true;
            for b in &continuing {
                match b.states.get(i).copied().unwrap_or(MoveState::Live) {
                    MoveState::Live | MoveState::Borrowed { .. } => {
                        any_live = true;
                        all_moved = false;
                    }
                    MoveState::Moved(s) => {
                        moved_span.get_or_insert(s);
                    }
                    MoveState::MaybeMoved(s) => {
                        any_live = true;
                        all_moved = false;
                        moved_span.get_or_insert(s);
                    }
                }
            }
            if all_moved && let Some(s) = moved_span {
                *slot = MoveState::Moved(s);
            } else if any_live && let Some(s) = moved_span {
                // Moved on some continuing branch, live on another: requires Discard.
                let is_resume = self
                    .cx
                    .ownership
                    .resume_frames
                    .last()
                    .is_some_and(|f| f.resume_idx == i);
                if !is_resume {
                    let local = &self.cx.locals[i];
                    if local.rec.is_none() && !matches!(local.ty, Type::Error) {
                        let name = Some(local.name.clone());
                        let ty = local.ty.clone();
                        let bound_at = self.local_binding_span(i);
                        let givens = self.snapshot_ownership_givens();
                        self.cx
                            .ownership
                            .checks
                            .push(OwnershipCheck::UnconsumedLinear {
                                name,
                                ty,
                                bound_at,
                                exit_span: join_span,
                                reason: DiscardReason::BranchJoin,
                                other_branch_move: Some(s),
                                givens,
                            });
                    }
                }
                *slot = MoveState::MaybeMoved(s);
            }
        }
        self.cx.ownership.states = joined;
        self.cx.ownership.diverged = false;
        self.ownership_sync();
    }

    pub(in crate::types) fn ownership_enter_loop(&mut self, outer_mark: usize) {
        let before = self.ownership_snapshot();
        self.cx.ownership.loops.push(LoopOwnershipFrame {
            outer_mark,
            before,
            breaks: Vec::new(),
            continues: Vec::new(),
            moved_outer: Vec::new(),
        });
    }

    pub(in crate::types) fn ownership_on_loop_exit(&mut self, is_break: bool, span: Span) {
        let Some(outer_mark) = self.cx.ownership.loops.last().map(|f| f.outer_mark) else {
            return;
        };
        // Check loop-local linear bindings declared inside the loop before exiting.
        self.ownership_check_early_exit(outer_mark, span);
        let snap = self.ownership_snapshot();
        if let Some(frame) = self.cx.ownership.loops.last_mut() {
            if is_break {
                frame.breaks.push(snap);
            } else {
                frame.continues.push((snap, span));
            }
        }
        self.cx.ownership.diverged = true;
    }

    pub(in crate::types) fn ownership_leave_loop(&mut self, infinite: bool, span: Span) {
        let Some(frame) = self.cx.ownership.loops.pop() else {
            return;
        };
        let end_snap = self.ownership_snapshot();
        // Verify every outer local moved inside the loop is either a `let mut`
        // reassigned before every back-edge (end of body + every `continue`), or `Dup`.
        for (idx, move_span) in &frame.moved_outer {
            let is_mut = self
                .cx
                .locals
                .get(*idx)
                .is_some_and(|l| l.binding == Binding::Mut);
            let mut still_live_at_backedge = is_mut;
            if !end_snap.diverged && end_snap.states.get(*idx).copied() != Some(MoveState::Live) {
                still_live_at_backedge = false;
            }
            for (cont_snap, _) in &frame.continues {
                if cont_snap.states.get(*idx).copied() != Some(MoveState::Live) {
                    still_live_at_backedge = false;
                }
            }
            if !still_live_at_backedge {
                self.record_use_after_move(*idx, *move_span, *move_span, MoveErrorReason::Loop);
            }
        }
        // Compute post-loop ownership state.
        let mut exits = frame.breaks;
        if !infinite {
            exits.push(frame.before.clone());
            if !end_snap.diverged {
                exits.push(end_snap);
            }
        }
        if exits.is_empty() {
            self.ownership_restore(&frame.before);
            self.cx.ownership.diverged = true;
        } else {
            self.ownership_join_branches(&frame.before, &exits, span);
        }
    }

    pub(in crate::types) fn ownership_enter_closure(
        &mut self,
        outer_mark: usize,
        expected_once: bool,
        has_expected_reusable: bool,
    ) {
        self.ownership_sync();
        let saved_outer = self.cx.ownership.states[..outer_mark].to_vec();
        let saved_diverged = self.cx.ownership.diverged;
        self.cx.ownership.diverged = false;
        // Inside the closure, outer locals start `Live` so repeated uses inside
        // the body are caught; already-moved outer locals are checked against `saved_outer`.
        for state in &mut self.cx.ownership.states[..outer_mark] {
            *state = MoveState::Live;
        }
        let sync_borrow = mem::take(&mut self.cx.ownership.in_borrow_callback);
        self.cx.ownership.closures.push(ClosureFrame {
            outer_mark,
            saved_outer,
            saved_diverged,
            captured: Vec::new(),
            expected_once,
            has_expected_reusable,
            sync_borrow,
        });
    }

    /// Leaves a closure body, checks its local linear obligations, applies outer
    /// capture moves at closure creation, and returns whether the resulting
    /// curried callable should be wrapped in `Once`.
    pub(in crate::types) fn ownership_leave_closure(&mut self, span: Span) -> bool {
        let Some(frame) = self.cx.ownership.closures.pop() else {
            return false;
        };
        // Check locals declared inside the closure body before truncating.
        self.ownership_leave_locals(frame.outer_mark, span);
        self.ownership_leave_captures(&frame.captured, span);
        // Restore outer scope's ownership states.
        self.cx.ownership.states = frame.saved_outer;
        self.cx.ownership.diverged = frame.saved_diverged;
        self.ownership_sync();

        let mut any_definitely_not_dup = false;
        for &(outer_idx, use_span) in &frame.captured {
            // Moving an outer capture happens when the closure is created.
            self.ownership_use_local(outer_idx, use_span);
            if let Some(local) = self.cx.locals.get(outer_idx)
                && !matches!(local.ty, Type::Error)
            {
                let cap_ty = local.ty.clone();
                if self.definitely_not_dup(&cap_ty) {
                    any_definitely_not_dup = true;
                }
            }
        }

        if frame.expected_once {
            return false;
        }
        if frame.has_expected_reusable {
            for &(outer_idx, use_span) in &frame.captured {
                self.record_reusable_capture(outer_idx, span, use_span);
            }
            return false;
        }
        // Unannotated closure: infer `Once (...)` if any captured outer local is
        // definitely `!Dup`; otherwise guard against metas resolving later to `!Dup`.
        if any_definitely_not_dup && lang::module_of(Lang::Once).is_some() {
            true
        } else {
            for &(outer_idx, use_span) in &frame.captured {
                self.record_reusable_capture(outer_idx, span, use_span);
            }
            false
        }
    }

    pub(in crate::types) fn wrap_once(&self, ty: Type) -> Type {
        if lang::module_of(Lang::Once).is_some() && self.once_parts(&ty).is_none() {
            Type::app(Type::lang(Lang::Once), ty)
        } else {
            ty
        }
    }

    fn record_reusable_capture(&mut self, outer_idx: usize, closure_span: Span, use_span: Span) {
        let Some(local) = self.cx.locals.get(outer_idx) else {
            return;
        };
        if matches!(local.ty, Type::Error) {
            return;
        }
        if self
            .cx
            .ownership
            .resume_frames
            .last()
            .is_some_and(|f| f.resume_idx == outer_idx)
        {
            return;
        }
        let name = self.display_local_name(outer_idx, use_span);
        let ty = local.ty.clone();
        let bound_at = self.local_binding_span(outer_idx);
        let givens = self.snapshot_ownership_givens();
        self.cx
            .ownership
            .checks
            .push(OwnershipCheck::OnceClosureAsReusable {
                name,
                ty,
                bound_at,
                closure_span,
                use_span,
                givens,
            });
    }

    /// If a partial application binds a `!Dup` argument while returning a function,
    /// the remaining callable captures that owner and becomes `Once (...)`.
    pub(in crate::types) fn ownership_partial_apply(&mut self, ty: Type, argument: &Type) -> Type {
        if lang::module_of(Lang::Once).is_none() || self.once_parts(&ty).is_some() {
            return ty;
        }
        let bare = self.whnf_captured(&ty).0;
        if matches!(bare, Type::Fun { .. }) && self.definitely_not_dup(argument) {
            Type::app(Type::lang(Lang::Once), ty)
        } else {
            ty
        }
    }

    pub(in crate::types) fn ownership_enter_try(&mut self, mark: usize) {
        self.ownership_sync();
        let apart_floor = self
            .cx
            .ownership
            .closures
            .last()
            .map_or(0, |f| f.outer_mark);
        self.cx.ownership.try_frames.push(TryFrame {
            mark,
            apart_floor,
            before: self.cx.ownership.states.clone(),
            live_at_op: Vec::new(),
        });
    }

    pub(in crate::types) fn ownership_leave_try(&mut self) -> Vec<LiveObligation> {
        let Some(frame) = self.cx.ownership.try_frames.pop() else {
            return Vec::new();
        };
        self.ownership_sync();
        frame
            .live_at_op
            .into_iter()
            .filter(|o| {
                // Either declared inside `try` body, or an outer local consumed inside `try`.
                o.index >= frame.mark
                    || (frame.before.get(o.index).copied() == Some(MoveState::Live)
                        && self.cx.ownership.states.get(o.index).copied() != Some(MoveState::Live))
            })
            .collect()
    }

    pub(in crate::types) fn ownership_enter_resume(
        &mut self,
        resume_idx: usize,
        obligations: Vec<LiveObligation>,
    ) {
        self.ownership_sync();
        self.cx.ownership.resume_frames.push(ResumeFrame {
            resume_idx,
            obligations,
            duplicate: None,
        });
    }

    pub(in crate::types) fn ownership_leave_resume(&mut self, arm_span: Span) {
        let Some(frame) = self.cx.ownership.resume_frames.pop() else {
            return;
        };
        self.ownership_sync();
        let state = self
            .cx
            .ownership
            .states
            .get(frame.resume_idx)
            .copied()
            .unwrap_or(MoveState::Live);
        if let Some((first, second)) = frame.duplicate {
            for o in &frame.obligations {
                self.cx
                    .ownership
                    .checks
                    .push(OwnershipCheck::ContinuationViolation {
                        name: o.name.clone(),
                        ty: o.ty.clone(),
                        bound_at: o.bound_at,
                        arm_span,
                        op_span: o.op_span,
                        kind: ResumeViolation::DuplicateResume(first, second),
                        givens: o.givens.clone(),
                    });
            }
        }
        if !self.cx.ownership.diverged
            && matches!(state, MoveState::Live | MoveState::MaybeMoved(_))
        {
            for o in &frame.obligations {
                self.cx
                    .ownership
                    .checks
                    .push(OwnershipCheck::ContinuationViolation {
                        name: o.name.clone(),
                        ty: o.ty.clone(),
                        bound_at: o.bound_at,
                        arm_span,
                        op_span: o.op_span,
                        kind: ResumeViolation::DropResume,
                        givens: o.givens.clone(),
                    });
            }
        }
    }

    pub(in crate::types) fn ownership_abort_arm(
        &mut self,
        obligations: &[LiveObligation],
        arm_span: Span,
    ) {
        for o in obligations {
            self.cx
                .ownership
                .checks
                .push(OwnershipCheck::ContinuationViolation {
                    name: o.name.clone(),
                    ty: o.ty.clone(),
                    bound_at: o.bound_at,
                    arm_span,
                    op_span: o.op_span,
                    kind: ResumeViolation::AbortLive,
                    givens: o.givens.clone(),
                });
        }
    }

    /// Checks that the implicit `_` fallback of `let pat = scrutinee else fallback`
    /// does not drop unmatched linear constructor payloads.
    pub(in crate::types) fn ownership_check_let_else_fallback(
        &mut self,
        pat: &Pat,
        scrutinee: &Type,
        else_span: Span,
    ) {
        if matches!(pat, Pat::Wild) {
            return;
        }
        if let Pat::Ctor(
            Ctor::Variant {
                module,
                ty: ty_name,
                name: matched,
            },
            subpats,
        ) = pat
            && subpats.iter().all(|p| matches!(p, Pat::Wild))
        {
            let resolved = self.whnf(scrutinee);
            if let Some(Form::Adt { constructors, .. }) =
                self.env.type_def(module, ty_name).map(|d| d.form.clone())
            {
                for ctor in &constructors {
                    if ctor == matched {
                        continue;
                    }
                    let entity = Entity {
                        module: module.clone(),
                        namespace: Namespace::Constructor,
                        name: ctor.clone(),
                    };
                    let Some(scheme) = self.env.value(&entity).cloned() else {
                        continue;
                    };
                    let body = match scheme {
                        Type::Forall { body, .. } => *body,
                        body => body,
                    };
                    let mut subst = Vec::new();
                    if matches!(match_type(built(&body), &resolved, &mut subst), Match::No) {
                        continue;
                    }
                    for field in self.params_of(&body.substitute(&subst)) {
                        self.ownership_discard_type(
                            &field,
                            else_span,
                            DiscardReason::OmittedLetElse,
                        );
                    }
                }
                return;
            }
        }
        self.ownership_discard_type(scrutinee, else_span, DiscardReason::OmittedLetElse);
    }
}
