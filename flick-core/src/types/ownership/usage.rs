//! Per-local usage, move, borrow, assignment, scope exit, and storage hooks.

use super::{DiscardReason, LiveObligation, MoveErrorReason, MoveState, OwnershipCheck};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::mutation::Binding;
use crate::types::ty::Type;

impl Checker<'_> {
    /// Keeps `cx.ownership.states` aligned with `cx.locals`.
    pub(in crate::types) fn ownership_sync(&mut self) {
        let len = self.cx.locals.len();
        if self.cx.ownership.states.len() < len {
            self.cx.ownership.states.resize(len, MoveState::Live);
        } else {
            self.cx.ownership.states.truncate(len);
        }
    }

    pub(in crate::types) fn local_binding_span(&self, index: usize) -> Option<Span> {
        let local = self.cx.locals.get(index)?;
        let at = local.at?;
        if local.generated {
            return None;
        }
        let end = at + u32::try_from(local.name.len()).unwrap_or(0);
        Some(Span::new(self.file, at, end))
    }

    pub(in crate::types) fn display_local_name(&self, index: usize, use_span: Span) -> String {
        let Some(local) = self.cx.locals.get(index) else {
            return "_".to_owned();
        };
        if matches!(local.name.as_str(), "$section" | "$hole") {
            let start = use_span.start as usize;
            let end = use_span.end as usize;
            if let Some(slice) = self.text.get(start..end)
                && !slice.is_empty()
            {
                return slice.to_owned();
            }
        }
        local.name.clone()
    }

    /// Records a value read of local `index` at `span`.
    /// Covers ordinary names, section placeholders `(_1, _1)`, holes, and pipes.
    pub(in crate::types) fn ownership_use_local(&mut self, index: usize, span: Span) {
        self.ownership_sync();
        if index >= self.cx.locals.len() {
            return;
        }
        // Check if `index` is the active `resume` continuation of a `control` arm.
        if let Some(frame) = self.cx.ownership.resume_frames.last_mut()
            && frame.resume_idx == index
        {
            match self.cx.ownership.states[index] {
                MoveState::Live => {
                    self.cx.ownership.states[index] = MoveState::Moved(span);
                }
                MoveState::Moved(first) | MoveState::MaybeMoved(first) => {
                    frame.duplicate.get_or_insert((first, span));
                }
                MoveState::Borrowed { .. } => {}
            }
            // Using `resume` inside an inner loop or closure also duplicates it.
            if let Some(loop_frame) = self.cx.ownership.loops.last()
                && index < loop_frame.outer_mark
                && let Some(frame) = self.cx.ownership.resume_frames.last_mut()
            {
                frame.duplicate.get_or_insert((span, span));
            }
            if let Some(closure) = self.cx.ownership.closures.last_mut()
                && index < closure.outer_mark
            {
                if !closure.captured.iter().any(|(i, _)| *i == index) {
                    closure.captured.push((index, span));
                }
                if closure.has_expected_reusable
                    && let Some(frame) = self.cx.ownership.resume_frames.last_mut()
                {
                    frame.duplicate.get_or_insert((span, span));
                }
            }
            return;
        }

        // If inside a closure and reading an outer local, check outer state and record capture.
        if let Some(closure) = self.cx.ownership.closures.last_mut()
            && index < closure.outer_mark
        {
            let outer_state = closure
                .saved_outer
                .get(index)
                .copied()
                .unwrap_or(MoveState::Live);
            let allowed_shared = self.cx.ownership.allowing_shared_borrow == Some(index)
                && matches!(
                    outer_state,
                    MoveState::Borrowed {
                        exclusive: false,
                        ..
                    }
                );
            match outer_state {
                MoveState::Moved(first) | MoveState::MaybeMoved(first) => {
                    self.record_use_after_move(index, first, span, MoveErrorReason::Moved);
                    return;
                }
                MoveState::Borrowed { span: loan, .. } if !allowed_shared => {
                    self.record_use_after_move(index, loan, span, MoveErrorReason::Borrowed);
                    return;
                }
                _ => {}
            }
            if !allowed_shared && !closure.captured.iter().any(|(i, _)| *i == index) {
                closure.captured.push((index, span));
            }
        }

        // Track outer local moves inside loops for loop-carried verification.
        if let Some(loop_frame) = self.cx.ownership.loops.last_mut()
            && index < loop_frame.outer_mark
            && !loop_frame.moved_outer.iter().any(|(i, _)| *i == index)
        {
            loop_frame.moved_outer.push((index, span));
        }

        match self.cx.ownership.states[index] {
            MoveState::Live => {
                self.cx.ownership.states[index] = MoveState::Moved(span);
            }
            MoveState::Moved(first) | MoveState::MaybeMoved(first) => {
                self.record_use_after_move(index, first, span, MoveErrorReason::Moved);
            }
            MoveState::Borrowed {
                exclusive: false, ..
            } if self.cx.ownership.allowing_shared_borrow == Some(index) => {}
            MoveState::Borrowed { span: loan, .. } => {
                self.record_use_after_move(index, loan, span, MoveErrorReason::Borrowed);
            }
        }
    }

    pub(in crate::types) fn record_use_after_move(
        &mut self,
        index: usize,
        first_move: Span,
        second_use: Span,
        reason: MoveErrorReason,
    ) {
        let Some(local) = self.cx.locals.get(index) else {
            return;
        };
        if matches!(local.ty, Type::Error) {
            return;
        }
        let name = self.display_local_name(index, second_use);
        let ty = local.ty.clone();
        let bound_at = self.local_binding_span(index);
        let givens = self.snapshot_ownership_givens();
        self.cx.ownership.checks.push(OwnershipCheck::UseAfterMove {
            name,
            ty,
            bound_at,
            first_move,
            second_use,
            reason,
            givens,
        });
    }

    /// Finds the local index referenced by a direct (possibly parenthesized) name expression.
    pub(in crate::types) fn direct_local_target(&self, mut node: &Node) -> Option<usize> {
        while node.kind == K::ParenExpr {
            node = node.nodes().next()?;
        }
        if node.kind != K::NameExpr {
            return None;
        }
        let tokens: Vec<_> = node.child_tokens().filter(|t| t.kind != K::Dot).collect();
        if tokens.len() != 1 || tokens[0].kind != K::Ident {
            return None;
        }
        let name = tokens[0].text(self.text);
        let generated = node.range().0 >= self.generated;
        self.cx
            .locals
            .iter()
            .rposition(|l| l.name == name && l.generated == generated)
    }

    /// Infers `target` as a field receiver: if `target` is a local storage handle
    /// (`Owned`, `Local`, or confined record), accessing its field borrows the
    /// handle without moving it (while still rejecting access after move).
    pub(in crate::types) fn infer_field_receiver(&mut self, target: &Node) -> Type {
        self.ownership_sync();
        let direct = self.direct_local_target(target);
        let prev = direct.and_then(|i| self.cx.ownership.states.get(i).copied());
        let ty = self.infer(target);
        if let (Some(i), Some(MoveState::Live)) = (direct, prev)
            && self.storage_shape(&ty).is_some()
        {
            self.ownership_sync();
            if let Some(slot) = self.cx.ownership.states.get_mut(i) {
                *slot = MoveState::Live;
            }
            if let Some(loop_frame) = self.cx.ownership.loops.last_mut() {
                loop_frame.moved_outer.retain(|(idx, _)| *idx != i);
            }
        }
        ty
    }

    /// Completes `name = value` on `let mut` local `index` after evaluating `value`.
    pub(in crate::types) fn ownership_assign_local(&mut self, index: usize, span: Span) {
        self.ownership_sync();
        if index >= self.cx.locals.len() {
            return;
        }
        if let MoveState::Borrowed { span: loan, .. } = self.cx.ownership.states[index] {
            self.record_use_after_move(index, loan, span, MoveErrorReason::Borrowed);
            return;
        }
        if self.cx.ownership.states[index] == MoveState::Live {
            let local = &self.cx.locals[index];
            if !matches!(local.ty, Type::Error) {
                let name = Some(local.name.clone());
                let ty = local.ty.clone();
                let bound_at = self.local_binding_span(index);
                let givens = self.snapshot_ownership_givens();
                self.cx
                    .ownership
                    .checks
                    .push(OwnershipCheck::UnconsumedLinear {
                        name,
                        ty,
                        bound_at,
                        exit_span: span,
                        reason: DiscardReason::OverwriteMut,
                        other_branch_move: None,
                        givens,
                    });
            }
        }
        self.cx.ownership.states[index] = MoveState::Live;
    }

    /// Checks locals in `mark..locals.len()` that remain `Live` when leaving scope.
    pub(in crate::types) fn ownership_leave_locals(&mut self, mark: usize, exit_span: Span) {
        self.ownership_sync();
        let end = self.cx.locals.len();
        if mark >= end {
            return;
        }
        if !self.cx.ownership.diverged {
            let resume_idx = self.cx.ownership.resume_frames.last().map(|f| f.resume_idx);
            for i in mark..end {
                if resume_idx == Some(i) {
                    continue;
                }
                if self.cx.ownership.states[i] != MoveState::Live {
                    continue;
                }
                let local = &self.cx.locals[i];
                if local.rec.is_some()
                    || matches!(local.ty, Type::Error)
                    || matches!(local.name.as_str(), "$section" | "$hole")
                {
                    continue;
                }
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
                        exit_span,
                        reason: DiscardReason::ScopeExit,
                        other_branch_move: None,
                        givens,
                    });
            }
        }
        self.cx.ownership.states.truncate(mark);
    }

    /// Records a `Discard` requirement on an unnamed discarded value (wildcard `_`,
    /// omitted record fields, overwritten storage slot, etc.).
    pub(in crate::types) fn ownership_discard_type(
        &mut self,
        ty: &Type,
        span: Span,
        reason: DiscardReason,
    ) {
        if matches!(ty, Type::Error) {
            return;
        }
        self.cx
            .ownership
            .checks
            .push(OwnershipCheck::UnconsumedLinear {
                name: None,
                ty: ty.clone(),
                bound_at: None,
                exit_span: span,
                reason,
                other_branch_move: None,
                givens: self.snapshot_ownership_givens(),
            });
    }

    /// Checks that projecting `label` from an immutable record `record` does not
    /// silently discard remaining linear fields.
    pub(in crate::types) fn ownership_project_record(
        &mut self,
        record: &Type,
        label: &str,
        span: Span,
    ) {
        let resolved = self.store.resolve(record);
        let bare = match resolved {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => self.store.resolve(&ty),
            other => other,
        };
        let (head, args) = bare.spine();
        let (row, subst) = match head {
            Type::Record(row) => (row.clone(), Vec::new()),
            Type::Con { module, name } => {
                let Some(def) = self.env.type_def(module, name) else {
                    return;
                };
                match &def.form {
                    Form::Alias {
                        params,
                        body: Type::Record(row),
                        ..
                    } if params.len() == args.len() => {
                        let subst: Vec<(String, Type)> = params
                            .iter()
                            .cloned()
                            .zip(args.iter().map(|a| (*a).clone()))
                            .collect();
                        (row.clone(), subst)
                    }
                    _ => return,
                }
            }
            _ => return,
        };
        for (elem, field_ty) in &row.entries {
            if elem.name() == Some(label) {
                continue;
            }
            let ty = if subst.is_empty() {
                field_ty.clone()
            } else {
                field_ty.substitute(&subst)
            };
            self.ownership_discard_type(&ty, span, DiscardReason::ProjectRecord);
        }
        if let Some(tail) = &row.tail {
            let ty = if subst.is_empty() {
                (**tail).clone()
            } else {
                tail.substitute(&subst)
            };
            self.ownership_discard_type(&ty, span, DiscardReason::ProjectRecord);
        }
    }

    /// Records a `Dup` requirement (`FLICK-T109`) when reading a field from
    /// mutable or shared storage.
    pub(in crate::types) fn ownership_read_storage_field(
        &mut self,
        field: &str,
        ty: &Type,
        span: Span,
    ) {
        if matches!(ty, Type::Error) {
            return;
        }
        self.cx
            .ownership
            .checks
            .push(OwnershipCheck::SharedStorageRead {
                field: field.to_owned(),
                ty: ty.clone(),
                span,
                givens: self.snapshot_ownership_givens(),
            });
    }

    /// Checks live locals between `floor` and `locals.len()` on early exit
    /// (`break`, `continue`, or `o?` early return).
    pub(in crate::types) fn ownership_check_early_exit(&mut self, floor: usize, span: Span) {
        self.ownership_sync();
        let end = self.cx.locals.len();
        if floor >= end {
            return;
        }
        for i in floor..end {
            if self.cx.ownership.states[i] != MoveState::Live {
                continue;
            }
            let local = &self.cx.locals[i];
            if local.rec.is_some()
                || matches!(local.ty, Type::Error)
                || local.binding == Binding::Mut
            {
                continue;
            }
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
                    exit_span: span,
                    reason: DiscardReason::EarlyExit,
                    other_branch_move: None,
                    givens,
                });
        }
    }

    /// Records live locals that cross a runtime effect call inside an active `try` body,
    /// and verifies no `errdefer`-guarded owner was already moved before a fallible effect.
    pub(in crate::types) fn ownership_record_effect(&mut self, op_span: Span) {
        self.ownership_check_errdefer_effect(op_span);
        if self.cx.ownership.try_frames.is_empty() {
            return;
        }
        self.ownership_sync();
        let givens = self.snapshot_ownership_givens();
        let len = self.cx.locals.len();
        for f_idx in 0..self.cx.ownership.try_frames.len() {
            let floor = self.cx.ownership.try_frames[f_idx].apart_floor;
            let mut added = Vec::new();
            for i in floor..len {
                if self.cx.ownership.states[i] != MoveState::Live {
                    continue;
                }
                if self.cx.ownership.try_frames[f_idx]
                    .live_at_op
                    .iter()
                    .any(|o| o.index == i)
                {
                    continue;
                }
                let local = &self.cx.locals[i];
                if local.rec.is_some() || matches!(local.ty, Type::Error) {
                    continue;
                }
                added.push(LiveObligation {
                    index: i,
                    name: local.name.clone(),
                    ty: local.ty.clone(),
                    bound_at: self.local_binding_span(i),
                    op_span,
                    givens: givens.clone(),
                });
            }
            self.cx.ownership.try_frames[f_idx].live_at_op.extend(added);
        }
    }

    /// Emits `FLICK-T108` when a `Once` value is passed where a reusable
    /// function or computation is expected; returns `true` if handled.
    pub(in crate::types) fn report_once_as_reusable(
        &mut self,
        actual: &Type,
        expected: &Type,
        span: Span,
    ) -> bool {
        if self.once_parts(actual).is_some()
            && self.once_parts(expected).is_none()
            && (matches!(
                self.whnf_captured(expected).0,
                Type::Fun { .. } | Type::Forall { .. }
            ) || self.eff_parts(expected).is_some()
                || self.lazy_parts(expected).is_some())
        {
            let (a, e) = (self.show(actual), self.show(expected));
            let (one_shot, reusable) =
                if self.eff_parts(expected).is_some() || self.lazy_parts(expected).is_some() {
                    ("one-shot computation", "reusable computation")
                } else {
                    ("one-shot closure", "reusable function")
                };
            self.error(
                codes::T108,
                span,
                format!("{one_shot} `{a}` cannot be used where a {reusable} `{e}` is expected"),
            );
            true
        } else {
            false
        }
    }
}
