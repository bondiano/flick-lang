//! Settlement of deferred ownership checks into `FLICK-T106`..`FLICK-T110`
//! diagnostics.

use std::mem;

use super::{DiscardReason, Lender, MoveErrorReason, OwnershipCheck, ResumeViolation};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::Span;
use crate::types::Checker;
use crate::types::classes::{Dict, Outcome};
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;

impl Checker<'_> {
    /// Returns true when `ty` is already definitively known to lack `Dup`
    /// under the current givens (i.e. `Outcome::Missing`, not `Stuck`).
    pub(in crate::types) fn definitely_not_dup(&mut self, ty: &Type) -> bool {
        if lang::module_of(Lang::Dup).is_none() {
            return false;
        }
        let zonked = self.zonk(ty);
        if matches!(zonked, Type::Error) {
            return false;
        }
        let givens = self.ownership_givens(&self.classes.givens.clone());
        matches!(
            self.check_ownership(&zonked, &givens, Lang::Dup, &mut Vec::new(), 0),
            Outcome::Missing(..)
        )
    }

    pub(in crate::types) fn ownership_givens(&self, raw: &[Type]) -> Vec<(Type, Dict)> {
        raw.iter()
            .map(|g| {
                let z = self.zonk(g);
                let shown = self.show_exact(&z);
                (z, Dict::Given(shown))
            })
            .collect()
    }

    /// Resolves all deferred ownership checks for the current item, emitting
    /// `FLICK-T106`..`FLICK-T110` for any missing `Dup` or `Discard` permission.
    #[allow(clippy::too_many_lines)]
    pub(in crate::types) fn settle_ownership(&mut self) {
        self.settle_owned_forms();
        if lang::module_of(Lang::Dup).is_none() || lang::module_of(Lang::Discard).is_none() {
            self.cx.ownership.checks.clear();
            return;
        }
        let checks = mem::take(&mut self.cx.ownership.checks);
        for check in checks {
            match check {
                OwnershipCheck::UseAfterMove {
                    name,
                    ty,
                    bound_at,
                    first_move,
                    second_use,
                    reason,
                    givens,
                } => {
                    let ty = self.zonk(&ty);
                    let givens = self.ownership_givens(&givens);
                    if let Outcome::Missing(_, detail) =
                        self.check_ownership(&ty, &givens, Lang::Dup, &mut Vec::new(), 0)
                    {
                        let shown = self.show(&ty);
                        let suffix = detail.map_or_else(String::new, |d| format!(": {d}"));
                        let (message, related) = match reason {
                            MoveErrorReason::Moved => (
                                format!(
                                    "`{name}` of type `{shown}` was already moved and cannot be used again{suffix}"
                                ),
                                Some((first_move, "value moved here")),
                            ),
                            MoveErrorReason::Loop => (
                                format!(
                                    "cannot move `{name}` of type `{shown}` inside a loop; it may run more than once{suffix}"
                                ),
                                None,
                            ),
                            MoveErrorReason::Lent(Lender::ForeignCall) => (
                                format!(
                                    "`{name}` is lent to a foreign call: it cannot be used, moved or lent again until the call returns"
                                ),
                                Some((first_move, "the loan starts here")),
                            ),
                            MoveErrorReason::Lent(_) => (
                                format!(
                                    "`{name}` is lent to a callback: it cannot be used, moved or lent again until the callback returns"
                                ),
                                Some((first_move, "the loan starts here")),
                            ),
                            MoveErrorReason::ErrdeferRace => (
                                format!(
                                    "cannot run a fallible or runtime effect after moving `{name}` of type `{shown}` while `errdefer` holds abnormal cleanup{suffix}"
                                ),
                                Some((first_move, "captured by `errdefer` here")),
                            ),
                            MoveErrorReason::CompetingCleanup => (
                                format!(
                                    "`{name}` of type `{shown}` is already captured by an active cleanup handler in this scope{suffix}"
                                ),
                                Some((first_move, "cleanup registered here")),
                            ),
                            MoveErrorReason::AsPatternAlias => (
                                format!(
                                    "cannot bind `{name}` of type `{shown}` inside an `as` pattern without `Dup`: the `as` alias also owns the whole value{suffix}"
                                ),
                                Some((first_move, "inner binder extracted here")),
                            ),
                        };
                        let code = match reason {
                            MoveErrorReason::Lent(Lender::Lease) => codes::T135,
                            MoveErrorReason::Lent(_) => codes::T119,
                            _ => codes::T106,
                        };
                        let mut diag = Diagnostic::error(code, message, second_use);
                        if let Some((span, label)) = related {
                            diag = diag.with_related(span, label);
                        }
                        if let Some(at) = bound_at {
                            diag = diag.with_related(at, format!("`{name}` bound here"));
                        }
                        self.diagnostics.push(diag);
                    }
                }
                OwnershipCheck::UnconsumedLinear {
                    name,
                    ty,
                    bound_at,
                    exit_span,
                    reason,
                    other_branch_move,
                    givens,
                } => {
                    let ty = self.zonk(&ty);
                    let givens = self.ownership_givens(&givens);
                    if let Outcome::Missing(_, detail) =
                        self.check_ownership(&ty, &givens, Lang::Discard, &mut Vec::new(), 0)
                    {
                        let shown = self.show(&ty);
                        let suffix = detail.map_or_else(String::new, |d| format!(": {d}"));
                        let message = match (&name, reason) {
                            (Some(n), DiscardReason::ScopeExit) => format!(
                                "linear value `{n}` of type `{shown}` is not consumed before leaving scope{suffix}"
                            ),
                            (Some(n), DiscardReason::OverwriteMut) => format!(
                                "cannot overwrite unconsumed linear variable `{n}` of type `{shown}`{suffix}"
                            ),
                            (Some(n), DiscardReason::BranchJoin) => format!(
                                "linear value `{n}` of type `{shown}` is moved on one branch but left unconsumed on another{suffix}"
                            ),
                            (Some(n), DiscardReason::EarlyExit) => format!(
                                "linear value `{n}` of type `{shown}` would be dropped by early exit{suffix}"
                            ),
                            (_, DiscardReason::WildcardPattern) => format!(
                                "wildcard pattern `_` cannot discard linear value of type `{shown}`{suffix}"
                            ),
                            (_, DiscardReason::OmittedRecordFields) => format!(
                                "record pattern omits linear field(s) of type `{shown}`{suffix}"
                            ),
                            (_, DiscardReason::OmittedLetElse) => format!(
                                "`let ... else` fallback discards linear payload of type `{shown}`{suffix}"
                            ),
                            (_, DiscardReason::OverwriteStorageField) => format!(
                                "overwriting mutable field discards linear value of type `{shown}`{suffix}"
                            ),
                            (_, DiscardReason::ProjectRecord) => format!(
                                "field projection discards remaining linear field(s) of type `{shown}`{suffix}"
                            ),
                            (Some(n), DiscardReason::LazyCapture) => format!(
                                "`lazy` captures linear value `{n}` of type `{shown}` which would be discarded if never forced{suffix}"
                            ),
                            (_, DiscardReason::LazyCapture) => format!(
                                "`lazy` captures linear value of type `{shown}` which would be discarded if never forced{suffix}"
                            ),
                            (_, DiscardReason::Lent) => format!(
                                "a foreign function with `retention call` only borrows this value of type `{shown}`: bind it to a name, lend it in a direct call, and consume it afterwards{suffix}"
                            ),
                            (None, _) => format!(
                                "linear value of type `{shown}` cannot be implicitly discarded{suffix}"
                            ),
                        };
                        let mut diag = Diagnostic::error(codes::T107, message, exit_span);
                        if let Some(moved) = other_branch_move {
                            diag = diag.with_related(moved, "moved on this branch");
                        }
                        if let Some(at) = bound_at {
                            let label = name.as_deref().map_or_else(
                                || "bound here".to_owned(),
                                |n| format!("`{n}` bound here"),
                            );
                            diag = diag.with_related(at, label);
                        }
                        self.diagnostics.push(diag);
                    }
                }
                OwnershipCheck::OnceClosureAsReusable {
                    name,
                    ty,
                    bound_at,
                    closure_span,
                    use_span,
                    givens,
                } => {
                    let ty = self.zonk(&ty);
                    let givens = self.ownership_givens(&givens);
                    if let Outcome::Missing(_, detail) =
                        self.check_ownership(&ty, &givens, Lang::Dup, &mut Vec::new(), 0)
                    {
                        let shown = self.show(&ty);
                        let suffix = detail.map_or_else(String::new, |d| format!(": {d}"));
                        let message = format!(
                            "closure captures `{name}` of type `{shown}` and can only run once (`Once`), not as a reusable function{suffix}"
                        );
                        let mut diag = Diagnostic::error(codes::T108, message, closure_span)
                            .with_related(use_span, format!("`{name}` captured here"));
                        if let Some(at) = bound_at {
                            diag = diag.with_related(at, format!("`{name}` bound here"));
                        }
                        self.diagnostics.push(diag);
                    }
                }
                OwnershipCheck::SharedStorageRead {
                    field,
                    ty,
                    span,
                    givens,
                } => {
                    let ty = self.zonk(&ty);
                    let givens = self.ownership_givens(&givens);
                    if let Outcome::Missing(_, detail) =
                        self.check_ownership(&ty, &givens, Lang::Dup, &mut Vec::new(), 0)
                    {
                        let shown = self.show(&ty);
                        let suffix = detail.map_or_else(String::new, |d| format!(": {d}"));
                        let message = format!(
                            "cannot read non-duplicable field `{field}` of type `{shown}` from mutable or shared storage{suffix}"
                        );
                        self.diagnostics
                            .push(Diagnostic::error(codes::T109, message, span));
                    }
                }
                OwnershipCheck::ContinuationViolation {
                    name,
                    ty,
                    bound_at,
                    arm_span,
                    op_span,
                    kind,
                    givens,
                } => {
                    let ty = self.zonk(&ty);
                    let givens = self.ownership_givens(&givens);
                    let class = match kind {
                        ResumeViolation::DuplicateResume(..) => Lang::Dup,
                        ResumeViolation::DropResume | ResumeViolation::AbortLive => Lang::Discard,
                    };
                    if let Outcome::Missing(_, detail) =
                        self.check_ownership(&ty, &givens, class, &mut Vec::new(), 0)
                    {
                        let shown = self.show(&ty);
                        let suffix = detail.map_or_else(String::new, |d| format!(": {d}"));
                        let (span, message, extra) = match kind {
                            ResumeViolation::DuplicateResume(first, second) => (
                                second,
                                format!(
                                    "calling `resume` more than once duplicates live `{name}` of type `{shown}`{suffix}"
                                ),
                                Some((first, "first `resume` here")),
                            ),
                            ResumeViolation::DropResume => (
                                arm_span,
                                format!(
                                    "handler arm drops `resume` while linear `{name}` of type `{shown}` is live{suffix}"
                                ),
                                None,
                            ),
                            ResumeViolation::AbortLive => (
                                arm_span,
                                format!(
                                    "`abort` handler skips live linear `{name}` of type `{shown}`{suffix}"
                                ),
                                None,
                            ),
                        };
                        let mut diag = Diagnostic::error(codes::T110, message, span)
                            .with_related(op_span, "effect performed while value is live");
                        if let Some((s, msg)) = extra {
                            diag = diag.with_related(s, msg);
                        }
                        if let Some(at) = bound_at {
                            diag = diag.with_related(at, format!("`{name}` bound here"));
                        }
                        self.diagnostics.push(diag);
                    }
                }
            }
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
