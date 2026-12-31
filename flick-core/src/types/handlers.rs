//! Constructs that move code to another stage or change what its calls
//! need: `task` defers its body, `try … with` removes the errors its handlers
//! cover completely, and `provide` removes the services a layer builds while
//! adding what building it needs.

use crate::types::Elem;
use std::collections::HashMap;
use std::mem;
use std::slice;

use super::effects::Site;
use super::env::{Form, Found};
use super::gadt::columns::Coverage;
use super::handle::{
    Handled, arm_pattern, failed_pattern, operation_path, or_alternatives, unwrap_as_outer,
    unwrap_paren_pattern,
};
use super::infer::eff;
use super::mutation::Binding;
use super::patterns::{Pat, is_pattern};
use super::services::Operation;
use super::ty::{Effects, Norm, Row, Type, Written, without};
use super::typing::Ref;
use super::{Checker, Local};
use crate::diagnostics::{Diagnostic, Edit, codes};
use crate::iface::{Entity, Namespace};
use crate::source::{FileId, Span};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::Lang;

impl Checker<'_> {
    /// `task { body }`: the body runs when the `Eff` is awaited, so its calls
    /// count against the rows of the `Eff`, not against the enclosing stage.
    pub fn task(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        match node.nodes().next() {
            Some(body) => self.deferred(node, body, expected),
            None => Type::Error,
        }
    }

    /// The `Eff` of `body`, checked as the body of a task that `node` stands
    /// for: `task { body }`, or an argument passed unstarted.
    pub fn deferred(&mut self, node: &Node, body: &Node, expected: Option<&Type>) -> Type {
        let saved = mem::take(&mut self.cx.runtime);
        let perf_mark = self.cx.performed.len();
        let (uses, locals) = (self.uses_mark(), self.cx.locals.len());
        let parts = expected.and_then(|t| Some((t.clone(), self.eff_parts(t)?)));
        let (mut stage, result) = match parts {
            Some((expected, (services, errors, result))) => {
                // the services of an `Eff` written as a type: a fix adds to them there
                let written = self.local_place_at(&services, self.span(node));
                let site = Site::Expected(expected, written);
                (self.bounded_stage(services, errors, site), Some(result))
            }
            None => (self.open_stage(), None),
        };
        self.live_bound(&mut stage, expected);
        let owner_mark = self.typing.owner_stack.len();
        self.enter_owner_stage(
            super::StageKey::Task { node: node.range() },
            stage.services.clone(),
        );
        let outer = mem::replace(&mut self.cx.stage, stage);
        self.enter_apart(super::mutation::Apart::Task);
        let is_lazy =
            node.kind == K::LazyExpr || (node.kind == K::LetDecl && node.has_token(K::LazyKw));
        let barrier = if is_lazy {
            super::regions::DeferBarrier::Lazy
        } else {
            super::regions::DeferBarrier::Task
        };
        let expecting_once = mem::take(&mut self.cx.ownership.expecting_once);
        let expected_once = is_lazy || expecting_once;
        let has_expected_reusable = !is_lazy && !expected_once && expected.is_some();
        self.ownership_enter_closure(locals, expected_once, has_expected_reusable);
        self.cx
            .regions
            .defer_owners
            .push(super::regions::DeferOwner::Barrier(barrier));
        let result = match result {
            Some(result) => {
                self.check(body, &result);
                result
            }
            None => self.infer(body),
        };
        self.cx.regions.defer_owners.pop();
        self.leave_apart();
        self.typing.owner_stack.truncate(owner_mark);
        let inner = mem::replace(&mut self.cx.stage, outer);
        self.cx.runtime = saved;
        self.cx.performed.truncate(perf_mark);
        let span = self.span(node);
        let wrap_once = self.ownership_leave_deferred(
            is_lazy,
            &result,
            expected.is_some(),
            expecting_once,
            span,
        );
        let held = self.held_since(uses, locals);
        let ty = eff(inner.services, inner.errors, result);
        let ty = self.close_over(ty, held, expected.cloned(), "task", span);
        if wrap_once { self.wrap_once(ty) } else { ty }
    }

    /// `try body with | E p -> handler …`. An error leaves the row only when
    /// an arm without a guard matches every value of it; a variable or `_`
    /// matches every error, as a value of `Errors e`. The handlers run at the
    /// enclosing stage, so what they need is added there. With arms for
    /// operations (`handle.rs`), an effect leaves the row of the body when
    /// arms without a guard cover all its operations; the body's other
    /// calls of it go on to the enclosing stage.
    #[allow(clippy::too_many_lines)]
    pub fn try_expr(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let ty = expected.cloned().unwrap_or_else(|| self.fresh());
        let arms: Vec<&Node> = node.nodes().filter(|n| n.kind == K::MatchArm).collect();
        let effects = self.handles_effects(&arms);
        let span = self.keyword_span(node, K::TryKw);
        if effects && !self.runtime_allowed(span) {
            // Sync-only stage cannot install an effect handler
        }
        if self.cx.stage.pure.is_some() {
            self.cx.stage.storage.at_once = true;
        }
        // each arm for an operation, its effect resolved before the body is checked
        let mut handled = Vec::new();
        let operations: Vec<Option<(usize, Operation)>> = arms
            .iter()
            .map(|arm| {
                let pattern = arm_pattern(arm)?;
                let (qualifier, name) = operation_path(pattern, self.text)?;
                let at = self.name_span(pattern);
                Some(self.handled_operation(&mut handled, (&qualifier, &name, at)))
            })
            .map(Option::flatten)
            .collect();
        let value = if arms.iter().any(|a| a.has_token(K::ReturnKw)) {
            self.fresh()
        } else {
            ty.clone()
        };
        let raised = self.store.fresh_error_row();
        let needed = effects.then(|| self.fresh());
        let mut stage = self.cx.stage.clone();
        (
            stage.errors,
            stage.error_site,
            stage.in_result,
            stage.returns,
        ) = (raised.clone(), None, false, None);
        if let Some(needed) = &needed {
            stage.services = needed.clone();
        }
        // what this handler catches stays below the `tail` arm around it
        if let Some(allowed) = &mut stage.tail_arm {
            allowed.extend(handled.iter().map(Handled::row));
        }
        let outer = mem::replace(&mut self.cx.stage, stage);
        let tracks_continuation = effects
            && operations.iter().flatten().any(|(_, op)| {
                matches!(
                    op.class,
                    super::services::OpClass::Control | super::services::OpClass::Abort
                )
            });
        if effects {
            let labels = handled.iter().map(|h: &Handled| h.label.clone()).collect();
            self.enter_provide(node, span, labels, false);
        }
        if tracks_continuation {
            self.ownership_enter_try(self.cx.locals.len());
        }
        let before_proof = self.proof_snapshot();
        let perf_mark = self.cx.performed.len();
        let try_body = node.nodes().next();
        if let Some(body) = try_body {
            self.check(body, &value);
        }
        self.proof_restore(before_proof);
        if let Some(body) = try_body {
            self.proof_invalidate_assigned_in(body);
        }
        let arm_proof = self.proof_snapshot();
        let body_performed = self.cx.performed.split_off(perf_mark);
        let live_obligations = if tracks_continuation {
            self.ownership_leave_try()
        } else {
            Vec::new()
        };
        if effects {
            self.leave_provide();
        }
        let inner = mem::replace(&mut self.cx.stage, outer);
        self.cx.stage.runtime |= inner.runtime;
        self.cx.stage.direct_runtime |= inner.direct_runtime;
        self.cx
            .stage
            .runtime_call_ranges
            .extend(inner.runtime_call_ranges);
        self.cx.stage.calls = inner.calls;
        // a local stage handles its errors on the runtime, at once
        let local = self.in_local_stage();
        self.cx.stage.storage.at_once |= inner.storage.at_once || local;
        self.cx
            .stage
            .storage
            .pending_at_once
            .extend(inner.storage.pending_at_once);
        let mut errors = Caught::default();
        // the handlers run in a JS function of their own
        let returns = self.cx.stage.returns.take();
        let region = self.enter_resume(node, span, &operations);
        let mut returned = false;
        for (arm, operation) in arms.iter().zip(&operations) {
            if let Some((index, op)) = operation {
                let covers = self.check_operation_arm(
                    arm,
                    &handled[*index],
                    op,
                    &ty,
                    region.as_ref(),
                    &live_obligations,
                );
                if covers {
                    handled[*index].covered.push(op.name.clone());
                }
            } else if arm.has_token(K::ReturnKw) {
                self.proof_restore(arm_proof);
                let (pat, guarded, span) = self.arm(arm, &value, &ty);
                if returned || guarded || !self.covers_all(&pat) {
                    self.error(
                        codes::E015,
                        span,
                        "a handler has one `return` arm, without a guard, and it matches every value of the body".to_owned(),
                    );
                }
                returned = true;
            } else if arm_pattern(arm).is_some_and(|p| operation_path(p, self.text).is_some()) {
                self.proof_restore(arm_proof);
                self.unknown_operation_arm(arm, &ty);
            } else {
                self.proof_restore(arm_proof);
                self.error_arm(arm, &raised, &ty, &mut errors, ErrorArmMode::Try);
            }
        }
        self.proof_restore(before_proof);
        self.proof_invalidate_assigned_in(node);
        if region.is_some() {
            self.leave_resume(&ty, node);
        }
        self.cx.stage.returns = returns;
        if !errors.all {
            let handled_err: Vec<Elem> = errors.handled.iter().map(|(l, _)| l.clone()).collect();
            let residual_err = without(raised.clone(), &handled_err);
            self.cx.performed.push((Type::empty_row(), residual_err));
            self.unhandled_errors(&raised, errors.handled, span);
        }
        if let Some(needed) = needed {
            let covered: Vec<Elem> = handled
                .iter()
                .filter(|h| h.complete())
                .map(|h| h.label.clone())
                .collect();
            for (svcs, _) in body_performed {
                let svcs = if covered.is_empty() {
                    svcs
                } else {
                    without(svcs, &covered)
                };
                self.cx.performed.push((svcs, Type::empty_row()));
            }
            self.live_install(handled.iter().map(|h| &h.entry), span);
            self.handled_row(&needed, &handled, span);
        } else {
            for (svcs, _) in body_performed {
                self.cx.performed.push((svcs, Type::empty_row()));
            }
        }
        ty
    }

    fn check_operation_arm(
        &mut self,
        arm: &Node,
        handled: &Handled,
        op: &Operation,
        ty: &Type,
        region: Option<&Type>,
        live_obligations: &[super::ownership::LiveObligation],
    ) -> bool {
        self.enter_apart(super::mutation::Apart::HandlerArm);
        self.cx
            .regions
            .defer_owners
            .push(super::regions::DeferOwner::Barrier(
                super::regions::DeferBarrier::HandlerArm,
            ));
        let mark = self.cx.locals.len();
        let is_abort = op.class == super::services::OpClass::Abort;
        self.ownership_enter_closure(mark, is_abort, !is_abort);
        let covers = self.operation_arm(arm, handled, op, ty, region, live_obligations);
        let _ = self.ownership_leave_closure(self.span(arm));
        self.cx.regions.defer_owners.pop();
        self.leave_apart();
        covers
    }

    fn unhandled_errors(&mut self, raised: &Type, mut handled: Vec<(Elem, Type)>, span: Span) {
        // local code that leaves no error stays local; the row without a tail
        // makes any other error a diagnostic, not a lost one
        let settled = self.cx.stage.storage.required.is_some() && self.settles(raised, &handled);
        let tail = (!settled).then(|| Box::new(self.cx.stage.errors.clone()));
        Row::sort_entries(&mut handled);
        let rest = Type::Row(Row {
            entries: handled,
            tail,
            ..Row::default()
        });
        let site = self.cx.stage.error_site.unwrap_or(self.cx.stage.site);
        self.sub_row(raised, &rest, site, span, true);
    }

    /// Whether `handled` takes every error of `raised`, the row of a body
    /// already checked: the errors of each step in it are known.
    fn settles(&self, raised: &Type, handled: &[(Elem, Type)]) -> bool {
        let taken = |row: &Norm| {
            (row.entries.iter()).all(|(l, _)| handled.iter().any(|(taken, _)| taken == l))
        };
        let row = self.store.normalize(raised);
        taken(&row)
            && self.cx.subrows.iter().filter(|c| c.errors).all(|c| {
                let step = self.store.normalize(&c.actual);
                let into = self.store.normalize(&c.declared).tails;
                (step.tails.is_empty() && taken(&step))
                    || !row.tails.iter().any(|tail| into.contains(tail))
            })
    }

    /// The services `needed` by the body of a handler of `handled`: those
    /// it covers, besides the enclosing stage's; an effect it does not
    /// cover is also the enclosing stage's, for the operations without arms.
    fn handled_row(&mut self, needed: &Type, handled: &[Handled], span: Span) {
        let mut entries: Vec<(Elem, Type)> = handled
            .iter()
            .map(|h| (h.label.clone(), h.entry.clone()))
            .collect();
        Row::sort_entries(&mut entries);
        let partial: Vec<(Elem, Type)> = handled
            .iter()
            .filter(|h| !h.complete())
            .map(|h| (h.label.clone(), h.entry.clone()))
            .collect();
        if !partial.is_empty() {
            let row = Type::Row(Row::closed(partial));
            self.perform(&row, &Type::empty_row(), span);
        }
        // an effect with arguments is answered by its name: the body may need
        // no other instance of it, which only the outside could give
        let instances: Vec<Elem> = (handled.iter())
            .filter(|h| h.label.is_instance(&h.entry))
            .map(|h| h.label.clone())
            .collect();
        let tail = self.cx.stage.services.clone();
        let tail = if instances.is_empty() {
            tail
        } else {
            without(tail, &instances)
        };
        let rest = Type::Row(Row {
            entries,
            tail: Some(Box::new(tail)),
            ..Row::default()
        });
        let site = self.cx.stage.site;
        self.sub_row(needed, &rest, site, span, false);
    }
}

include!("handlers/catch.rs");
include!("handlers/errors.rs");
include!("handlers/layer_run.rs");
include!("handlers/providing.rs");
include!("handlers/result.rs");

impl Checker<'_> {
    /// The row label of a type declared with `type error`.
    pub fn error_label(&self, ty: &Type) -> Option<Elem> {
        match ty.spine().0 {
            Type::Con { module, name }
                if matches!(
                    self.env.type_def(module, name).map(|d| &d.form),
                    Some(Form::Error)
                ) =>
            {
                Some(Elem::Named(format!("{module}.{name}")))
            }
            _ => None,
        }
    }

    fn keyword_span(&self, node: &Node, keyword: K) -> Span {
        if let Some(t) = node.child_tokens().find(|t| t.kind == keyword) {
            return self.token_span(t);
        }
        // After a comma there is no repeated `provide`. Point to that
        // provider alone, without the following providers or shared body.
        if keyword == K::ProvideKw
            && let Some(head) = node.nodes().next()
        {
            return self.span(head);
        }
        self.span(node)
    }
}

/// The errors the arms of a `try` catch: by label, or all of them.
#[derive(Default)]
struct Caught {
    handled: Vec<(Elem, Type)>,
    /// Prior unguarded patterns per error label, for `FLICK-T010` redundancy
    /// checks only (separate partial arms still do not merge for row subtraction).
    prior_rows: HashMap<Elem, (Type, Vec<Vec<Pat>>)>,
    all: bool,
}

/// A handler pattern that matches every error: a variable or `_`, maybe in
/// parentheses or annotated.
fn catch_all(pattern: &Node) -> bool {
    match pattern.kind {
        K::VarPat | K::WildcardPat => true,
        K::ParenPat | K::AnnotPat | K::AsPat => pattern
            .nodes()
            .find(|n| is_pattern(n.kind))
            .is_some_and(catch_all),
        _ => false,
    }
}

#[cfg(test)]
#[path = "handlers/tests.rs"]
mod tests;
