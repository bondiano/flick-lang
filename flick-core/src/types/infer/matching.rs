//! Branch checking shared by explicit matches and clause functions.

use std::mem;

use crate::diagnostics::{Severity, codes};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::{clause_arity, clause_parameters};
use crate::types::Checker;
use crate::types::effects::{Site, Stage};
use crate::types::handle::failed_pattern;
use crate::types::lang::Lang;
use crate::types::mutation::Binding;
use crate::types::patterns::{Pat, is_pattern};
use crate::types::ty::Type;
use crate::types::typing::range;

impl Checker<'_> {
    /// The implicit parameters form the subject matched inside the final
    /// stage. Their types come from the same arrows as an explicit lambda.
    pub(super) fn clause_function(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let params = vec![None; clause_arity(node)];
        let mut open = self.open_function(&params, expected, node);
        if open
            .stages
            .iter()
            .any(|(ty, _)| matches!(self.whnf(ty), Type::Erased(_)))
        {
            self.error(
                codes::T111,
                self.span(node),
                "an `erased` parameter must be bound by an explicit parameter, not a clause function",
            );
        }
        let values = clause_parameters(node)
            .zip(&open.stages)
            .map(|(anchor, (ty, _))| {
                let span = self.token_span(anchor);
                let ty = self.instantiate(ty, span);
                let ty = self.value_bound(ty);
                self.note_type(span, &ty);
                ty
            })
            .collect::<Vec<_>>();
        let scrutinee = match values.as_slice() {
            [] => Type::Error,
            [one] => one.clone(),
            _ => {
                let tuple = Type::Tuple(values);
                self.data_value(&tuple, self.captures_of(&tuple))
            }
        };
        let expected = open.rest.take();
        let result = self.match_arms(node, &scrutinee, expected.as_ref());
        self.close_function(open, result, node)
    }

    pub(super) fn match_expr(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let mut nodes = node.nodes();
        let Some(scrutinee_node) = nodes.next() else {
            return self.match_arms(node, &Type::Error, expected);
        };
        if self.erased_local(scrutinee_node).is_some() {
            return self.check_erased_match(node, scrutinee_node, expected);
        }
        let scrutinee = self.infer(scrutinee_node);
        self.match_arms(node, &scrutinee, expected)
    }

    /// Check all the written arms against a single subject, including the
    /// implicit product of arguments in a clause function.
    pub(in crate::types) fn match_arms(
        &mut self,
        node: &Node,
        scrutinee: &Type,
        expected: Option<&Type>,
    ) -> Type {
        let result = expected.cloned().unwrap_or_else(|| self.fresh());
        let errors = self.diagnostics.len();
        // an inferred `match` takes the type of its first arm
        let open = expected.is_none();
        let mut first = None;
        let mut arms = Vec::new();
        let before_ownership = self.ownership_snapshot();
        let before_proof = self.proof_snapshot();
        let mut arm_snapshots = Vec::new();
        let mut arm_proofs = Vec::new();
        let outer = self.error_rows.replace(Vec::new());
        let subject = (node.kind == K::MatchExpr)
            .then(|| node.nodes().next())
            .flatten();
        let local = subject.and_then(|s| self.variant_local(s));
        for arm in node.nodes().filter(|n| n.kind == K::MatchArm) {
            self.ownership_restore(&before_ownership);
            self.proof_restore(&before_proof);
            let since = self.diagnostics.len();
            let arm_info = self.check_arm(
                arm,
                scrutinee,
                &result,
                node.kind == K::ClauseFunExpr,
                local,
            );
            if !self.typing.dead_arms.contains(&range(self.span(arm))) {
                arm_snapshots.push(self.ownership_snapshot());
                arm_proofs.push(self.proof_snapshot());
            }
            arms.push(arm_info);
            let body = arm
                .nodes()
                .find(|n| n.kind == K::Block)
                .map(|b| self.span(b));
            match first {
                Some(first) if open => self.explain_since(since, &result, first, &|t| {
                    format!("the first arm has type `{t}`")
                }),
                Some(_) => {}
                None => first = body,
            }
        }
        if !arm_snapshots.is_empty() {
            self.ownership_join_branches(&before_ownership, &arm_snapshots, self.span(node));
        }
        if arm_proofs.is_empty() {
            self.proof_restore(&before_proof);
        } else {
            self.proof_join_branches(&before_proof, &arm_proofs);
        }
        let rows = mem::replace(&mut self.error_rows, outer).unwrap_or_default();
        self.close_error_rows(rows, &arms, scrutinee);
        // an error in an arm makes its patterns unreliable; a warning does
        // not, and must not let a `match` that misses a value through
        if !self.diagnostics[errors..]
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            let domain = subject.and_then(|s| self.variant_domain(s, scrutinee));
            self.exhaustive(
                node,
                &arms,
                scrutinee,
                domain.as_ref().unwrap_or(&Pat::Wild),
            );
        }
        result
    }

    /// One `| pattern [when guard] -> body`; its pattern and whether it is guarded.
    pub fn arm(&mut self, arm: &Node, scrutinee: &Type, result: &Type) -> (Pat, bool, Span) {
        self.check_arm(arm, scrutinee, result, false, None)
    }

    fn check_arm(
        &mut self,
        arm: &Node,
        scrutinee: &Type,
        result: &Type,
        pure_guard: bool,
        subject: Option<u32>,
    ) -> (Pat, bool, Span) {
        let mark = self.cx.locals.len();
        let mut pat = Pat::Wild;
        let mut guarded = false;
        let mut span = self.span(arm);
        let erased_arm = mem::replace(&mut self.cx.erased.match_arm, false);
        let frame = self.enter_arm();
        // only the pattern of a `match` arm tells the rows it meets
        let mut rows = self.error_rows.take();
        let mut saved_variant = None;
        for child in arm.nodes() {
            // an arm that matches nothing is not checked: its patterns contradict
            if self.gadt.dead {
                break;
            }
            match child.kind {
                K::Guard => {
                    guarded = true;
                    if let Some(condition) = child.nodes().next() {
                        let outer = pure_guard.then(|| {
                            let reason = "a function clause guard must be pure".to_owned();
                            let mut guard_stage = Stage::pure(reason.clone());
                            self.sites.push(Site::Pure {
                                name: None,
                                reason,
                                in_mut: false,
                                arrow: None,
                            });
                            guard_stage.site = self.sites.len() - 1;
                            guard_stage.storage = self.cx.stage.storage.clone();
                            mem::replace(&mut self.cx.stage, guard_stage)
                        });
                        self.check(condition, &Type::lang(Lang::Bool));
                        if let Some(outer) = outer {
                            self.cx.stage = outer;
                        }
                    }
                }
                K::Block => self.check(child, result),
                kind if is_pattern(kind) => {
                    let child = failed_pattern(child, self.text).unwrap_or(child);
                    span = self.span(child);
                    self.error_rows = rows.take();
                    let locals_before = self.cx.locals.len();
                    pat = self.bind_arm_pattern(child, scrutinee);
                    saved_variant = self.enter_variant(child, &pat, subject);
                    if erased_arm {
                        for local in &mut self.cx.locals[locals_before..] {
                            local.binding = Binding::Erased;
                        }
                    }
                    rows = self.error_rows.take();
                }
                _ => {}
            }
        }
        self.leave_variant(saved_variant);
        self.cx.erased.match_arm = erased_arm;
        self.error_rows = rows;
        if self.leave_arm(frame) {
            self.typing.dead_arms.insert(range(self.span(arm)));
        } else {
            self.ownership_leave_locals(mark, self.span(arm));
        }
        self.cx.locals.truncate(mark);
        (pat, guarded, span)
    }
}
