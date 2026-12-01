//! `fun`: a function of its parameters.

use std::iter;

use super::{Lower, types};
use crate::ir::{Expr, ExprKind, Lit, Param, Stage};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{StageKey, is_pattern};

impl Lower<'_> {
    /// `fun params -> body`.
    pub(super) fn lambda(&mut self, node: &Node, children: &[&Node]) -> Expr {
        let span = self.span(node);
        let params: Vec<&Node> = children
            .iter()
            .copied()
            .filter(|n| is_pattern(n.kind))
            .collect();
        let Some(body) = children.iter().find(|n| n.kind == K::Block) else {
            return Expr::new(ExprKind::Lit(Lit::Unit), span);
        };
        let stages = self.typing.stages.get(&node.range()).cloned();
        self.function(&params, body, stages, span)
    }

    pub(super) fn function(
        &mut self,
        params: &[&Node],
        body: &Node,
        stages: Option<Vec<Stage>>,
        span: Span,
    ) -> Expr {
        self.function_with(params, |l| l.expr(body), stages, span)
    }

    /// [`Self::function`] whose body `body` lowers, with the parameters in
    /// scope.
    pub(super) fn function_with(
        &mut self,
        params: &[&Node],
        body: impl FnOnce(&mut Self) -> Expr,
        stages: Option<Vec<Stage>>,
        span: Span,
    ) -> Expr {
        let mark = self.scope.len();
        let stages = stages.unwrap_or_default();
        let key = (span.start, span.end);
        for index in 0..params.len() {
            self.register_owner_entry(StageKey::Arrow { node: key, index });
        }
        let params: Vec<_> = params
            .iter()
            .zip(stages.iter().copied().chain(iter::repeat(Stage::Pure)))
            .map(|(p, stage)| {
                let (pat, binder_types) = self.pattern_typed(p);
                Param {
                    pat,
                    stage,
                    ty: self.ir_type(p.range()),
                    binder_types,
                }
            })
            .collect();
        let body = body(self);
        self.scope.truncate(mark);
        self.lambda_of(params, body, span)
    }

    /// The lambda of `params` and `body`, the function at `span`, with the
    /// owner entries its stages registered.
    pub(super) fn lambda_of(&mut self, params: Vec<Param>, mut body: Expr, span: Span) -> Expr {
        let key = (span.start, span.end);
        let entries = (0..params.len()).any(|index| {
            self.entry_owners
                .contains_key(&StageKey::Arrow { node: key, index })
        });
        if entries {
            for (index, param) in params.into_iter().enumerate().rev() {
                body = self.owner_entry(StageKey::Arrow { node: key, index }, body);
                let single = vec![param];
                let ty = types::lambda_type(&single, &body);
                body = Expr::with_ty(
                    ExprKind::Lambda {
                        params: single,
                        body: Box::new(body),
                    },
                    span,
                    ty,
                );
            }
            body
        } else {
            let ty = types::lambda_type(&params, &body);
            Expr::with_ty(
                ExprKind::Lambda {
                    params,
                    body: Box::new(body),
                },
                span,
                ty,
            )
        }
    }
}
