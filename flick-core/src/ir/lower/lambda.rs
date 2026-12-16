//! `fun`: a function of its parameters.

use std::iter;

use flick_ir::{IrType, TypeRef};

use super::{Lower, types};
use crate::ir::{Expr, ExprKind, Lit, Param, Pat, Stage};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::patterns::clause_arity;
use crate::types::{Range, StageKey, is_pattern};

impl Lower<'_> {
    /// The `n` parameters of the function the checker typed at `key`, as
    /// hidden locals with their types and stages.
    pub(super) fn hidden_params(
        &mut self,
        key: Range,
        n: usize,
        prefix: &str,
    ) -> (Vec<Param>, Option<TypeRef>) {
        let mut ty = self.ir_type(key);
        let stages = self.typing.stages.get(&key).cloned().unwrap_or_default();
        let params = (0..n)
            .map(|i| {
                self.register_owner_entry(StageKey::Arrow {
                    node: key,
                    index: i,
                });
                let mut arrow = ty.as_deref();
                while let Some(IrType::Forall { body, .. }) = arrow {
                    arrow = Some(body);
                }
                let (param, rest) = match arrow {
                    Some(IrType::Fun { param, result, .. }) => {
                        (Some(param.clone()), Some(result.clone()))
                    }
                    _ => (None, None),
                };
                ty = rest;
                let name = self.hidden(prefix);
                Param {
                    binder_types: param.iter().map(|t| (name.clone(), t.clone())).collect(),
                    pat: Pat::Bind(name),
                    stage: stages.get(i).copied().unwrap_or(Stage::Pure),
                    ty: param,
                }
            })
            .collect();
        (params, ty)
    }

    /// Match all supplied arguments inside the final stage of the curried function.
    pub(super) fn clause_fun(&mut self, node: &Node) -> Expr {
        let span = self.span(node);
        let (params, result) = self.hidden_params(node.range(), clause_arity(node), "$clause");
        let subject = match params.as_slice() {
            [one] => hidden_read(one, span),
            many => {
                let items = many.iter().map(|p| hidden_read(p, span)).collect();
                let ty = many
                    .iter()
                    .map(|p| p.ty.clone())
                    .collect::<Option<Vec<_>>>()
                    .map(|items| TypeRef::new(IrType::Tuple(items)));
                Expr::with_ty(ExprKind::Tuple(items), span, ty)
            }
        };
        let body = self.result_boundary(|lower| {
            Expr::with_ty(
                ExprKind::Match(Box::new(subject), lower.arms(node)),
                span,
                result,
            )
        });
        self.lambda_of(params, body, span)
    }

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
        let mut kept_indices = Vec::with_capacity(params.len());
        let mut kept_params = Vec::with_capacity(params.len());
        for (index, (p, stage)) in params
            .iter()
            .zip(stages.iter().copied().chain(iter::repeat(Stage::Pure)))
            .enumerate()
        {
            if self.typing.erased.params.contains(&p.range()) {
                continue;
            }
            self.register_owner_entry(StageKey::Arrow { node: key, index });
            let (pat, binder_types) = self.pattern_typed(p);
            kept_indices.push(index);
            kept_params.push(Param {
                pat,
                stage,
                ty: self.ir_type(p.range()),
                binder_types,
            });
        }
        let body = self.result_boundary(body);
        self.scope.truncate(mark);
        self.lambda_of_indexed(kept_params, &kept_indices, body, span)
    }

    /// The lambda of `params` and `body`, the function at `span`, with the
    /// owner entries its stages registered.
    pub(super) fn lambda_of(&mut self, params: Vec<Param>, body: Expr, span: Span) -> Expr {
        let indices: Vec<usize> = (0..params.len()).collect();
        self.lambda_of_indexed(params, &indices, body, span)
    }

    fn lambda_of_indexed(
        &mut self,
        params: Vec<Param>,
        indices: &[usize],
        mut body: Expr,
        span: Span,
    ) -> Expr {
        let key = (span.start, span.end);
        if self.typing.storage_at_once.contains(&key) {
            body = super::expr::at_once(body);
        }
        if let Some(region) = self.typing.storage_helpers.get(&key) {
            let ty = body.ty.clone();
            let op = flick_ir::StorageOp::RegionParam {
                region: region.clone(),
            };
            body = Expr::with_ty(
                ExprKind::Storage(Box::new(flick_ir::StorageExpr {
                    evidence: None,
                    op,
                    operands: vec![body],
                })),
                span,
                ty,
            );
        }
        if params.is_empty() {
            return body;
        }
        let entries = indices.iter().any(|&index| {
            self.entry_owners
                .contains_key(&StageKey::Arrow { node: key, index })
        });
        if entries {
            for (param, &index) in params.into_iter().zip(indices.iter()).rev() {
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

/// A reference to a binder allocated by `hidden_params`.
pub(super) fn hidden_read(param: &Param, span: Span) -> Expr {
    let Pat::Bind(name) = &param.pat else {
        unreachable!("a generated parameter always binds a single local")
    };
    Expr::with_ty(ExprKind::Local(name.clone()), span, param.ty.clone())
}
