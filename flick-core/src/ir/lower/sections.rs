//! Lowering of sections to the lambdas they stand for: `(_2 - _1)` as
//! `fun $a $b -> $b - $a`, `(+ 10)` as `fun $a -> $a + 10`. Every use of
//! one placeholder is a reference to one hidden local.

use flick_ir::{IrType, TypeRef};

use super::Lower;
use crate::ir::{Expr, ExprKind, Lit, Param, Pat, Stage};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{Range, StageKey, section_arity, section_holes};

impl Lower<'_> {
    /// The `n` parameters of the function the checker typed at `key`, as
    /// hidden locals with their types and stages.
    fn section_params(&mut self, key: Range, n: usize) -> Vec<Param> {
        let mut ty = self.ir_type(key);
        let stages = self.typing.stages.get(&key).cloned().unwrap_or_default();
        (0..n)
            .map(|i| {
                self.register_owner_entry(StageKey::Arrow {
                    node: key,
                    index: i,
                });
                let (param, rest) = match ty.as_deref() {
                    Some(IrType::Fun { param, result, .. }) => {
                        (Some(param.clone()), Some(result.clone()))
                    }
                    _ => (None, None),
                };
                ty = rest;
                let name = self.hidden("$section");
                Param {
                    binder_types: param.iter().map(|t| (name.clone(), t.clone())).collect(),
                    pat: Pat::Bind(name),
                    stage: stages.get(i).copied().unwrap_or(Stage::Pure),
                    ty: param,
                }
            })
            .collect()
    }

    /// `(_2 - _1)` or `(_, 0)` as the lambda over its placeholders.
    pub(super) fn section(&mut self, node: &Node, children: &[&Node], span: Span) -> Expr {
        let key = node.range();
        let holes = section_holes(node, self.text);
        let params = self.section_params(key, section_arity(&holes));
        let mut saved = Vec::with_capacity(holes.len());
        for &(range, index) in &holes {
            let Pat::Bind(name) = &params[index as usize - 1].pat else {
                continue;
            };
            saved.push((range, self.hole_params.insert(range, name.clone())));
        }
        let body = if node.has_token(K::Comma) {
            let items: Vec<Expr> = children.iter().map(|c| self.expr(c)).collect();
            let ty = items
                .iter()
                .map(|e| e.ty.clone())
                .collect::<Option<Vec<TypeRef>>>()
                .map(|items| TypeRef::new(IrType::Tuple(items)));
            Expr::with_ty(ExprKind::Tuple(items), span, ty)
        } else {
            match children.first() {
                Some(child) => self.expr(child),
                None => Expr::new(ExprKind::Lit(Lit::Unit), span),
            }
        };
        for (range, prev) in saved.into_iter().rev() {
            match prev {
                Some(old) => self.hole_params.insert(range, old),
                None => self.hole_params.remove(&range),
            };
        }
        self.lambda_of(params, body, span)
    }

    /// `(+)`, `(+ 10)` or `(10 +)` as the lambda of its missing operands.
    pub(super) fn operator_section(&mut self, node: &Node, children: &[&Node], span: Span) -> Expr {
        let key = node.range();
        let op = node.child_tokens().find(|t| t.kind.is_section_op());
        let operand = children.first();
        let n = if operand.is_some() { 1 } else { 2 };
        let params = self.section_params(key, n);
        let result = result_type(self.ir_type(key), n);
        let local = |p: &Param| match &p.pat {
            Pat::Bind(name) => Box::new(Expr::with_ty(
                ExprKind::Local(name.clone()),
                span,
                p.ty.clone(),
            )),
            _ => Box::new(Expr::new(ExprKind::Lit(Lit::Unit), span)),
        };
        let (lhs, rhs) = match operand {
            None => (local(&params[0]), local(&params[1])),
            Some(operand) if op.is_some_and(|op| operand.range().0 < op.start) => {
                (self.boxed(operand), local(&params[0]))
            }
            Some(operand) => (local(&params[0]), self.boxed(operand)),
        };
        let body = self.binary_of(key, op.map(|t| t.kind), lhs, rhs, result, span);
        self.lambda_of(params, body, span)
    }
}

/// What a function of type `ty` returns after `n` arguments.
fn result_type(mut ty: Option<TypeRef>, n: usize) -> Option<TypeRef> {
    for _ in 0..n {
        ty = match ty.as_deref() {
            Some(IrType::Fun { result, .. }) => Some(result.clone()),
            _ => None,
        };
    }
    ty
}
