//! Lowering of sections to the lambdas they stand for: `(_2 - _1)` as
//! `fun $a $b -> $b - $a`, `(+ 10)` as `fun $a -> $a + 10`. Every use of
//! one placeholder is a reference to one hidden local.

use flick_ir::{IrType, TypeRef};

use super::Lower;
use super::lambda::hidden_read;
use crate::ir::{Expr, ExprKind, Lit, Pat};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{section_arity, section_holes};

impl Lower<'_> {
    /// `(_2 - _1)` or `(_, 0)` as the lambda over its placeholders.
    pub(super) fn section(&mut self, node: &Node, children: &[&Node], span: Span) -> Expr {
        let key = node.range();
        let holes = section_holes(node, self.text);
        let (params, _) = self.hidden_params(key, section_arity(&holes), "$section");
        let mut saved = Vec::with_capacity(holes.len());
        for &(range, index) in &holes {
            let Pat::Bind(name) = &params[index as usize - 1].pat else {
                continue;
            };
            saved.push((range, self.hole_params.insert(range, name.clone())));
        }
        let body = self.result_boundary(|lower| {
            if node.has_token(K::Comma) {
                let items: Vec<Expr> = children.iter().map(|c| lower.expr(c)).collect();
                let ty = items
                    .iter()
                    .map(|e| e.ty.clone())
                    .collect::<Option<Vec<TypeRef>>>()
                    .map(|items| TypeRef::new(IrType::Tuple(items)));
                Expr::with_ty(ExprKind::Tuple(items), span, ty)
            } else {
                match children.first() {
                    Some(child) => lower.expr(child),
                    None => Expr::new(ExprKind::Lit(Lit::Unit), span),
                }
            }
        });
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
        let (params, result) = self.hidden_params(key, n, "$section");
        let local = |i| Box::new(hidden_read(&params[i], span));
        let (lhs, rhs) = match operand {
            None => (local(0), local(1)),
            Some(operand) if op.is_some_and(|op| operand.range().0 < op.start) => {
                (self.boxed(operand), local(0))
            }
            Some(operand) => (local(0), self.boxed(operand)),
        };
        let body = self.binary_of(key, op.map(|t| t.kind), lhs, rhs, result, span);
        self.lambda_of(params, body, span)
    }
}
