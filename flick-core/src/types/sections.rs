//! Operator sections `(+ 10)` and expression sections `(_2 - _1)`, typed as
//! the explicit function each stands for: `fun x -> x + 10` and
//! `fun a b -> b - a`. Each hole or placeholder is keyed at its range, as an
//! application hole is, and every use of one index is one parameter.

use super::Checker;
use super::infer::Stages;
use super::ty::Type;
use super::typing::Range;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::placeholder_index;

/// The holes `section` owns, in source order: each range with its
/// parameter, counted from 1. Nested sections and barriers own theirs, and a
/// direct application argument `_` belongs to its application.
pub fn section_holes(section: &Node, text: &str) -> Vec<(Range, u32)> {
    fn walk(node: &Node, text: &str, out: &mut Vec<(Range, u32)>) {
        for (i, child) in node.nodes().enumerate() {
            match child.kind {
                K::SectionExpr
                | K::OperatorSection
                | K::FunExpr
                | K::ClauseFunExpr
                | K::TaskExpr
                | K::LazyExpr
                | K::ScopeExpr
                | K::ProvideExpr
                | K::LetDecl
                | K::PluginExpr
                | K::Error => {}
                K::HoleExpr if node.kind == K::AppExpr && i > 0 => {}
                K::HoleExpr => out.push((child.range(), 1)),
                K::PlaceholderExpr => {
                    let (start, end) = child.range();
                    if let Some(index) = placeholder_index(&text[start as usize..end as usize]) {
                        out.push(((start, end), index));
                    }
                }
                _ => walk(child, text, out),
            }
        }
    }
    let mut out = Vec::new();
    walk(section, text, &mut out);
    out
}

/// The number of parameters of a section with `holes`.
pub fn section_arity(holes: &[(Range, u32)]) -> usize {
    holes.iter().map(|&(_, i)| i as usize).max().unwrap_or(1)
}

impl Checker<'_> {
    /// `(_2 - _1)`, typed as `fun a b -> b - a`; a tuple section returns
    /// its tuple.
    pub(super) fn section(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let holes = section_holes(node, self.text);
        let params = vec![None; section_arity(&holes)];
        let elements: Vec<&Node> = node.nodes().collect();
        let tuple = node.has_token(K::Comma);
        let span = self.span(node);
        let file = self.file;
        let mut body = |c: &mut Self, stages: &Stages, rest: Option<Type>| {
            let mark = c.cx.hole_locals.len();
            for (i, (param, _)) in (1..).zip(stages) {
                let uses = holes.iter().filter(|&&(_, n)| n == i);
                let at = uses.clone().next().map_or(node.range().0, |(r, _)| r.0);
                let index = c.cx.locals.len();
                c.push_local("$section", at, param.clone());
                for &(range, _) in uses {
                    c.note_type(Span::new(file, range.0, range.1), param);
                    c.note_value(range, param);
                    c.cx.hole_locals.push((range, index));
                }
            }
            let value = match (tuple, rest) {
                (true, Some(rest)) => {
                    let items = match c.whnf(&rest) {
                        Type::Tuple(items) if items.len() == elements.len() => Some(items),
                        _ => None,
                    };
                    if let Some(items) = items {
                        c.check_tuple(node, &elements, &items, &rest);
                    } else {
                        let value = c.tuple_of(&elements);
                        c.expect(&value, &rest, span);
                    }
                    rest
                }
                (true, None) => c.tuple_of(&elements),
                (false, Some(rest)) => {
                    if let Some(&body) = elements.first() {
                        c.check(body, &rest);
                    }
                    rest
                }
                (false, None) => elements.first().map_or(Type::Error, |&body| c.infer(body)),
            };
            c.cx.hole_locals.truncate(mark);
            value
        };
        let ty = self.function_typed(&params, &mut body, expected, node);
        // the editor shows a section's function type
        self.note_type(span, &ty);
        ty
    }

    /// The tuple of `elements`, each inferred.
    fn tuple_of(&mut self, elements: &[&Node]) -> Type {
        let tuple = Type::Tuple(elements.iter().map(|e| self.infer(e)).collect());
        let captures = self.captures_of(&tuple);
        self.data_value(&tuple, captures)
    }

    /// `(+)`, `(+ 10)` or `(10 +)`, typed as `fun a b -> a + b`,
    /// `fun x -> x + 10` or `fun x -> 10 + x`: both operands have one type.
    pub(super) fn operator_section(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let Some(op) = node.child_tokens().find(|t| t.kind.is_section_op()) else {
            return Type::Error;
        };
        let operand = node.nodes().next();
        let params = vec![None; if operand.is_some() { 1 } else { 2 }];
        let span = self.span(node);
        let mut body = |c: &mut Self, stages: &Stages, rest: Option<Type>| {
            let ty = stages.first().map_or(Type::Error, |(ty, _)| ty.clone());
            match (operand, stages.get(1)) {
                (Some(operand), _) => c.check(operand, &ty),
                (None, Some((second, _))) => {
                    c.expect(second, &ty, span);
                }
                (None, None) => {}
            }
            let value = c.operator_result(op.kind, ty, span);
            match rest {
                Some(rest) => {
                    c.expect(&value, &rest, span);
                    rest
                }
                None => value,
            }
        };
        let ty = self.function_typed(&params, &mut body, expected, node);
        // the editor shows a section's function type
        self.note_type(span, &ty);
        ty
    }
}
