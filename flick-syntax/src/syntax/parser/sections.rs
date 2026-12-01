//! Operator functions and sections: `(+)`, `(+ 10)`, `(10 +)`.

use super::expr::expr_bp;
use super::{Ctx, Parser, Tok};
use crate::diagnostics::codes;
use crate::syntax::kind::SyntaxKind as K;

/// `(op)` or `(op e)`: a function of the operator, or its right section.
/// The operand binds tighter than `op`, so `op` is the root of the
/// expression its missing left operand completes.
pub(super) fn right(p: &mut Parser, opener: Tok) -> K {
    let op = p.current();
    let text = p.text_of(p.raw());
    let mut valid = op.is_section_op();
    if !valid {
        let span = p.here_span();
        p.error_at(
            codes::S023,
            span,
            format!("`{text}` has no operator section: write a `fun`"),
        );
    }
    p.bump();
    if !p.at(K::RParen) {
        p.push(Ctx::Bracket);
        let right = op.binding_power().map_or(0, |(_, right)| right);
        expr_bp(p, right);
        if !p.at(K::RParen) && !p.at(K::Eof) {
            let span = p.here_span();
            let message = format!(
                "the operand of `({text} …)` must bind tighter than `{text}`: parenthesize it, \
                 as in `({text} (…))`"
            );
            p.error_at(codes::S023, span, message);
            valid = false;
        }
        p.pop();
    }
    p.expect_closer(K::RParen, opener);
    // a rejected section is no function the checker should type
    if valid { K::OperatorSection } else { K::Error }
}

/// `(e op)`, seen at `op` before its `)`: a left section when `op` is the
/// top-level operator of the parenthesized expression.
pub(super) fn left(p: &mut Parser, op: K) {
    let text = p.text_of(p.raw());
    let span = p.here_span();
    if !op.is_section_op() {
        p.error_at(
            codes::S023,
            span,
            format!("`{text}` has no operator section: write a `fun`"),
        );
    } else if p.section_top != Some(p.depth) {
        p.error_at(
            codes::S023,
            span,
            format!(
                "`{text}` would take only part of its left operand: parenthesize the operand, \
                 as in `((…) {text})`"
            ),
        );
    }
    if op.is_section_op() && p.section_top == Some(p.depth) {
        p.section_top = None;
    }
    p.bump();
}
