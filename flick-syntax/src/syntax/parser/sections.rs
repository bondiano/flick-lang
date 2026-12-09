//! Operator functions and sections, `(+)`, `(+ 10)` and `(10 +)`, and
//! expression sections: parentheses or a tuple owning the `_` or the
//! numbered placeholders `_1`, `_2`, … of their own expression, as in
//! `(_.price * 0.9)` or `(_2 - _1)`. A hole belongs to the innermost
//! parentheses around it; a direct application argument `f a _` keeps its
//! application, and a `fun`, a `let`, `task`, `lazy`, `scope`, `provide` or a
//! plugin block is a barrier no hole crosses.

use super::expr::{expr, expr_bp};
use super::types;
use super::{Ctx, Parser, Tok};
use crate::diagnostics::{Diagnostic, Edit, codes};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::placeholder_index;

/// `()`, `(e)`, `(e : T)`, `(a, b, …)` or an operator section; returns the
/// node kind.
pub(super) fn paren(p: &mut Parser) -> K {
    let opener = p.raw();
    p.bump();
    if p.raw().kind == K::RParen {
        p.bump();
        return K::UnitExpr;
    }
    let op = p.current();
    if op.is_binary_op() && (p.nth(1) == K::RParen || op != K::Minus) {
        return right(p, opener);
    }
    p.push(Ctx::Bracket);
    open(p);
    let saved = p.section_top.replace(p.depth + 1);
    let first = expr(p);
    let section = p.section_top.is_none();
    p.section_top = saved;
    if section {
        p.pop();
        p.expect_closer(K::RParen, opener);
        if close(p, opener, false, false).is_some() {
            return K::Error;
        }
        return K::OperatorSection;
    }
    let bare = first
        .and_then(|d| p.kind_of(d))
        .is_some_and(|k| matches!(k, K::HoleExpr | K::PlaceholderExpr));
    let kind = if p.eat(K::Colon) {
        types::type_(p);
        K::AnnotExpr
    } else if p.at(K::Comma) {
        while p.eat(K::Comma) && !p.at(K::RParen) {
            expr(p);
        }
        K::TupleExpr
    } else {
        K::ParenExpr
    };
    p.pop();
    p.expect_closer(K::RParen, opener);
    match close(
        p,
        opener,
        bare && kind == K::ParenExpr,
        kind != K::AnnotExpr,
    ) {
        None => kind,
        Some(true) => K::SectionExpr,
        // what names no function is no node a later stage reads as one
        Some(false) => K::Error,
    }
}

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
        barrier(p, |p| expr_bp(p, right));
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

/// The holes one `(` owns, or a barrier.
#[derive(Debug, Default)]
pub(super) struct Owner {
    barrier: bool,
    /// An error already said its holes name no function.
    spoiled: bool,
    anonymous: Vec<(u32, u32)>,
    /// Each numbered placeholder: its index and range.
    numbered: Vec<(u32, (u32, u32))>,
}

impl Owner {
    fn is_empty(&self) -> bool {
        self.anonymous.is_empty() && self.numbered.is_empty()
    }
}

/// Parses `f` where no hole of an enclosing section reaches.
pub(super) fn barrier<T>(p: &mut Parser, f: impl FnOnce(&mut Parser) -> T) -> T {
    p.owners.push(Owner {
        barrier: true,
        ..Owner::default()
    });
    let out = f(p);
    p.owners.pop();
    out
}

/// Records the hole or placeholder at the current token with the innermost
/// owner; `false` when a barrier or no parentheses stand between.
pub(super) fn claim(p: &mut Parser) -> bool {
    let t = p.raw();
    let index = placeholder_index(p.text_of(t));
    let Some(owner) = p.owners.last_mut().filter(|o| !o.barrier) else {
        return false;
    };
    match (t.kind, index) {
        (K::Underscore, _) => owner.anonymous.push((t.start, t.end)),
        (_, Some(index)) => owner.numbered.push((index, (t.start, t.end))),
        // a malformed index has its lexer error
        _ => {}
    }
    true
}

/// Marks the innermost section as one whose holes name no function, an
/// error having said why.
pub(super) fn spoil(p: &mut Parser) {
    if let Some(owner) = p.owners.last_mut().filter(|o| !o.barrier) {
        owner.spoiled = true;
    }
}

/// Opens the owner of a `(`.
pub(super) fn open(p: &mut Parser) {
    p.owners.push(Owner::default());
}

/// Closes the owner of the `(` at `opener` after its `)`: `None` when it
/// owns no hole, else whether its holes name a function, the parentheses
/// being a section. `bare` is a body that is only a hole; an annotation and
/// an operator section own none.
pub(super) fn close(p: &mut Parser, opener: Tok, bare: bool, plain: bool) -> Option<bool> {
    let owner = p.owners.pop().unwrap_or_default();
    if owner.is_empty() {
        return None;
    }
    let whole = p.span(opener.start, p.prev_end());
    let at = |range: (u32, u32)| p.span(range.0, range.1);
    // the repairs a user may choose: each `(text, each hole -> its spelling)`
    let renumber = |holes: &[(u32, u32)], name: &dyn Fn(usize) -> String| {
        (holes.iter().enumerate())
            .map(|(i, &(start, end))| Edit {
                span: p.span(start, end),
                replacement: name(i),
            })
            .collect::<Vec<_>>()
    };
    let mut repairs: Vec<(String, Vec<Edit>)> = Vec::new();
    let problem = if !plain {
        Some((whole, "an operator section or a type annotation owns no hole: write `(_ + 1)` or annotate inside".to_owned()))
    } else if bare {
        // `identity` is std's, which a program may not declare
        repairs.push((
            "write `fun x -> x`".to_owned(),
            vec![Edit {
                span: whole,
                replacement: "fun x -> x".to_owned(),
            }],
        ));
        Some((
            whole,
            "a hole alone is no function: write `fun x -> x` or `identity`".to_owned(),
        ))
    } else if let (Some(&a), Some(&(_, n))) = (owner.anonymous.first(), owner.numbered.first()) {
        let next = owner.numbered.iter().map(|&(i, _)| i).max().unwrap_or(0) + 1;
        repairs.push((
            format!("make `_` a parameter of its own, `_{next}`"),
            renumber(&owner.anonymous, &|_| format!("_{next}")),
        ));
        repairs.push((
            "make `_` the same parameter as `_1`".to_owned(),
            renumber(&owner.anonymous, &|_| "_1".to_owned()),
        ));
        Some((
            at(a.max(n)),
            "a section takes `_` or numbered placeholders, not both".to_owned(),
        ))
    } else if let Some(&second) = owner.anonymous.get(1) {
        repairs.push((
            "number them as parameters of their own, `_1`, `_2`, …".to_owned(),
            renumber(&owner.anonymous, &|i| format!("_{}", i + 1)),
        ));
        repairs.push((
            "make them one parameter, `_1`".to_owned(),
            renumber(&owner.anonymous, &|_| "_1".to_owned()),
        ));
        Some((
            at(second),
            "a section has one `_`: number the parameters `_1`, `_2`, … to use more".to_owned(),
        ))
    } else {
        let mut indices: Vec<u32> = owner.numbered.iter().map(|&(i, _)| i).collect();
        indices.sort_unstable();
        indices.dedup();
        let gap = (indices.iter().zip(1..)).find(|&(&i, expected)| i != expected);
        if gap.is_some() {
            // each index takes its place among those used, in order: `_2`,
            // `_4` become `_1`, `_2`, and their order stays
            let edits = (owner.numbered.iter())
                .map(|&(i, (start, end))| Edit {
                    span: p.span(start, end),
                    replacement: format!(
                        "_{}",
                        indices
                            .iter()
                            .position(|&j| j == i)
                            .and_then(|at| u32::try_from(at + 1).ok())
                            .unwrap_or(i)
                    ),
                })
                .collect();
            repairs.push(("number them from `_1` without gaps".to_owned(), edits));
        }
        gap.map(|(_, missing)| (whole, format!("`_{missing}` is missing: a section numbers its placeholders from `_1` without gaps")))
    };
    let valid = problem.is_none() && !owner.spoiled;
    if let Some((span, message)) = problem {
        // a repair changes what the section means, so only a user makes it
        let diagnostic = (repairs.into_iter()).fold(
            Diagnostic::error(codes::S024, message, span),
            |d, (title, edits)| d.with_fix(|| (title, edits)),
        );
        p.report(diagnostic);
    }
    Some(valid)
}
