//! Pattern arms of `match` and clause functions, `try … with`, `catch` and `provide`.

use super::expr::{expr, head_without_braces, stmt};
use super::{Done, K, Parser, pattern, sections};
use crate::diagnostics::{Diagnostic, Edit, codes};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Arms {
    Match,
    Handler,
    Function,
}

pub(super) fn fun_arms(p: &mut Parser) {
    arms(p, Arms::Function, "a function clause `| pattern -> …`");
}

fn arms(p: &mut Parser, kind: Arms, expected: &str) {
    if !p.at(K::Pipe) {
        p.error_expected(expected);
    }
    let mut arity = None;
    while p.at(K::Pipe) {
        let m = p.start();
        p.bump();
        if kind == Arms::Handler
            && p.at_word("return")
            && !matches!(p.nth(1), K::Arrow | K::WhenKw | K::Pipe)
        {
            p.bump_as(K::ReturnKw);
        }
        if kind == Arms::Function {
            clause_patterns(p, &mut arity);
        } else {
            pattern::or_pattern(p);
        }
        if p.at(K::WhenKw) {
            let guard = p.start();
            p.bump();
            expr(p);
            p.complete(guard, K::Guard);
        }
        if p.expect(K::Arrow) {
            // An aligned bar continues the arm list. Starting a layout
            // block on it would consume the next arm during recovery.
            if p.at(K::Pipe) {
                let at = p.span(p.prev_end(), p.prev_end());
                p.report(
                    Diagnostic::error(codes::S007, "expected an expression after `->`", at)
                        .with_fix(|| {
                            (
                                "insert `todo` as the arm body",
                                vec![Edit {
                                    span: at,
                                    replacement: " todo".into(),
                                }],
                            )
                        }),
                );
            } else {
                p.body(K::Block, stmt);
            }
        }
        p.complete(m, K::MatchArm);
    }
}

/// Group a comma-separated row as a tuple pattern with its original tokens.
fn clause_patterns(p: &mut Parser, arity: &mut Option<usize>) {
    if !pattern::at_atom_start(p) {
        p.error_expected("a clause pattern");
        return;
    }
    let start = p.raw().start;
    let Some(first) = pattern::or_pattern(p) else {
        return;
    };
    let mut count = 1;
    if p.at(K::Comma) {
        let row = p.precede(first);
        while p.eat(K::Comma) {
            count += 1;
            if !pattern::at_atom_start(p) {
                p.error_expected("a clause pattern after `,`");
                break;
            }
            pattern::or_pattern(p);
        }
        p.complete(row, K::TuplePat);
    }
    let expected = *arity.get_or_insert(count);
    if count != expected {
        p.error_at(
            codes::S007,
            p.span(start, p.prev_end()),
            format!("this clause has arity {count}, expected {expected} from the first clause"),
        );
    }
}

pub(super) fn catch_expr(p: &mut Parser, lhs: Done) -> Done {
    let m = p.precede(lhs);
    p.bump();
    arms(p, Arms::Handler, "a catch arm `| ErrorPattern -> …`");
    if p.at(K::CatchKw) {
        let span = p.here_span();
        p.error_at(
            codes::S007,
            span,
            "cannot chain `catch` without parentheses: write `(expr catch | …) catch | …`".into(),
        );
        p.recover();
    }
    p.complete(m, K::CatchExpr)
}

pub(super) fn match_expr(p: &mut Parser) -> Done {
    let m = p.start();
    p.bump();
    expr(p);
    if p.expect(K::WithKw) {
        arms(p, Arms::Match, "a match arm `| pattern -> …`");
    }
    p.complete(m, K::MatchExpr)
}

pub(super) fn try_expr(p: &mut Parser) -> Done {
    let m = p.start();
    p.bump();
    p.body(K::Block, stmt);
    if p.expect(K::WithKw) {
        arms(p, Arms::Handler, "a match arm `| pattern -> …`");
    }
    p.complete(m, K::TryExpr)
}

/// Each comma starts the next provider in the preceding one's scope.
/// Only the innermost provider owns the braces and the shared block.
pub(super) fn provide_expr(p: &mut Parser) {
    let indent = p.raw().line_indent;
    p.bump();
    let mut nested = Vec::new();
    loop {
        head_without_braces(p, |p| {
            expr(p);
        });
        if !p.eat(K::Comma) || p.raw().kind == K::LBrace || !p.enter() {
            break;
        }
        nested.push(p.start());
    }
    // The opening brace can return to the indentation of the `provide` line.
    if p.raw().kind == K::LBrace && p.col() >= indent {
        p.sep_taken = Some(p.pos);
    }
    sections::barrier(p, |p| p.braces(K::Block, stmt, |_| false));
    for m in nested.into_iter().rev() {
        p.complete(m, K::ProvideExpr);
        p.leave();
    }
}
