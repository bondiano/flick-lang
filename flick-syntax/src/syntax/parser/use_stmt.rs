//! `use p … <- e`: the statements after it in its block are a function of
//! the patterns, which `e` is applied to. The `use` statement holds them in
//! its own `Block`, so it stands for `e (fun p … -> statements)` alone.

use super::{K, Parser, Rest, expr, pattern};
use crate::diagnostics::codes;

/// Whether a `use` statement starts here: the word `use`, then patterns and
/// `<-` before the statement ends. Without the arrow `use` is a name, as in `use x`.
pub(super) fn at_use(p: &Parser) -> bool {
    p.at_word("use") && expr::pattern_arrow_ahead(p, p.pos + 1, expr::ArrowPatternMode::Use)
}

/// `use p … <- e`, then the rest of the items of its block in a `Block`.
pub(super) fn use_stmt(p: &mut Parser) {
    let rest = p.rest.filter(|r| r.start == p.pos);
    // a `use` nests the rest of its block as a `fun` nests its body, no
    // deeper than the parser goes: past that, the rest is one error
    if p.depth >= super::MAX_DEPTH {
        let span = p.here_span();
        p.error_at(codes::S007, span, "expected less deeply nested code".into());
        match rest {
            Some(rest) => {
                p.items_from(
                    Rest {
                        item: Parser::recover,
                        ..rest
                    },
                    true,
                );
            }
            None => p.recover(),
        }
        return;
    }
    let m = p.start();
    let start = p.raw().start;
    head(p);
    let end = p.prev_end();
    let block = p.start();
    let mut may_start = false;
    let any = rest.is_some_and(|rest| {
        while rest.braces && p.eat(K::Semi) {
            may_start = true;
        }
        p.depth += 1;
        let any = p.items_from(rest, may_start);
        p.depth -= 1;
        any
    });
    p.complete(block, K::Block);
    if !any {
        let span = p.span(start, end);
        p.error_at(
            codes::S030,
            span,
            "`use` must be followed by statements in its block: they are the body of the \
             function it passes"
                .into(),
        );
    }
    p.complete(m, K::UseStmt);
}

/// `use p … <- e` in a `do` block or the clauses of `for`, where `<-`
/// binds through `Monad` instead: an error, its statements left to the
/// block.
pub(super) fn use_in_do(p: &mut Parser) {
    let m = p.start();
    let start = p.raw().start;
    head(p);
    let span = p.span(start, p.prev_end());
    p.error_at(
        codes::S031,
        span,
        "`use` cannot appear in a `do` block or `for` clauses: there `<-` binds through \
         `Monad`; write `p <- e` to bind, or `e (fun p -> …)` to pass a function"
            .into(),
    );
    p.complete(m, K::Error);
}

/// `use`, the patterns, `<-` and the expression.
fn head(p: &mut Parser) {
    p.bump_as(K::UseKw);
    while pattern::at_atom_start(p) {
        pattern::atom_pattern(p);
    }
    if !p.at(K::LArrow) {
        let span = p.here_span();
        p.error_at(
            codes::S007,
            span,
            "the patterns of `use` are separated by spaces, as the parameters of `fun`; \
             a tuple is written in parentheses: `use (a, b) <- e`"
                .into(),
        );
        // `at_use` saw the arrow before the statement ends
        let junk = p.start();
        while !p.at(K::LArrow) && p.sep().is_none() {
            p.bump();
        }
        p.complete(junk, K::Error);
    }
    if p.eat(K::LArrow) {
        expr::expr(p);
    }
}
