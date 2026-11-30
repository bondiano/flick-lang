//! `if c then a else b`, whose branches in braces hold statements.

use super::expr::{expr, stmt};
use super::{Done, K, Parser};

pub(super) fn if_expr(p: &mut Parser) -> Done {
    let m = p.start();
    p.bump();
    expr(p);
    if p.expect(K::ThenKw) {
        branch(p);
        // without `else` the `if` is `Unit`, which the checker requires of `then`
        if p.eat(K::ElseKw) {
            if p.at(K::IfKw) && !p.raw().line_start {
                if_expr(p);
            } else {
                branch(p);
            }
        }
    }
    p.complete(m, K::IfExpr)
}

/// A branch of an `if`: braces hold its statements, as after `do`; else a
/// block on the next lines or one statement on the line.
fn branch(p: &mut Parser) {
    if !p.at(K::LBrace) {
        p.body(K::Block, stmt);
    } else if record_spread_ahead(p) {
        // A record used as the branch value needs parentheses; FLICK-T074
        // supplies the fix after the parser preserves the complete record.
        let m = p.start();
        expr(p);
        p.complete(m, K::Block);
    } else {
        p.braces(K::Block, stmt, |_| false);
    }
}

/// A spread at the top level of braces is a record entry, not a statement.
fn record_spread_ahead(p: &Parser) -> bool {
    let mut depth = 0;
    for token in p.toks.iter().skip(p.pos + 1) {
        let kind = token.kind;
        match kind {
            K::LParen | K::LBracket | K::LBrace => depth += 1,
            K::RParen | K::RBracket | K::RBrace if depth > 0 => depth -= 1,
            K::RBrace | K::Eof => return false,
            K::DotDotDot if depth == 0 => return true,
            _ => {}
        }
    }
    false
}
