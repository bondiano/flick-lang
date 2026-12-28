//! `do { … }` blocks, `for` comprehensions/loops, and pattern-arrow lookahead.

use super::expr::{expr, stmt};
use super::use_stmt::{at_use, use_in_do};
use super::{Done, K, Parser, decl, pattern};
use crate::diagnostics::codes;

/// Whether the token at `offset` can start an expression (used by contextual
/// `while`, `unpack`, and proof-premise lookahead).
pub(super) fn starts_expr_at(p: &Parser, offset: usize) -> bool {
    match p.nth(offset) {
        K::Ident
        | K::Con
        | K::Number
        | K::BigInt
        | K::String
        | K::StringStart
        | K::TrueKw
        | K::FalseKw
        | K::LParen
        | K::LBracket
        | K::TaskKw
        | K::TodoKw
        | K::ScopeKw
        | K::MutKw
        | K::ProvideKw
        | K::Underscore
        | K::Placeholder
        | K::Dot
        | K::Label
        | K::Minus
        | K::NotKw
        | K::AwaitKw
        | K::LazyKw
        | K::IgnoreKw
        | K::EchoKw
        | K::FunKw
        | K::Backslash
        | K::MatchKw
        | K::TryKw
        | K::IfKw
        | K::ForKw => true,
        K::DoKw => p.nth(offset + 1) == K::LBrace,
        K::LBrace => !p.flags.no_brace,
        _ => false,
    }
}

pub(super) fn do_expr(p: &mut Parser) -> K {
    let span = p.here_span();
    p.bump();
    if p.at(K::LBrace) {
        p.braces(K::Block, do_stmt, |_| false);
    } else {
        p.error_at(
            codes::S010,
            span,
            "a `do` block takes braces: `do { x <- e; … }`".into(),
        );
    }
    K::DoExpr
}

/// `for { clauses } yield e`, or the clauses inline, separated by `;` or a
/// guard's `if`: `[for x <- xs if x > 0 yield x]`. `do body` instead of
/// `yield e` runs the body for each element.
pub(super) fn for_expr(p: &mut Parser) -> K {
    p.bump();
    if p.at(K::LBrace) {
        p.braces(K::Block, do_stmt, |_| false);
    } else {
        let m = p.start();
        let saved = p.flags.in_for_head;
        p.flags.in_for_head = true;
        loop {
            for_clause(p);
            if !(p.eat(K::Semi) || p.at(K::IfKw)) {
                break;
            }
        }
        p.flags.in_for_head = saved;
        p.complete(m, K::Block);
    }
    if p.eat(K::DoKw) {
        if p.at(K::LBrace) {
            p.braces(K::Block, stmt, |_| false);
        } else {
            p.body(K::Block, stmt);
        }
    } else if p.expect(K::YieldKw) {
        expr(p);
    }
    K::ForExpr
}

/// A clause of an inline `for`: a guard, a `let` or a binding.
fn for_clause(p: &mut Parser) {
    match p.current() {
        K::IfKw => {
            let m = p.start();
            p.bump();
            expr(p);
            p.complete(m, K::GuardStmt);
        }
        K::LetKw => decl::let_decl(p),
        _ => {
            let m = p.start();
            pattern::as_pattern(p);
            p.expect(K::LArrow);
            expr(p);
            p.complete(m, K::BindStmt);
        }
    }
}

/// A statement of `do { … }`: `pattern <- e`, a guard `if c` without `then`,
/// or a statement of an ordinary block.
fn do_stmt(p: &mut Parser) {
    if at_use(p) {
        use_in_do(p);
    } else if p.at(K::IfKw) && !then_ahead(p) {
        let m = p.start();
        p.bump();
        expr(p);
        p.complete(m, K::GuardStmt);
    } else if !p.at(K::LetKw) && pattern_arrow_ahead(p, p.pos, ArrowPatternMode::Bind) {
        let saved = p.flags.in_do_bind;
        p.flags.in_do_bind = true;
        let first = bind_stmt(p);
        if at_and(p) {
            let m = p.precede(first);
            while at_and(p) {
                p.bump_as(K::AndKw);
                bind_stmt(p);
            }
            p.complete(m, K::BindGroup);
        }
        p.flags.in_do_bind = saved;
    } else {
        stmt(p);
    }
}

fn bind_stmt(p: &mut Parser) -> Done {
    let m = p.start();
    pattern::as_pattern(p);
    p.expect(K::LArrow);
    expr(p);
    p.complete(m, K::BindStmt)
}

/// Whether the word `and` joins another binding to a `do` group here.
pub(super) fn at_and(p: &Parser) -> bool {
    p.flags.in_do_bind
        && p.at_word("and")
        && pattern_arrow_ahead(p, p.pos + 1, ArrowPatternMode::Bind)
}

/// Whether `pattern <-` or `use pat… <-` is being scanned ahead of `<-`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ArrowPatternMode {
    /// `pattern <- expr` in `do` / `and`: non-empty pattern, no top-level commas.
    Bind,
    /// `use pat… <- expr`: zero or more atom patterns; commas stay recognized for recovery.
    Use,
}

/// Whether only pattern tokens stand between token index `start` and a `<-`
/// at delimiter depth 0 before the statement ends.
pub(super) fn pattern_arrow_ahead(p: &Parser, start: usize, mode: ArrowPatternMode) -> bool {
    let mut depth = 0u32;
    let mut i = start;
    while i < p.toks.len() {
        if i > p.pos && p.sep_at(i).is_some() {
            return false;
        }
        let kind = p.toks[i].kind;
        if depth > 0 {
            match kind {
                K::Eof => return false,
                K::LParen | K::LBracket | K::LBrace => depth += 1,
                K::RParen | K::RBracket | K::RBrace => depth -= 1,
                _ => {}
            }
            i += 1;
            continue;
        }
        match kind {
            K::LArrow => return mode == ArrowPatternMode::Use || i > start,
            K::LParen | K::LBracket | K::LBrace => depth += 1,
            K::Ident
            | K::Con
            | K::Dot
            | K::Underscore
            | K::AsKw
            | K::Number
            | K::BigInt
            | K::String
            | K::Char
            | K::TrueKw
            | K::FalseKw => {}
            K::Minus
                if p.toks
                    .get(i + 1)
                    .is_some_and(|t| matches!(t.kind, K::Number | K::BigInt)) => {}
            K::Comma if mode == ArrowPatternMode::Use => {}
            _ => return false,
        }
        i += 1;
    }
    false
}

/// Whether the `if` at `p.pos` has a matching `then` before the statement ends.
fn then_ahead(p: &Parser) -> bool {
    let mut depth = 0u32;
    let mut nested_if = 0u32;
    for i in p.pos + 1..p.toks.len() {
        if p.sep_at(i).is_some() {
            return false;
        }
        match p.toks[i].kind {
            K::Eof => return false,
            K::LParen | K::LBracket | K::LBrace => depth += 1,
            K::RParen | K::RBracket | K::RBrace | K::Semi if depth == 0 => return false,
            k if depth == 0 && k.is_assign_op() => return false,
            K::RParen | K::RBracket | K::RBrace => depth -= 1,
            K::IfKw if depth == 0 => nested_if += 1,
            K::ThenKw if depth == 0 => {
                if nested_if == 0 {
                    return true;
                }
                nested_if -= 1;
            }
            _ => {}
        }
    }
    false
}
