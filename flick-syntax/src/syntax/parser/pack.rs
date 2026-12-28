//! Contextual module-value expressions: `pack <ModulePath> as <Sig>` and
//! `unpack <expr> as <Con>(, <ident>)? in <body>`.

use super::control::expects_operand;
use super::expr::{expr, starts_expr_at, stmt};
use super::{Done, K, Parser, decl, types};

/// Whether `pack` at `p.pos` begins a module-pack expression
/// `pack <ModulePath> as <Sig>`: a capitalized module path (`Con(.Con)*`
/// without spaces) immediately followed by `as` and a signature start (`Con`
/// or `(`) at the current layout level. Never crosses into nested delimiters,
/// mistakes an expression argument for a module path, or captures
/// `let assert … as "message"`.
pub(super) fn pack_ahead(p: &Parser) -> bool {
    let mut i = p.pos + 1;
    if i >= p.toks.len() || p.sep_at(i).is_some() || p.toks[i].kind != K::Con {
        return false;
    }
    i += 1;
    while i + 1 < p.toks.len()
        && p.sep_at(i).is_none()
        && p.toks[i].kind == K::Dot
        && p.toks[i].start == p.toks[i - 1].end
        && p.toks[i + 1].kind == K::Con
        && p.toks[i + 1].start == p.toks[i].end
    {
        i += 2;
    }
    i + 1 < p.toks.len()
        && p.sep_at(i).is_none()
        && p.toks[i].kind == K::AsKw
        && p.sep_at(i + 1).is_none()
        && matches!(p.toks[i + 1].kind, K::Con | K::LParen)
}

/// Whether `as` at `i` starts an `unpack` binder `as <Con> [, <ident>] in`.
fn unpack_as_clause_at(p: &Parser, i: usize) -> bool {
    let at = |idx: usize, expected: K| {
        idx < p.toks.len() && p.sep_at(idx).is_none() && p.toks[idx].kind == expected
    };
    if !at(i + 1, K::Con) {
        return false;
    }
    at(i + 2, K::InKw) || (at(i + 2, K::Comma) && at(i + 3, K::Ident) && at(i + 4, K::InKw))
}

/// Whether `unpack` at `p.pos` begins `unpack <expr> as <Con>[, <ident>] in <body>`:
/// an expression start follows `unpack`, and an `as <Con> [, <ident>] in`
/// clause appears ahead at delimiter depth 0 before any layout boundary or
/// enclosing separator/branch terminator.
pub(super) fn unpack_ahead(p: &Parser) -> bool {
    if !starts_expr_at(p, 1) {
        return false;
    }
    let mut depth = 0u32;
    let mut conditional = 0u32;
    let mut for_loops = 0u32;
    let mut arms = false;
    let mut in_pattern = false;
    let mut lambda = false;
    for i in p.pos + 1..p.toks.len() {
        let kind = p.toks[i].kind;
        if depth == 0 {
            if p.sep_at(i).is_some()
                || (kind == K::Comma && !in_pattern)
                || kind.is_assign_op()
                || matches!(
                    kind,
                    K::Semi | K::RParen | K::RBracket | K::RBrace | K::WhereKw
                )
            {
                return false;
            }
            if kind == K::AsKw {
                if unpack_as_clause_at(p, i) {
                    return true;
                }
                if p.toks.get(i + 1).is_some_and(|t| t.kind == K::String) {
                    return false;
                }
            }
            match kind {
                K::IfKw => conditional += 1,
                K::ThenKw | K::ElseKw if conditional == 0 => return false,
                K::ElseKw => conditional -= 1,
                K::ForKw => for_loops += 1,
                K::YieldKw if for_loops == 0 => return false,
                K::YieldKw => for_loops -= 1,
                K::DoKw => {
                    let is_do_block_operand =
                        p.toks.get(i + 1).is_some_and(|t| t.kind == K::LBrace)
                            && (i == p.pos + 1 || expects_operand(p.toks[i - 1].kind));
                    if !is_do_block_operand {
                        if for_loops > 0 {
                            for_loops -= 1;
                        } else {
                            return false;
                        }
                    }
                }
                K::MatchKw | K::TryKw | K::CatchKw => arms = true,
                K::WithKw | K::Pipe if !arms => return false,
                K::FunKw | K::Backslash => {
                    lambda = true;
                    arms |= p.toks.get(i + 1).is_some_and(|t| t.kind == K::Pipe);
                }
                K::Pipe => in_pattern = true,
                K::Arrow if !arms && !lambda => return false,
                K::WhenKw | K::Arrow => in_pattern = false,
                _ => {}
            }
        }
        match kind {
            K::LParen | K::LBracket | K::LBrace => depth += 1,
            K::RParen | K::RBracket | K::RBrace => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    false
}

pub(super) fn pack_expr(p: &mut Parser) -> Done {
    let m = p.start();
    p.bump();
    decl::module_path(p);
    if p.expect(K::AsKw) {
        types::type_(p);
    }
    p.complete(m, K::PackExpr)
}

pub(super) fn unpack_expr(p: &mut Parser) -> Done {
    let m = p.start();
    p.bump();
    expr(p);
    if p.expect(K::AsKw) && p.expect(K::Con) {
        if p.eat(K::Comma) {
            p.expect(K::Ident);
        }
        if p.expect(K::InKw) {
            p.body(K::Block, stmt);
        }
    }
    p.complete(m, K::UnpackExpr)
}
