//! Contextual module-value expressions: `pack <ModulePath> as <Sig>` and
//! `unpack <expr> as <Con>(, <ident>)? in <body>`.

use super::expr::{expr, stmt};
use super::{Done, K, Parser, decl, types};

/// Whether `pack` at `p.pos` begins a module-pack expression
/// `pack <ModulePath> as <Sig>`: a capitalized module path (`Con(.Con)*`
/// without spaces) immediately followed by `as` at the current layout level.
/// Never crosses into nested delimiters or mistakes an expression argument
/// for a module path.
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
    i < p.toks.len() && p.sep_at(i).is_none() && p.toks[i].kind == K::AsKw
}

/// Whether `unpack` at `p.pos` begins `unpack <expr> as <Con>... in <body>`:
/// an `as` appears ahead at delimiter depth 0 before any layout boundary or
/// enclosing separator/branch terminator.
pub(super) fn unpack_ahead(p: &Parser) -> bool {
    let mut depth = 0u32;
    let mut conditional = 0u32;
    let mut match_or_try = false;
    for i in p.pos + 1..p.toks.len() {
        let kind = p.toks[i].kind;
        if depth == 0 {
            if p.sep_at(i).is_some()
                || matches!(
                    kind,
                    K::Comma | K::Semi | K::RParen | K::RBracket | K::RBrace
                )
            {
                return false;
            }
            if kind == K::AsKw {
                return true;
            }
            match kind {
                K::IfKw => conditional += 1,
                K::ThenKw | K::ElseKw if conditional == 0 => return false,
                K::ElseKw => conditional -= 1,
                K::MatchKw | K::TryKw | K::CatchKw => match_or_try = true,
                K::WithKw | K::Pipe if !match_or_try => return false,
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
