//! Expression holes (`_`) in application arguments (`f a _ c`) and numbered
//! placeholders (`_1`).

use super::expr::postfix;
use super::{Done, Parser};
use crate::diagnostics::codes;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::placeholder_index;

/// Parses `_` in application argument position, enforcing at most one hole per
/// application (`FLICK-S017`) and rejecting postfix forms such as `_.field` or
/// `_?` (`FLICK-S018`).
pub(super) fn argument(p: &mut Parser, has_hole: &mut bool) -> Option<Done> {
    let cur = p.raw();
    let next = p.toks[(p.pos + 1).min(p.toks.len() - 1)];
    if next.start == cur.end && matches!(next.kind, K::Dot | K::Question | K::LBracket) {
        return postfix(p);
    }
    let m = p.start();
    let span = p.here_span();
    if *has_hole {
        p.error_at(
            codes::S017,
            span,
            "an application can have at most one `_` hole".into(),
        );
        p.bump();
        return Some(p.complete(m, K::Error));
    }
    *has_hole = true;
    p.bump();
    Some(p.complete(m, K::HoleExpr))
}

/// Reports `_` in an expression position where an application argument cannot
/// start and no section owns it (`FLICK-S018`).
fn unexpected(p: &mut Parser) -> K {
    let span = p.here_span();
    p.error_at(
        codes::S018,
        span,
        "`_` is only allowed as a direct argument of an application or inside an expression section such as `(_ + 1)`".into(),
    );
    p.bump();
    K::Error
}

/// Parses `_` where an application argument cannot start: a hole of the
/// enclosing section, or else `FLICK-S018`.
pub(super) fn anonymous(p: &mut Parser) -> K {
    if super::sections::claim(p) {
        p.bump();
        return K::HoleExpr;
    }
    unexpected(p)
}

/// Parses a numbered placeholder `_1`, a parameter of the enclosing section;
/// without one it is reported (`FLICK-S022`).
pub(super) fn placeholder(p: &mut Parser) -> K {
    let span = p.here_span();
    let text = p.text_of(p.raw());
    let owned = super::sections::claim(p);
    // a malformed index already has its lexer error (`FLICK-S020`)
    if !owned && placeholder_index(text).is_some() {
        p.error_at(
            codes::S022,
            span,
            format!("`{text}` is only allowed inside an expression section such as `(_2 - _1)`"),
        );
    }
    p.bump();
    K::PlaceholderExpr
}
