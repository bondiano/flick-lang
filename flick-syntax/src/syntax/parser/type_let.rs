//! The type-level declarations: a kind signature `type F : K`, a
//! type-level binding `type let [rec] F params = body`, and a kind
//! `kind Name params = Member fields | …`.

use super::{K, Marker, Parser, pattern, types};
use crate::diagnostics::codes;

/// Whether a kind signature or a `type let` starts here, maybe after the
/// modifiers of a type, which neither takes.
pub(super) fn ahead(p: &Parser) -> bool {
    let mut i = usize::from(p.at(K::OpaqueKw));
    let word = |w| super::decl::word_at(p, i, w);
    if p.nth(i) == K::Ident && (word("unboxed") || word("untagged")) {
        i += 1;
    }
    if p.nth(i) != K::TypeKw {
        return false;
    }
    let alias = super::decl::word_at(p, i + 1, "alias") && p.nth(i + 2) == K::Con;
    let name = i + 1 + usize::from(alias);
    p.nth(i + 1) == K::LetKw || (p.nth(name) == K::Con && p.nth(name + 1) == K::Colon)
}

/// A kind signature or a `type let`, with the modifiers [`ahead`] allowed.
pub(super) fn declaration(p: &mut Parser) {
    let m = p.start();
    let mut modified = p.eat(K::OpaqueKw);
    if p.at(K::Ident) {
        p.bump();
        modified = true;
    }
    p.bump();
    if p.at(K::LetKw) {
        return type_let_decl(p, m, modified);
    }
    if p.at_word("alias") {
        p.bump();
        modified = true;
    }
    p.bump();
    kind_signature(p, m, modified);
}

/// `type Name : Kind` after its name: the kind of a type-level name, which
/// the declaration of that name owns wherever it stands in the module.
fn kind_signature(p: &mut Parser, m: Marker, modified: bool) {
    if modified {
        let span = p.here_span();
        p.error_at(
            codes::S007,
            span,
            "a kind signature is `type Name : Kind`: write `alias`, `opaque`, `unboxed` or `untagged` on the declaration it describes".into(),
        );
    }
    p.bump();
    types::type_(p);
    p.complete(m, K::KindSignature);
}

/// `type let [rec] Name params = body`: a type-level function, or a constant
/// without parameters. Only a module declares one.
fn type_let_decl(p: &mut Parser, m: Marker, modified: bool) {
    // `type`, read by `type_decl`
    let start = p.toks[p.pos - 1];
    let let_kw = p.raw();
    p.bump();
    if !p.ctx.is_empty() || modified {
        p.error_at(
            codes::S007,
            p.span(start.start, let_kw.end),
            "`type let` declares a type-level function of a module, without modifiers, not a member".into(),
        );
    }
    p.eat(K::RecKw);
    if p.at(K::Ident) {
        let name = p.raw();
        let text = p.text_of(name);
        let mut capitalized = text.chars();
        let capitalized: String = capitalized
            .next()
            .map(char::to_uppercase)
            .into_iter()
            .flatten()
            .chain(capitalized)
            .collect();
        p.error_at(
            codes::S007,
            p.span(name.start, name.end),
            format!("a type-level name is capitalized, as a type is: `{capitalized}`"),
        );
        p.bump();
    } else {
        p.expect(K::Con);
    }
    if pattern::at_atom_start(p) {
        let params = p.start();
        while pattern::at_atom_start(p) {
            pattern::atom_pattern(p);
        }
        p.complete(params, K::Params);
    }
    if p.expect(K::Eq) {
        p.body(K::TypeBlock, types::block_item);
    }
    p.complete(m, K::TypeLetDecl);
}

/// `kind Name params = Member fields | …`.
pub(super) fn kind_decl(p: &mut Parser) {
    let m = p.start();
    p.bump();
    if p.expect(K::Con) {
        super::decl::type_params(p);
        if p.expect(K::Eq) {
            super::decl::variants(p, false);
        }
    }
    p.complete(m, K::KindDecl);
}
