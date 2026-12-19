/// Contextual `linear` or `affine` at token offset `n`.
pub(super) fn ownership_word(p: &Parser, n: usize) -> Option<K> {
    if p.nth(n) != K::Ident {
        return None;
    }
    if word_at(p, n, "linear") {
        Some(K::LinearKw)
    } else if word_at(p, n, "affine") {
        Some(K::AffineKw)
    } else {
        None
    }
}

/// Offset of `type` after optional `opaque`, `linear`/`affine`, `unboxed`/`untagged`.
pub(super) fn type_kw_offset(p: &Parser) -> Option<usize> {
    let mut i = usize::from(p.at(K::OpaqueKw));
    if ownership_word(p, i).is_some() {
        i += 1;
    }
    if p.nth(i) == K::Ident && (word_at(p, i, "unboxed") || word_at(p, i, "untagged")) {
        i += 1;
    }
    (p.nth(i) == K::TypeKw).then_some(i)
}

fn at_type_decl_head(p: &Parser) -> bool {
    type_kw_offset(p).is_some_and(|i| i > 0)
}

fn at_modified_type(p: &Parser, after: K) -> bool {
    type_kw_offset(p).is_some_and(|i| i > 0 && p.nth(i + 1) == after)
}

fn reject_modifiers_before(p: &mut Parser, what: &str) {
    let start = p.raw().start;
    let m = p.start();
    while !p.at(K::TypeKw) && !p.at(K::Eof) {
        p.bump();
    }
    let end = p.toks[p.pos.saturating_sub(1)].end;
    p.complete(m, K::Error);
    p.error_at(
        codes::S007,
        p.span(start, end),
        format!("modifiers such as `linear` and `affine` are not allowed on `{what}` declarations"),
    );
}

fn modified_kind_decl(p: &mut Parser) {
    let tok = p.raw();
    p.error_at(
        codes::S007,
        p.span(tok.start, tok.end),
        "`linear` and `affine` are not allowed on `kind` declarations".into(),
    );
    let m = p.start();
    p.bump();
    p.complete(m, K::Error);
    super::type_let::kind_decl(p);
}

fn modified_error_decl(p: &mut Parser) {
    reject_modifiers_before(p, "type error");
    error_decl(p);
}

fn modified_module_type_decl(p: &mut Parser) {
    reject_modifiers_before(p, "type module");
    module_type_decl(p);
}

/// Whether a type or `forall` parameter list bound a variable literally named `of`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OfParam {
    Bound,
    Unbound,
}

/// `name`, `(name : Kind)`, or (when `allow_ownership`) `(linear|affine name [: Kind])`.
pub(super) fn type_params(p: &mut Parser) -> OfParam {
    type_params_with(p, false)
}

fn type_params_with(p: &mut Parser, allow_ownership: bool) -> OfParam {
    let mut of_param = OfParam::Unbound;
    while matches!(p.current(), K::Ident | K::LParen) {
        let m = p.start();
        if p.at(K::Ident) {
            if p.text_of(p.raw()) == "of" {
                of_param = OfParam::Bound;
            }
            p.bump();
        } else if paren_type_param(p, allow_ownership) == OfParam::Bound {
            of_param = OfParam::Bound;
        }
        p.complete(m, K::TypeParam);
    }
    of_param
}

/// One parenthesized binder in a `forall`: `(linear a)`, `(affine a)`,
/// `(linear a : Kind)`, `(affine a : Kind)`, or `(a : Kind)`.
pub(super) fn forall_param(p: &mut Parser) -> OfParam {
    let m = p.start();
    let of_param = paren_type_param(p, true);
    p.complete(m, K::TypeParam);
    of_param
}

fn paren_type_param(p: &mut Parser, allow_ownership: bool) -> OfParam {
    let opener = p.raw();
    p.bump();
    p.push(Ctx::Bracket);
    let mut of_param = OfParam::Unbound;
    if let Some(kw) = ownership_word(p, 0)
        && p.nth(1) == K::Ident
    {
        if !allow_ownership {
            let tok = p.raw();
            p.error_at(
                codes::S007,
                p.span(tok.start, tok.end),
                "`linear` and `affine` binder modifiers are only allowed in `forall` and `class` parameter lists".into(),
            );
        }
        p.bump_as(kw);
        if p.text_of(p.raw()) == "of" {
            of_param = OfParam::Bound;
        }
        p.bump();
        if p.eat(K::Colon) {
            types::kind(p);
        }
    } else {
        if p.at(K::Ident) && p.text_of(p.raw()) == "of" {
            of_param = OfParam::Bound;
        }
        if p.expect(K::Ident) && p.expect(K::Colon) {
            types::kind(p);
        }
    }
    p.pop();
    p.expect_closer(K::RParen, opener);
    of_param
}

/// `[opaque] [linear | affine] [unboxed | untagged] type Name params …`.
fn type_decl(p: &mut Parser) {
    let m = p.start();
    p.eat(K::OpaqueKw);
    let own_tok = ownership_word(p, 0).map(|kw| {
        let tok = p.raw();
        p.bump_as(kw);
        tok
    });
    // `unboxed type`, `opaque unboxed type`, `linear unboxed type`, `untagged type`
    if p.at_word("unboxed") || p.at_word("untagged") {
        p.bump();
    }
    if p.expect(K::TypeKw) {
        // `alias` is a word only here: a type name is capitalized
        let alias = p.at_word("alias") && p.nth(1) == K::Con;
        if alias {
            if let Some(tok) = own_tok {
                p.error_at(
                    codes::S007,
                    p.span(tok.start, tok.end),
                    "`linear` and `affine` are not allowed on `type alias` declarations".into(),
                );
            }
            p.bump();
        }
        if p.expect(K::Con) {
            let of_param = type_params(p);
            if alias {
                if p.expect(K::Eq) {
                    types::type_(p);
                }
            } else if p.eat(K::Eq) {
                variants(p, true, of_param);
            }
            while p.at(K::DerivingKw) {
                deriving(p);
            }
            super::native::type_override(p);
        }
    }
    p.complete(m, K::TypeDecl);
}
