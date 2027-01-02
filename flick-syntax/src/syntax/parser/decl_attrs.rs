/// Context that bounds where an inline attribute's arguments stop.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AttrStop {
    Member,
    Variant,
    RecordField,
}

fn starts_record_field_after_attr(p: &Parser) -> bool {
    let is_label = |k: K| k == K::Ident || k.is_record_label();
    (is_label(p.current()) && p.nth(1) == K::Colon)
        || (p.at(K::MutKw) && is_label(p.nth(1)) && p.nth(2) == K::Colon)
}

/// `@name argument…` or `@ns.name argument…`: an attribute of a declaration,
/// a constructor variant, or a record type field. Its arguments are words,
/// strings, and numbers (including negative numbers such as `-1`), which
/// commas may separate; before a declaration a word may be capitalized.
pub(super) fn attribute(p: &mut Parser) {
    attribute_with(p, AttrStop::Member);
}

pub(super) fn attribute_with(p: &mut Parser, stop: AttrStop) {
    let m = p.start();
    p.bump();
    let conditional = p.at_word("no_alloc");
    let mut mode_attribute = p.at_word("optimize") || p.at_word("specialize");
    if p.at(K::Ident) || p.current().is_keyword() {
        p.bump_as(K::Ident);
        if p.raw().kind == K::Dot
            && p.adjacent()
            && let Some(next) = p.toks.get(p.pos + 1)
            && next.start == p.raw().end
            && (next.kind == K::Ident || next.kind.is_keyword())
        {
            mode_attribute = false;
            p.bump();
            p.bump_as(K::Ident);
        }
    } else {
        p.expect(K::Ident);
    }
    if conditional && p.at(K::WhenKw) && !p.raw().line_start {
        p.push(Ctx::Inline {
            threshold: u32::MAX,
        });
        p.bump();
        when_cond(p);
        p.pop();
        p.complete(m, K::Attribute);
        return;
    }
    // words, strings, numbers and commas on the attribute's line:
    // `@ts "ReadonlyArray<{0}>"`, `@default -1`, `@capability Send when Send k, Send v`;
    // each attribute's validator rejects the shapes it does not take
    loop {
        if p.raw().line_start {
            break;
        }
        if stop == AttrStop::Variant && p.at(K::ForallKw) {
            break;
        }
        // Inline record field (`{ @skip x : Int }`, `{ @skip mut x : Int }`)
        // starts the field, not an argument.
        if stop == AttrStop::RecordField && starts_record_field_after_attr(p) {
            break;
        }
        // Keep malformed mode lists on the attribute so its validator diagnoses
        // them without consuming the declaration on the following line.
        if matches!(p.current(), K::String | K::Number | K::BigInt)
            || (mode_attribute && matches!(p.current(), K::LParen | K::RParen | K::Eq))
        {
            p.bump();
        } else if p.at(K::Minus) && matches!(p.nth(1), K::Number | K::BigInt) {
            p.bump();
            p.bump();
        } else if p.at(K::Ident) || p.current().is_keyword() {
            p.bump_as(K::Ident);
        } else if p.at(K::Comma) || (stop == AttrStop::Member && p.at(K::Con)) {
            // a constructor variant's attribute stops at its constructor: `| @x A`
            p.bump();
        } else {
            break;
        }
    }
    p.complete(m, K::Attribute);
}
