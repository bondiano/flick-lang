//! Types, rows, capture qualifiers and kinds (kinds share the type grammar),
//! with the index expressions of type-level functions: literals, lists,
//! operators, `fun`, `if`, `match` and local `let`s, allowed wherever a
//! type is.

use super::{Ctx, Done, K, Parser, Sep, Tok, TypeContext, decl, expr, pattern};
use crate::diagnostics::{Diagnostic, Edit, codes};

pub(super) fn kind(p: &mut Parser) {
    let enclosing = p.type_context;
    p.type_context = TypeContext::Kind;
    type_(p);
    p.type_context = enclosing;
}

/// `forall a b. T`, `C => T` or an arrow type.
pub(super) fn type_(p: &mut Parser) -> Option<Done> {
    if !p.enter() {
        return None;
    }
    let done = if p.at_word("exists") && p.nth(1) == K::Con && p.nth(2) == K::Colon {
        let m = p.start();
        p.bump();
        if p.expect(K::Con) && p.expect(K::Colon) {
            type_(p);
            if p.expect(K::Dot) {
                type_(p);
            }
        }
        Some(p.complete(m, K::ExistsType))
    } else if matches!(p.current(), K::FunKw | K::Backslash) {
        Some(fun_type(p))
    } else if p.at(K::IfKw) {
        Some(if_type(p))
    } else if p.at(K::MatchKw) {
        Some(match_type(p))
    } else if p.at(K::ForallKw) {
        let m = p.start();
        p.bump();
        let mut any = false;
        while matches!(p.current(), K::Ident | K::LParen) {
            any = true;
            if p.at(K::Ident) {
                p.bump();
            } else {
                decl::forall_param(p);
            }
        }
        if !any {
            p.error_expected("a type variable");
        }
        if p.expect(K::Dot) {
            type_(p);
        }
        Some(p.complete(m, K::ForallType))
    } else {
        arrow(p).map(|lhs| {
            if p.at(K::FatArrow) {
                let m = p.precede(lhs);
                p.bump();
                type_(p);
                p.complete(m, K::ConstrainedType)
            } else {
                lhs
            }
        })
    };
    p.leave();
    done
}

/// Whether the upcoming tokens start a named arrow parameter `(name : T)`.
fn at_named_param(p: &Parser) -> bool {
    p.type_context == TypeContext::Type
        && p.at(K::LParen)
        && p.nth(1) == K::Ident
        && p.nth(2) == K::Colon
}

/// `(name : T)`: parameter name kept as a direct `Ident` token, never a `NameType`.
fn named_param(p: &mut Parser) -> Done {
    let m = p.start();
    let opener = p.raw();
    p.bump();
    p.push(Ctx::Bracket);
    p.bump();
    p.bump();
    type_(p);
    p.pop();
    p.expect_closer(K::RParen, opener);
    p.complete(m, K::NamedParamType)
}

/// `A -> B`, `A ->{r; e} B`, `A ->{} B`, `A ->Set B`; right associative.
fn arrow(p: &mut Parser) -> Option<Done> {
    let lhs = if p.at(K::Tilde) {
        let m = p.start();
        p.bump();
        if at_named_param(p) {
            named_param(p);
        } else {
            union(p);
        }
        p.complete(m, K::SuspendedType)
    } else if p.at_word("erased") && starts_erased_type(p) && erased_arrow_ahead(p) {
        let m = p.start();
        p.bump();
        if at_named_param(p) {
            named_param(p);
        } else {
            union(p);
        }
        p.complete(m, K::ErasedType)
    } else if at_named_param(p) {
        named_param(p)
    } else {
        union(p)?
    };
    if !p.at(K::Arrow) {
        return Some(lhs);
    }
    let m = p.precede(lhs);
    p.bump();
    // An annotation touches its arrow. With a space the result starts here.
    if p.raw().kind == K::LBrace && p.adjacent() {
        if record_ahead(p) {
            spaceless_record(p);
        } else {
            effect_annot(p);
        }
    } else if p.type_context == TypeContext::Type
        && p.at(K::Con)
        && p.adjacent()
        && named_effect_ahead(p)
    {
        // The same spread as `->{...Set}`, with only the name in the source.
        let annot = p.start();
        let row = p.start();
        let spread = p.start();
        atom(p);
        p.complete(spread, K::RowSpread);
        p.complete(row, K::Row);
        p.complete(annot, K::EffectAnnot);
    }
    type_(p);
    Some(p.complete(m, K::ArrowType))
}

/// A separate result must follow the qualified name. In `A->B` or
/// `A->M.B->C` the name itself is still the result.
fn named_effect_ahead(p: &Parser) -> bool {
    let mut i = p.pos + 1;
    while let [dot, name, ..] = &p.toks[i..]
        && dot.kind == K::Dot
        && name.kind == K::Con
        && dot.start == p.toks[i - 1].end
        && name.start == dot.end
    {
        i += 2;
    }
    let offset = i - p.pos;
    at_type_arg(p, offset)
        || matches!(
            p.nth(offset),
            K::ForallKw | K::Tilde | K::FunKw | K::Backslash | K::IfKw | K::MatchKw
        )
}

fn starts_erased_type(p: &Parser) -> bool {
    p.sep_at(p.pos + 1).is_none()
        && matches!(
            p.nth(1),
            K::LParen | K::Con | K::Ident | K::LBrace | K::LBracket
        )
}

/// Whether `erased` at `p.pos` is followed by a type expression and `->` at
/// delimiter depth 0 (`docs/reference/syntax.md`: "`erased` before a witness
/// type argument followed by `->`"). Without `->`, `erased` stays an ordinary
/// type variable applied to its arguments.
fn erased_arrow_ahead(p: &Parser) -> bool {
    let mut depth = 0u32;
    for i in p.pos + 1..p.toks.len() {
        let kind = p.toks[i].kind;
        if depth > 0 {
            match kind {
                K::Eof => return false,
                K::LParen | K::LBracket | K::LBrace => depth += 1,
                K::RParen | K::RBracket | K::RBrace => depth -= 1,
                _ => {}
            }
            continue;
        }
        if p.sep_at(i).is_some() {
            return false;
        }
        match kind {
            K::Arrow => return i > p.pos + 1,
            K::LParen | K::LBracket | K::LBrace => depth += 1,
            K::Dot | K::Caret | K::Underscore => {}
            k if starts_atom(k) || (k.is_binary_op() && k != K::OrElse) => {}
            _ => return false,
        }
    }
    false
}

fn field_mode(p: &Parser, tok: Tok) -> Option<K> {
    match tok.kind {
        K::MutKw => Some(K::MutKw),
        K::Ident if p.text_of(tok) == "atomic" => Some(K::AtomicKw),
        _ => None,
    }
}

/// Require a label (optionally followed by `?`) and colon after any modes:
/// `{atomic s}` can be a row application and `->{mut s}` a local-state effect.
fn is_record_start(p: &Parser, offset: usize) -> bool {
    let words = &p.toks[p.pos + offset..];
    if words.first().is_some_and(|t| t.kind == K::At) {
        return true;
    }
    for i in 0..words.len() {
        let tok = words[i];
        let next = words.get(i + 1).map(|t| t.kind);
        let next2 = words.get(i + 2).map(|t| t.kind);
        if next == Some(K::Colon) || (next == Some(K::Question) && next2 == Some(K::Colon)) {
            return tok.kind == K::Ident || tok.kind.is_record_label();
        }
        if field_mode(p, tok).is_none() || p.sep_at(p.pos + offset + i + 1).is_some() {
            break;
        }
    }
    false
}

/// Whether the `{` here opens a record type, `{ f : T; … }`: a row never
/// starts `name :` or `@attr`.
fn record_ahead(p: &Parser) -> bool {
    is_record_start(p, 1)
}

/// `a ->{ f : T }`, meant as an arrow to a record: reported with the space
/// that makes it one, then read as that.
fn spaceless_record(p: &mut Parser) {
    let brace = p.raw();
    let at = p.span(brace.start, brace.start);
    let message = "`->{` starts an effect annotation; an arrow to a record type is written `-> {`";
    let diagnostic = Diagnostic::error(codes::S007, message, p.span(brace.start, brace.end))
        .with_safe_fix(|| {
            let space = Edit {
                span: at,
                replacement: " ".into(),
            };
            ("put a space between `->` and `{`", vec![space])
        });
    p.report(diagnostic);
}

fn effect_annot(p: &mut Parser) {
    let m = p.start();
    let opener = p.raw();
    p.bump();
    p.push(Ctx::Bracket);
    if p.raw().kind != K::RBrace {
        // without `;` the errors are none, as in `->{A, B}`
        row(p, true);
        if !p.at(K::RBrace) && p.expect(K::Semi) {
            row(p, false);
        }
    }
    p.pop();
    p.expect_closer(K::RBrace, opener);
    p.complete(m, K::EffectAnnot);
}

/// One side of an effect annotation: `none`, `r`, `A, B | r`, `r1 + r2`, or
/// nothing for an empty row, as in `->{; E}`. Only a row of services holds
/// local state.
fn row(p: &mut Parser, services: bool) {
    let m = p.start();
    if !matches!(p.current(), K::Semi | K::RBrace) {
        row_items(p, services);
    }
    p.complete(m, K::Row);
}

/// The items of a row.
fn row_items(p: &mut Parser, services: bool) {
    if matches!(p.current(), K::Semi | K::RBrace | K::Pipe) {
        p.error_expected("a row (write `none` for an empty row)");
    } else {
        row_item(p, services);
        while p.eat(K::Comma) {
            row_item(p, services);
        }
    }
    if p.at(K::Pipe) {
        tail(p);
    }
}

/// An element, `mut s` of local state, `...Set` that merges a set, or
/// `-Element` and `-...Set` that take out of the row.
fn row_item(p: &mut Parser, services: bool) {
    let kind = match p.current() {
        K::MutKw if services => return local_row(p),
        K::DotDotDot => K::RowSpread,
        K::Minus => K::RowOmit,
        _ => {
            union(p);
            return;
        }
    };
    let m = p.start();
    p.bump();
    if kind == K::RowOmit {
        p.eat(K::DotDotDot);
    }
    app(p);
    p.complete(m, kind);
}

/// `mut s`: the local state of region `s`.
fn local_row(p: &mut Parser) {
    let m = p.start();
    p.bump();
    // With a missing region and closing brace, keep the next signature intact.
    let next_signature = p.raw().line_start && p.nth(1) == K::Colon;
    if p.at(K::Ident) && !next_signature {
        let name = p.start();
        p.bump();
        p.complete(name, K::NameType);
    } else {
        p.error_expected("a local state region name");
    }
    p.complete(m, K::LocalRow);
}

fn tail(p: &mut Parser) {
    let m = p.start();
    p.bump();
    union(p);
    p.complete(m, K::RowTail);
}

/// `r1 + r2`: union of rows or capture sets, or sum of numbers; with the
/// other operators of terms on indices, at their binding powers.
pub(super) fn union(p: &mut Parser) -> Option<Done> {
    binary(p, 0)
}

fn binary(p: &mut Parser, min_bp: u8) -> Option<Done> {
    let mut lhs = app(p)?;
    loop {
        let op = p.current();
        let Some((left, right)) = op.binding_power().filter(|_| op != K::OrElse) else {
            break;
        };
        if left < min_bp {
            break;
        }
        let m = p.precede(lhs);
        p.bump();
        binary(p, right);
        let kind = if op == K::Plus {
            K::UnionType
        } else {
            K::BinaryType
        };
        lhs = p.complete(m, kind);
    }
    Some(lhs)
}

pub(super) fn at_atom_start(p: &Parser) -> bool {
    starts_atom(p.current())
}

pub(super) fn starts_atom(kind: K) -> bool {
    matches!(
        kind,
        K::Ident
            | K::Con
            | K::NoneKw
            | K::String
            | K::Number
            | K::Char
            | K::LParen
            | K::LBracket
            | K::LBrace
            | K::TodoKw
    )
}

/// A hole can be an argument (`List _`), but `and type` starts the next
/// equality in a module signature.
fn at_type_arg(p: &Parser, offset: usize) -> bool {
    if super::foreign_group::at_foreign_entry_type_stop(p, offset)
        || (offset == 0 && p.missing_record_separator())
    {
        return false;
    }
    let kind = p.nth(offset);
    (starts_atom(kind) || kind == K::Underscore)
        && !(kind == K::Ident && decl::word_at(p, offset, "and") && p.nth(offset + 1) == K::TypeKw)
}

fn app(p: &mut Parser) -> Option<Done> {
    let head = capture(p)?;
    if !at_type_arg(p, 0) {
        return Some(head);
    }
    let m = p.precede(head);
    while at_type_arg(p, 0) {
        capture(p);
    }
    Some(p.complete(m, K::AppType))
}

/// `T^c`, `T^{s}`, `T^(c + d)`.
pub(super) fn capture(p: &mut Parser) -> Option<Done> {
    let mut base = atom(p)?;
    while p.at(K::Caret) {
        let m = p.precede(base);
        p.bump();
        match p.current() {
            K::Ident | K::LParen | K::LBrace => {
                atom(p);
            }
            _ => p.error_expected("a capture set after `^`"),
        }
        base = p.complete(m, K::CaptureType);
    }
    Some(base)
}

pub(super) fn atom(p: &mut Parser) -> Option<Done> {
    if !p.enter() {
        return None;
    }
    let m = p.start();
    let kind = match p.current() {
        // a string is a label at the type level
        K::Ident | K::NoneKw | K::String => {
            p.bump();
            K::NameType
        }
        K::Con => {
            expr::con_path(p);
            K::NameType
        }
        K::LParen => {
            let opener = p.raw();
            p.bump();
            if p.raw().kind == K::RParen {
                p.bump();
                K::UnitType
            } else {
                p.push(Ctx::Bracket);
                type_(p);
                let kind = if p.at(K::Comma) {
                    while p.eat(K::Comma) && !p.at(K::RParen) {
                        type_(p);
                    }
                    K::TupleType
                } else {
                    K::ParenType
                };
                p.pop();
                p.expect_closer(K::RParen, opener);
                kind
            }
        }
        K::LBrace => brace_type(p),
        K::Number | K::Char => {
            p.bump();
            K::LitType
        }
        K::Minus if p.nth(1) == K::Number => {
            p.bump();
            p.bump();
            K::LitType
        }
        K::LBracket => {
            p.delimited(K::RBracket, |p| {
                type_(p);
            });
            K::ListType
        }
        K::Underscore => {
            p.bump();
            K::HoleType
        }
        K::TodoKw => {
            p.bump();
            K::TodoType
        }
        _ => {
            p.error_expected("a type");
            K::Error
        }
    };
    p.leave();
    Some(p.complete(m, kind))
}

/// `{ f : T; … | r }` record type, or `{A, B | r}` row; a set of services and
/// errors, `{A, B; E}`, holds its errors in a `Row` of their own.
fn brace_type(p: &mut Parser) -> K {
    let opener = p.raw();
    p.bump();
    let first = p.raw();
    if first.kind == K::RBrace {
        p.bump();
        return K::RowType;
    }
    let record = is_record_start(p, 0);
    if record {
        p.push(Ctx::Aligned { col: p.col() });
        p.flags.record_field = Some(|p| is_record_start(p, 0));
        p.items(record_type_field, true, |p| {
            p.at(K::Pipe) || p.at_aligned_catch()
        });
    } else {
        p.push(Ctx::Bracket);
        if first.kind != K::Semi {
            row_items(p, true);
        }
        if p.eat(K::Semi) {
            row(p, false);
        }
    }
    p.pop();
    p.expect_closer(K::RBrace, opener);
    if record { K::RecordType } else { K::RowType }
}

fn record_type_field(p: &mut Parser) {
    if p.at(K::Pipe) {
        return tail(p);
    }
    let m = p.start();
    while p.at(K::At) {
        decl::attribute_with(p, decl::AttrStop::RecordField);
        if p.sep() == Some(Sep::Next) {
            p.sep_taken = Some(p.pos);
        }
    }
    let mut has_mode = false;
    while p.current() != K::LayoutSep
        && !matches!(p.nth(1), K::Colon | K::Question)
        && let Some(kind) = field_mode(p, p.raw())
    {
        if has_mode {
            p.error_at(
                codes::S007,
                p.here_span(),
                "a record field can have only one access mode".into(),
            );
        }
        p.bump_as(kind);
        has_mode = true;
    }
    let ok = if p.at_record_label() {
        p.bump_as(K::Ident);
        true
    } else {
        p.expect(K::Ident)
    };
    if ok && p.at(K::Question) {
        if has_mode {
            p.error_at(
                codes::S007,
                p.here_span(),
                "optional record field `?` cannot be combined with `mut` or `atomic`; write `mut name : Option T` instead"
                    .into(),
            );
        }
        p.bump();
    }
    if ok && p.expect(K::Colon) {
        type_(p);
    }
    p.complete(m, K::RecordTypeField);
}

/// `fun x (a, b) -> body`: a type-level lambda.
fn fun_type(p: &mut Parser) -> Done {
    let m = p.start();
    p.bump();
    if !pattern::at_atom_start(p) {
        p.error_expected("a parameter");
    }
    while pattern::at_atom_start(p) {
        pattern::atom_pattern(p);
    }
    if p.expect(K::Arrow) {
        p.body(K::TypeBlock, block_item);
    }
    p.complete(m, K::FunType)
}

/// `if c then a else b`: both branches are required, as a type-level
/// expression always has a result.
fn if_type(p: &mut Parser) -> Done {
    let m = p.start();
    p.bump();
    type_(p);
    if p.expect(K::ThenKw) {
        p.body(K::TypeBlock, block_item);
        if p.expect(K::ElseKw) {
            if p.at(K::IfKw) && !p.raw().line_start {
                if_type(p);
            } else {
                p.body(K::TypeBlock, block_item);
            }
        }
    }
    p.complete(m, K::IfType)
}

/// `match t with | p -> body …`: the arms are tried in order.
fn match_type(p: &mut Parser) -> Done {
    let m = p.start();
    p.bump();
    type_(p);
    if p.expect(K::WithKw) {
        if !p.at(K::Pipe) {
            p.error_expected("a match arm `| pattern -> …`");
        }
        while p.at(K::Pipe) {
            let arm = p.start();
            p.bump();
            pattern::or_pattern(p);
            if p.expect(K::Arrow) {
                p.body(K::TypeBlock, block_item);
            }
            p.complete(arm, K::TypeArm);
        }
    }
    p.complete(m, K::MatchType)
}

/// An item of a type-level block: a local `let`, or the result.
pub(super) fn block_item(p: &mut Parser) {
    if p.at(K::LetKw) {
        local_let(p);
    } else {
        type_(p);
    }
}

/// `let name params = body` or `let pattern = body` in a type-level block.
fn local_let(p: &mut Parser) {
    let m = p.start();
    p.bump();
    if p.at(K::Ident) {
        let name = p.start();
        p.bump();
        p.complete(name, K::VarPat);
        if pattern::at_atom_start(p) {
            let params = p.start();
            while pattern::at_atom_start(p) {
                pattern::atom_pattern(p);
            }
            p.complete(params, K::Params);
        }
    } else {
        pattern::pattern(p);
    }
    if p.expect(K::Eq) {
        p.body(K::TypeBlock, block_item);
    }
    p.complete(m, K::TypeLet);
}
