//! Parsing headers and reading enclosing function signatures for expression-position
//! `sql`, `sql scope`, and `sql order` blocks.

use flick_plugin::{Block, Diagnostic, Span, TokenKind};

use super::parse::{self, Tok};
use crate::table::MALFORMED;

/// What kind of expression-position `sql` block is being compiled.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FragmentKind {
    Scope,
    Order,
    Expr,
}

/// Table bindings declared in the header of `sql scope` or `sql order`.
pub enum FragmentTables {
    /// Table aliases come from the enclosing `Sql.Scope` / `Sql.Order` signature.
    FromSignature,
    /// `sql scope (a in Articles, u in Users) { … }`
    Explicit(Vec<(Tok, Vec<Tok>, Span)>),
    /// `sql scope on row { … }`
    Poly(Tok),
}

/// Parsed header of an expression-position `sql` block.
pub enum BlockHeader {
    Query(Option<Tok>),
    Fragment(FragmentKind, FragmentTables),
}

/// Parses the header arguments of an expression-position `sql` block.
pub fn parse_header(block: &Block) -> Result<BlockHeader, Diagnostic> {
    let raw = block.arguments();
    let toks = parse::tokens(block, raw);
    let Some(first) = toks.first() else {
        return Ok(BlockHeader::Query(None));
    };
    let fragment = match first.text.as_str() {
        "scope" => Some(FragmentKind::Scope),
        "order" => Some(FragmentKind::Order),
        "expr" => Some(FragmentKind::Expr),
        _ => None,
    };
    if let Some(kind) = fragment {
        let rest = &toks[1..];
        let kw = first.text.as_str();
        if rest.is_empty() {
            return Ok(BlockHeader::Fragment(kind, FragmentTables::FromSignature));
        }
        if rest[0].text == "on" {
            if let [_, alias] = rest
                && alias.kind == TokenKind::Ident
            {
                return Ok(BlockHeader::Fragment(
                    kind,
                    FragmentTables::Poly(alias.clone()),
                ));
            }
            let at = rest.get(1).map_or(rest[0].span, |t| t.span);
            return Err(Diagnostic::error(
                format!("expected a lowercase alias after `on`: `sql {kw} on row {{ … }}`"),
                at,
            )
            .with_code(MALFORMED));
        }
        if rest.first().is_some_and(|t| t.text == "(") && rest.last().is_some_and(|t| t.text == ")")
        {
            let inner = &rest[1..rest.len() - 1];
            let bindings = parse_explicit_tables(inner, rest[0].span, kw)?;
            return Ok(BlockHeader::Fragment(
                kind,
                FragmentTables::Explicit(bindings),
            ));
        }
        return Err(Diagnostic::error(
            format!("expected `(alias in Table, …)` or `on alias` after `sql {kw}`"),
            rest[0].span,
        )
        .with_code(MALFORMED));
    }
    if toks.len() == 1 && first.kind == TokenKind::Ident {
        return Ok(BlockHeader::Query(Some(first.clone())));
    }
    let span = toks.get(1).map_or(first.span, |t| t.span);
    Err(Diagnostic::error(
        "expected a parameter binder, `scope`, `order`, or `expr` after `sql`",
        span,
    )
    .with_code(MALFORMED))
}

fn parse_explicit_tables(
    toks: &[Tok],
    open: Span,
    kw: &str,
) -> Result<Vec<(Tok, Vec<Tok>, Span)>, Diagnostic> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if matches!(toks[i].text.as_str(), "," | ";") {
            i += 1;
            continue;
        }
        let alias = &toks[i];
        if alias.kind != TokenKind::Ident {
            return Err(Diagnostic::error(
                format!("expected a lowercase alias in `sql {kw} (alias in Table)`"),
                alias.span,
            )
            .with_code(MALFORMED));
        }
        let Some(in_tok) = toks.get(i + 1) else {
            return Err(Diagnostic::error(
                format!("expected `in` after `{}`", alias.text),
                alias.span,
            )
            .with_code(MALFORMED));
        };
        if in_tok.text != "in" {
            return Err(Diagnostic::error(
                format!("expected `in` after `{}`", alias.text),
                in_tok.span,
            )
            .with_code(MALFORMED));
        }
        let mut j = i + 2;
        let mut path = Vec::new();
        while j < toks.len() {
            if matches!(toks[j].kind, TokenKind::Ident | TokenKind::Con) {
                path.push(toks[j].clone());
                j += 1;
                if toks.get(j).is_some_and(|t| t.text == ".") {
                    j += 1;
                    continue;
                }
            }
            break;
        }
        if path.is_empty() || path.last().is_none_or(|w| w.kind != TokenKind::Con) {
            let at = toks.get(i + 2).map_or(in_tok.span, |t| t.span);
            return Err(
                Diagnostic::error("expected a `sql table` name after `in`", at)
                    .with_code(MALFORMED),
            );
        }
        let span = Span {
            start: path[0].span.start,
            end: path.last().map_or(path[0].span.end, |w| w.span.end),
        };
        out.push((alias.clone(), path, span));
        i = j;
        if i < toks.len() {
            if !matches!(toks[i].text.as_str(), "," | ";") {
                return Err(Diagnostic::error(
                    "expected `,` or `)` after table binding",
                    toks[i].span,
                )
                .with_code(MALFORMED));
            }
            i += 1;
        }
    }
    if out.is_empty() {
        return Err(Diagnostic::error(
            format!("expected at least one `alias in Table` in `sql {kw} (…)`"),
            open,
        )
        .with_code(MALFORMED));
    }
    Ok(out)
}

/// The parameters the signature above the `let` declares, when it writes
/// the template's parameters as a record: `Sql.Template Pg { x : T } r`.
pub(super) fn declared(block: &Block) -> Option<Vec<String>> {
    declared_types(block).map(|ps| ps.into_iter().map(|(l, _)| l).collect())
}

/// The parameters the signature declares, each with its type as written.
pub fn declared_types(block: &Block) -> Option<Vec<(String, String)>> {
    let signature = block.signature.as_ref()?;
    let text = |s: Span| &signature.text[s.start as usize..s.end as usize];
    let tokens = &signature.tokens;
    let at = tokens.iter().rposition(|t| text(t.span) == "Template")?;
    // `Template <dialect> <contract> {` …
    let after_dialect = skip_type_atom(tokens, &text, at + 1)?;
    let params_idx = skip_type_atom(tokens, &text, after_dialect)?;
    tokens.get(params_idx).filter(|t| text(t.span) == "{")?;
    read_signature_record(signature, params_idx)
}

/// Skip one type-application argument atom (`Pg`, `Sql.Pg`, `(Contract …)`,
/// `{ … }`, `_`) starting at `idx`, returning the index of the next token.
fn skip_type_atom<'a>(
    tokens: &'a [flick_plugin::Token],
    text: &impl Fn(Span) -> &'a str,
    idx: usize,
) -> Option<usize> {
    let first = tokens.get(idx)?;
    match text(first.span) {
        "(" | "{" | "[" => {
            let mut depth = 0usize;
            for (i, t) in tokens.iter().enumerate().skip(idx) {
                match text(t.span) {
                    "(" | "{" | "[" => depth += 1,
                    ")" | "}" | "]" => {
                        depth -= 1;
                        if depth == 0 {
                            return Some(i + 1);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        _ => {
            let mut i = idx + 1;
            while tokens.get(i).is_some_and(|t| text(t.span) == ".") && i + 1 < tokens.len() {
                i += 2;
            }
            Some(i)
        }
    }
}

/// The table alias record declared in a `Sql.Scope`, `Sql.JoinScope`,
/// `Sql.Scoped`, or `Sql.Order` signature for bare `sql scope { … }` /
/// `sql order { … }`.
pub fn declared_fragment_tables(
    block: &Block,
    kind: FragmentKind,
) -> Option<Vec<(String, String)>> {
    let signature = block.signature.as_ref()?;
    let text = |s: Span| &signature.text[s.start as usize..s.end as usize];
    let tokens = &signature.tokens;
    let at = tokens.iter().rposition(|t| match kind {
        FragmentKind::Scope => matches!(text(t.span), "Scope" | "JoinScope" | "Scoped"),
        FragmentKind::Order => text(t.span) == "Order",
        FragmentKind::Expr => text(t.span) == "Expr",
    })?;
    // `Order d tables` and `Expr d tables n t` skip 1 arg;
    // `Scope d tags tables` and `JoinScope d tags tables` skip 2 args;
    // `Scoped d m tags tables` skips 3 args.
    let skip_count = match text(tokens[at].span) {
        "Order" | "Expr" => 1,
        "Scoped" => 3,
        _ => 2,
    };
    let mut idx = at + 1;
    for _ in 0..skip_count {
        idx = skip_type_atom(tokens, &text, idx)?;
    }
    tokens.get(idx).filter(|t| text(t.span) == "{")?;
    let fields = read_signature_record(signature, idx)?;
    // A column-constraint record (`{ tenant_id : Sql.Column ... }`) belongs to
    // `sql scope on row`, not a concrete alias map.
    if fields
        .iter()
        .any(|(_, ty)| ty.contains("Column ") || ty.contains(".Column "))
    {
        return None;
    }
    Some(fields)
}

fn read_signature_record(
    signature: &flick_plugin::Signature,
    open_idx: usize,
) -> Option<Vec<(String, String)>> {
    let text = |s: Span| &signature.text[s.start as usize..s.end as usize];
    let tokens = &signature.tokens;
    let mut depth = 0;
    let mut out: Vec<(String, String)> = Vec::new();
    let mut ty: Option<(String, Span)> = None;
    let flush = |ty: &mut Option<(String, Span)>, end: u32, out: &mut Vec<(String, String)>| {
        if let Some((label, start)) = ty.take() {
            let written = signature.text[start.end as usize..end as usize].trim();
            out.push((label, written.to_owned()));
        }
    };
    for (i, t) in tokens.iter().enumerate().skip(open_idx) {
        match text(t.span) {
            "{" | "(" | "[" => depth += 1,
            "}" | ")" | "]" => {
                depth -= 1;
                if depth == 0 {
                    flush(&mut ty, t.span.start, &mut out);
                    return Some(out);
                }
            }
            ";" if depth == 1 => flush(&mut ty, t.span.start, &mut out),
            // a line break separates fields as `;` does: the next `label :`
            // ends the field before it
            ":" if depth == 1 => {
                if let Some(label) = i.checked_sub(1).and_then(|j| tokens.get(j)) {
                    flush(&mut ty, label.span.start, &mut out);
                    ty = Some((text(label.span).to_owned(), t.span));
                }
            }
            _ => {}
        }
    }
    None
}
