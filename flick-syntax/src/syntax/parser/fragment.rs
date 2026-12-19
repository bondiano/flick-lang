//! User code inside a plugin block: the longest expression, type or pattern
//! that starts at a token of the body, or a declaration, parsed with the
//! layout of where it stands in the file. The compiler parses the holes a
//! plugin asks for this way, and the declarations a plugin gives.

use super::build::build;
use super::types::type_;
use super::{Ctx, Done, EntryMode, K, Parse, Parser, decl, expr, pattern};
use crate::diagnostics::Diagnostic;
use crate::source::FileId;
use crate::syntax::cst::{Node, Token};
use crate::syntax::heads::HeadCatalog;
use crate::syntax::lexer::{RawToken, lex};
use crate::syntax::validate;

/// An expression or a type of the body and where it ends.
pub struct Fragment {
    pub tree: Node,
    /// The end of its last token.
    pub end: u32,
    pub diagnostics: Vec<Diagnostic>,
}

/// The heads of plugin blocks a fragment's module imports: blocks inside
/// the fragment start with them.
pub type Heads<'t> = &'t [&'t str];

/// Parses a REPL phrase: declarations or the REPL-only `let! <pattern> = <expr>`
/// binding form. Module parsing ([`crate::syntax::parse`]) rejects `let!` with
/// `FLICK-S019`.
pub fn parse_repl_phrase(text: &str, file: FileId) -> Parse {
    parse_repl_phrase_with_catalog(text, file, &HeadCatalog::EMPTY)
}

/// [`parse_repl_phrase`] with a plugin [`HeadCatalog`].
pub fn parse_repl_phrase_with_catalog(text: &str, file: FileId, catalog: &HeadCatalog) -> Parse {
    let (raw, mut diagnostics) = lex(text, file);
    let mut p = Parser::new(text, file, &raw, catalog);
    p.entry_mode = EntryMode::ReplPhrase;
    decl::source_file(&mut p);
    diagnostics.append(&mut p.errors);
    let tree = build(&raw, p.events);
    diagnostics.extend(validate::check(&tree, text, file, false));
    Diagnostic::sort_by_span(&mut diagnostics);
    Parse { tree, diagnostics }
}

/// The longest expression `tokens`, tokens of the module text `text` from
/// some token of a block on, start with; `None` when none starts there.
pub fn parse_expr_at<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
) -> Option<Fragment> {
    parse_expr_at_with_catalog(text, file, tokens, heads, &HeadCatalog::EMPTY)
}

/// [`parse_expr_at`] with a plugin [`HeadCatalog`].
pub fn parse_expr_at_with_catalog<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
) -> Option<Fragment> {
    fragment(text, file, tokens, heads, catalog, expr::expr, false)
}

/// [`parse_expr_at`] for a body, as after the `=` of a `let`: one that
/// starts a line is the lines of a block at its column.
pub fn parse_body_at<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
) -> Option<Fragment> {
    parse_body_at_with_catalog(text, file, tokens, heads, &HeadCatalog::EMPTY)
}

/// [`parse_body_at`] with a plugin [`HeadCatalog`].
pub fn parse_body_at_with_catalog<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
) -> Option<Fragment> {
    fragment(text, file, tokens, heads, catalog, body, false)
}

/// [`parse_body_at`] for a body whose calls take the lines under them as
/// arguments, one each: `div props`, then a line for each child.
pub fn parse_lines_at<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
) -> Option<Fragment> {
    parse_lines_at_with_catalog(text, file, tokens, heads, &HeadCatalog::EMPTY)
}

/// [`parse_lines_at`] with a plugin [`HeadCatalog`].
pub fn parse_lines_at_with_catalog<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
) -> Option<Fragment> {
    fragment(text, file, tokens, heads, catalog, lines, true)
}

/// [`body`], whose lines may also stand on the line of its head, separated
/// by `;` as in braces: `ui { a; b }`.
fn lines(p: &mut Parser) -> Option<Done> {
    if p.raw().line_start || !semicolon_ahead(p) {
        return body(p);
    }
    let m = p.start();
    p.push(Ctx::Aligned { col: p.col() });
    p.items(expr::stmt, true, |_| false);
    p.pop();
    Some(p.complete(m, K::Block))
}

/// Whether a `;` outside brackets comes before what closes the body.
fn semicolon_ahead(p: &Parser) -> bool {
    let mut depth = 0u32;
    for t in &p.toks[p.pos..] {
        match t.kind {
            K::LParen | K::LBracket | K::LBrace => depth += 1,
            K::RParen | K::RBracket | K::RBrace if depth == 0 => return false,
            K::RParen | K::RBracket | K::RBrace => depth -= 1,
            K::Semi if depth == 0 => return true,
            _ => {}
        }
    }
    false
}

fn body(p: &mut Parser) -> Option<Done> {
    if !p.raw().line_start {
        return expr::expr(p);
    }
    let m = p.start();
    p.push(Ctx::Aligned { col: p.col() });
    p.items(expr::stmt, false, |_| false);
    p.pop();
    Some(p.complete(m, K::Block))
}

/// [`parse_expr_at`] for a type.
pub fn parse_type_at<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
) -> Option<Fragment> {
    parse_type_at_with_catalog(text, file, tokens, heads, &HeadCatalog::EMPTY)
}

/// [`parse_type_at`] with a plugin [`HeadCatalog`].
pub fn parse_type_at_with_catalog<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
) -> Option<Fragment> {
    fragment(text, file, tokens, heads, catalog, type_, false)
}

/// [`parse_expr_at`] for a pattern.
pub fn parse_pat_at<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
) -> Option<Fragment> {
    parse_pat_at_with_catalog(text, file, tokens, heads, &HeadCatalog::EMPTY)
}

/// [`parse_pat_at`] with a plugin [`HeadCatalog`].
pub fn parse_pat_at_with_catalog<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
) -> Option<Fragment> {
    fragment(
        text,
        file,
        tokens,
        heads,
        catalog,
        pattern::as_pattern,
        false,
    )
}

/// The declaration `tokens` start with, its tree the declaration itself.
pub fn parse_decl_at<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
) -> Option<Fragment> {
    parse_decl_at_with_catalog(text, file, tokens, heads, &HeadCatalog::EMPTY)
}

/// [`parse_decl_at`] with a plugin [`HeadCatalog`].
pub fn parse_decl_at_with_catalog<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
) -> Option<Fragment> {
    let mut found = fragment(
        text,
        file,
        tokens,
        heads,
        catalog,
        |p| Some(decl::declaration(p)),
        false,
    )?;
    let inner = found.tree.nodes().next()?.clone();
    found.tree = inner;
    Some(found)
}

/// The declarations `tokens` hold, in a `SourceFile`.
pub fn parse_decls_at<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
) -> Option<Fragment> {
    parse_decls_at_with_catalog(text, file, tokens, heads, &HeadCatalog::EMPTY)
}

/// [`parse_decls_at`] with a plugin [`HeadCatalog`].
pub fn parse_decls_at_with_catalog<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
) -> Option<Fragment> {
    fragment(
        text,
        file,
        tokens,
        heads,
        catalog,
        |p| Some(decl::declarations(p)),
        false,
    )
}

fn fragment<'t>(
    text: &'t str,
    file: FileId,
    tokens: &[Token],
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
    parse: fn(&mut Parser) -> Option<Done>,
    line_children: bool,
) -> Option<Fragment> {
    let raw: Vec<RawToken> = tokens
        .iter()
        .skip_while(|t| t.kind.is_trivia())
        .map(|t| RawToken {
            kind: t.kind,
            start: t.start,
            end: t.end,
        })
        .collect();
    let last = raw.last()?.end;
    let mut p = Parser::new(text, file, &raw, catalog);
    p.plugin_heads.extend(heads);
    p.line_children = line_children;
    place(&mut p, text, last);
    // a fragment that starts a line is a block of its own, as a body is
    if p.raw().line_start {
        p.push_aligned_here();
    } else {
        p.push(Ctx::Inline {
            threshold: p.raw().line_indent,
        });
    }
    parse(&mut p)?;
    p.pop();
    let end = p.prev_end();
    let used: Vec<RawToken> = raw.into_iter().take_while(|t| t.end <= end).collect();
    Some(Fragment {
        tree: build(&used, p.events),
        end,
        diagnostics: p.errors,
    })
}

/// Columns of the tokens on the line the fragment starts on, which
/// `Parser::new` counts from the fragment, and the end of the fragment's
/// tokens as the end of the file.
fn place(p: &mut Parser, text: &str, end: u32) {
    let first = p.toks[0].start as usize;
    let line = text[..first].rfind('\n').map_or(0, |i| i + 1);
    let before = &text[line..first];
    let column = |s: &str| u32::try_from(s.chars().count()).expect("columns fit in u32");
    let col = column(before);
    let indent = column(&before[..before.len() - before.trim_start().len()]);
    let starts_line = before.trim().is_empty();
    for (i, t) in p.toks.iter_mut().enumerate() {
        if i > 0 && t.line_start {
            break;
        }
        t.col += col;
        t.line_indent = indent;
        t.line_start = i == 0 && starts_line;
    }
    let eof = p.toks.last_mut().expect("an end of file");
    eof.start = end;
    eof.end = end;
}

/// A REPL `let! <pattern> = <expr>` after `let!`.
pub(super) fn let_bang_rest(p: &mut Parser, m: super::Marker) {
    super::pattern::as_pattern(p);
    if p.eat(K::Colon) {
        super::types::type_(p);
    }
    if p.expect(K::Eq) {
        p.body(K::Block, super::expr::stmt);
    }
    p.complete(m, K::LetDecl);
}
