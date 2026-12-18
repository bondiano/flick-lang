//! Recursive-descent parser with Pratt operators over the lexer's tokens.
//!
//! Layout (`docs/src/content/docs/reference/syntax.md`) is resolved here rather than by
//! inserting tokens: a stack of contexts decides whether a token that starts a
//! line separates statements ([`Sep::Next`]), closes the block ([`Sep::End`]) or
//! continues the current construct. The parser sees a boundary as the virtual
//! [`SyntaxKind::LayoutSep`], so every construct stops at it without special code.
//!
//! The parser emits start/token/finish events; [`build`] turns them into the
//! lossless tree, attaching trivia between nodes.

mod accessor;
mod build;
mod conditional;
mod contracts;
mod control;
mod decl;
mod decl_context;
mod expr;
mod fragment;
mod handlers;
mod holes;
mod layout;
mod native;
mod pack;
mod pattern;
mod plugin;
mod proofs;
mod report;
mod sections;
mod type_let;
mod types;
mod use_stmt;

use std::mem;
use std::num::NonZeroU32;

use SyntaxKind as K;
use build::{Event, build};

pub use fragment::{
    Fragment, Heads, parse_body_at, parse_body_at_with_catalog, parse_decl_at,
    parse_decl_at_with_catalog, parse_decls_at, parse_decls_at_with_catalog, parse_expr_at,
    parse_expr_at_with_catalog, parse_lines_at, parse_lines_at_with_catalog, parse_pat_at,
    parse_pat_at_with_catalog, parse_repl_phrase, parse_repl_phrase_with_catalog, parse_type_at,
    parse_type_at_with_catalog,
};

use super::cst::Node;
use super::heads::HeadCatalog;
use super::kind::{SyntaxKind, describe};
use super::lexer::{RawToken, lex};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::{FileId, Span};

pub struct Parse {
    pub tree: Node,
    pub diagnostics: Vec<Diagnostic>,
}

pub fn parse(text: &str, file: FileId) -> Parse {
    parse_with_heads_mode(text, file, &[], &HeadCatalog::EMPTY, false)
}

/// [`parse`] with a plugin [`HeadCatalog`].
pub fn parse_with_catalog(text: &str, file: FileId, catalog: &HeadCatalog) -> Parse {
    parse_with_heads_mode(text, file, &[], catalog, false)
}

/// [`parse`] of a part of a file whose imports expose the plugin heads
/// `heads`, as a declaration the formatter laid out.
pub fn parse_with_heads<'t>(text: &'t str, file: FileId, heads: Heads<'t>) -> Parse {
    parse_with_heads_mode(text, file, heads, &HeadCatalog::EMPTY, true)
}

/// [`parse_with_heads`] with a plugin [`HeadCatalog`].
pub fn parse_with_heads_and_catalog<'t>(
    text: &'t str,
    file: FileId,
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
) -> Parse {
    parse_with_heads_mode(text, file, heads, catalog, true)
}

fn parse_with_heads_mode<'t>(
    text: &'t str,
    file: FileId,
    heads: Heads<'t>,
    catalog: &'t HeadCatalog,
    allow_trailing_attribute: bool,
) -> Parse {
    let (raw, mut diagnostics) = lex(text, file);
    let mut p = Parser::new(text, file, &raw, catalog);
    p.plugin_heads.extend(heads);
    decl::source_file(&mut p);
    diagnostics.append(&mut p.errors);
    let tree = build(&raw, p.events);
    diagnostics.extend(super::validate::check(
        &tree,
        text,
        file,
        allow_trailing_attribute,
    ));
    Diagnostic::sort_by_span(&mut diagnostics);
    Parse { tree, diagnostics }
}

/// A non-trivia token with the layout facts the parser needs.
#[derive(Debug, Clone, Copy)]
struct Tok {
    kind: SyntaxKind,
    start: u32,
    end: u32,
    /// Column in characters from the start of its line.
    col: u32,
    /// First non-trivia token on its line.
    line_start: bool,
    /// Column of the first token of the line this token is on.
    line_indent: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Sep {
    Next,
    End,
}

#[derive(Debug, Clone, Copy)]
enum Ctx {
    /// Statements start at `col`; a line at a smaller column ends the block.
    Aligned { col: u32 },
    /// A block that began mid-line: lines indented deeper than the line it
    /// began on continue it, anything else ends it.
    Inline { threshold: u32 },
    /// Inside `( )`, `[ ]` and row braces line breaks are insignificant.
    Bracket,
}

pub(crate) struct Marker(usize);
#[derive(Clone, Copy)]
pub(crate) struct Done(usize);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum EntryMode {
    Module,
    ReplPhrase,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeContext {
    Type,
    /// Kind arrows are always pure, including `k->List k`.
    Kind,
}

const MAX_DEPTH: u32 = 200;

/// The list of items the current one belongs to: a `use` statement takes
/// the items after it as its body.
#[derive(Clone, Copy)]
struct Rest<'t> {
    /// Where the current item starts.
    start: usize,
    item: fn(&mut Parser<'t>),
    braces: bool,
    glue: fn(&Parser<'t>) -> bool,
    stop: fn(&Parser<'t>) -> bool,
}

pub(crate) struct Parser<'t> {
    text: &'t str,
    file: FileId,
    toks: Vec<Tok>,
    pos: usize,
    events: Vec<Event>,
    /// Layout context stack: `(ctx, saved_no_brace, innermost_aligned_col)`.
    ctx: Vec<(Ctx, bool, u32)>,
    /// Token whose `Sep::Next` the current block already consumed.
    sep_taken: Option<usize>,
    errors: Vec<Diagnostic>,
    last_error_at: Option<usize>,
    /// The current statement already has a syntax error; later ones in it are
    /// consequences and stay quiet.
    failed: bool,
    /// `provide e { … }` and `codec e { … }`: `{` ends the head expression.
    no_brace: bool,
    type_context: TypeContext,
    /// The heads of plugin blocks the imports so far exposed.
    plugin_heads: Vec<&'t str>,
    /// Data-driven plugin head classification catalog.
    catalog: &'t HeadCatalog,
    /// The lines under a call are its arguments, one each: a plugin asked
    /// for its body to be read so.
    line_children: bool,
    /// Whether this parse is a module or a REPL phrase (which allows top-level `let!`).
    entry_mode: EntryMode,
    depth: u32,
    rest: Option<Rest<'t>>,
    /// The nesting depth of the expression a `(` can end as a left operator
    /// section `(e op)`: only its top-level operator may. A left section
    /// clears it, which tells the `(` it ended as one.
    section_top: Option<u32>,
    /// The holes each open `(` owns, innermost last, and the barriers no
    /// hole crosses.
    owners: Vec<sections::Owner>,
}

/// Token kinds that continue the construct even at the column of the block.
fn continues(kind: SyntaxKind) -> bool {
    (kind.is_binary_op() && kind != K::Minus)
        || kind.is_closer()
        || matches!(
            kind,
            K::Pipe
                | K::ThenKw
                | K::ElseKw
                | K::WithKw
                | K::CatchKw
                | K::YieldKw
                | K::WhereKw
                | K::Eq
        )
}

impl<'t> Parser<'t> {
    fn new(text: &'t str, file: FileId, raw: &[RawToken], catalog: &'t HeadCatalog) -> Self {
        let toks = layout::collect_tokens(text, raw);
        let event_cap = toks.len().saturating_mul(3);
        Parser {
            text,
            file,
            toks,
            pos: 0,
            events: Vec::with_capacity(event_cap),
            ctx: Vec::with_capacity(16),
            sep_taken: None,
            errors: Vec::new(),
            last_error_at: None,
            failed: false,
            no_brace: false,
            type_context: TypeContext::Type,
            plugin_heads: Vec::new(),
            catalog,
            line_children: false,
            entry_mode: EntryMode::Module,
            depth: 0,
            rest: None,
            section_top: None,
            owners: Vec::new(),
        }
    }

    // ---- layout ----

    fn continues_at(&self, i: usize) -> bool {
        let kind = self.toks[i].kind;
        if kind.is_record_label()
            && self
                .toks
                .get(i + 1)
                .is_some_and(|next| matches!(next.kind, K::Eq | K::Colon))
        {
            return false;
        }
        continues(kind)
    }

    fn sep_at(&self, i: usize) -> Option<Sep> {
        let t = self.toks[i];
        // `Eof` always has `line_start == true`, so mid-line tokens fast-exit in one branch.
        if !t.line_start {
            return None;
        }
        if t.kind == K::Eof {
            return Some(Sep::End);
        }
        if self.sep_taken == Some(i) {
            return None;
        }
        match self.ctx.last().map_or(Ctx::Aligned { col: 0 }, |c| c.0) {
            Ctx::Aligned { col } if t.col < col => Some(Sep::End),
            Ctx::Aligned { col } if t.col == col && !self.continues_at(i) => Some(Sep::Next),
            Ctx::Aligned { .. } => None,
            Ctx::Inline { threshold } => (t.col <= threshold).then_some(Sep::End),
            Ctx::Bracket if t.kind.is_closer() => None,
            Ctx::Bracket => (t.col == 0 || t.col < self.aligned_col()).then_some(Sep::End),
        }
    }

    /// Column of the innermost aligned block (the top level is column 0).
    fn aligned_col(&self) -> u32 {
        self.ctx.last().map_or(0, |c| c.2)
    }

    fn sep(&self) -> Option<Sep> {
        self.sep_at(self.pos)
    }

    fn push(&mut self, ctx: Ctx) {
        let aligned = match ctx {
            Ctx::Aligned { col } => col,
            Ctx::Inline { .. } | Ctx::Bracket => self.aligned_col(),
        };
        self.ctx.push((ctx, self.no_brace, aligned));
        self.no_brace = false;
    }

    /// Starts a block aligned on the current token, which is its first item.
    fn push_aligned_here(&mut self) {
        self.push(Ctx::Aligned { col: self.col() });
        self.sep_taken = Some(self.pos);
    }

    fn pop(&mut self) {
        let (_, no_brace, _) = self.ctx.pop().expect("balanced layout contexts");
        self.no_brace = no_brace;
    }

    /// The current token's column, for blocks that align on it.
    fn col(&self) -> u32 {
        self.toks[self.pos].col
    }

    // ---- token access ----

    /// Kind of the `n`-th token ahead, or `LayoutSep` if a boundary comes first.
    fn nth(&self, n: usize) -> SyntaxKind {
        let last = self.toks.len() - 1;
        for k in 0..=n {
            let i = (self.pos + k).min(last);
            if self.sep_at(i).is_some() {
                return K::LayoutSep;
            }
            if k == n {
                return self.toks[i].kind;
            }
        }
        unreachable!()
    }

    fn current(&self) -> SyntaxKind {
        if self.sep_at(self.pos).is_some() {
            K::LayoutSep
        } else {
            self.toks[self.pos].kind
        }
    }

    fn at(&self, kind: SyntaxKind) -> bool {
        self.current() == kind
    }

    fn at_record_label(&self) -> bool {
        self.current().is_record_label()
    }

    /// The current token ignoring layout.
    fn raw(&self) -> Tok {
        self.toks[self.pos]
    }

    fn prev_end(&self) -> u32 {
        self.pos.checked_sub(1).map_or(0, |i| self.toks[i].end)
    }

    /// Whether the current token touches the previous one (no trivia between).
    fn adjacent(&self) -> bool {
        self.pos > 0 && self.raw().start == self.prev_end()
    }

    fn text_of(&self, tok: Tok) -> &'t str {
        &self.text[tok.start as usize..tok.end as usize]
    }

    /// Whether the current (visible) token is the identifier `word`.
    fn at_word(&self, word: &str) -> bool {
        self.at(K::Ident) && self.text_of(self.raw()) == word
    }

    fn bump(&mut self) {
        debug_assert_ne!(self.raw().kind, K::Eof, "bump at end of file");
        self.events.push(Event::Token(None));
        self.pos += 1;
    }

    /// Consumes the current token as `kind`: a word that is a keyword here.
    fn bump_as(&mut self, kind: SyntaxKind) {
        self.events.push(Event::Token(Some(kind)));
        self.pos += 1;
    }

    fn eat(&mut self, kind: SyntaxKind) -> bool {
        let hit = self.at(kind);
        if hit {
            self.bump();
        }
        hit
    }

    fn expect(&mut self, kind: SyntaxKind) -> bool {
        if self.eat(kind) {
            return true;
        }
        self.error_expected(describe(kind));
        false
    }

    /// Closing delimiters close their bracket even when dedented, so they are
    /// matched ignoring layout.
    fn expect_closer(&mut self, kind: SyntaxKind, opener: Tok) {
        if self.raw().kind == kind {
            self.bump();
            return;
        }
        let open = self.text_of(opener);
        let span = self.here_span();
        if !self.failed && self.last_error_at != Some(self.pos) {
            self.failed = true;
            self.last_error_at = Some(self.pos);
            let found = self.found();
            self.errors.push(
                Diagnostic::error(
                    codes::S008,
                    format!(
                        "expected {} to close `{open}`, found {found}",
                        describe(kind)
                    ),
                    span,
                )
                .with_related(self.span(opener.start, opener.end), "unclosed delimiter"),
            );
        }
    }

    // ---- markers ----

    fn start(&mut self) -> Marker {
        self.events.push(Event::Start {
            kind: None,
            forward_parent: None,
        });
        Marker(self.events.len() - 1)
    }

    #[allow(
        clippy::needless_pass_by_value,
        reason = "taking the marker completes it once"
    )]
    fn complete(&mut self, m: Marker, kind: SyntaxKind) -> Done {
        let Marker(at) = m;
        if let Event::Start { kind: k, .. } = &mut self.events[at] {
            *k = Some(kind);
        }
        self.events.push(Event::Finish);
        Done(at)
    }

    /// Starts a node that will wrap the already completed `done`.
    /// The kind a completed node was given.
    fn kind_of(&self, done: Done) -> Option<SyntaxKind> {
        match self.events.get(done.0) {
            Some(Event::Start { kind, .. }) => *kind,
            _ => None,
        }
    }

    fn precede(&mut self, done: Done) -> Marker {
        let m = self.start();
        let target = NonZeroU32::new(u32::try_from(m.0).expect("event count fits in u32"))
            .expect("precede marker always sits after index 0");
        if let Event::Start { forward_parent, .. } = &mut self.events[done.0] {
            *forward_parent = Some(target);
        }
        m
    }

    // ---- diagnostics ----

    fn span(&self, start: u32, end: u32) -> Span {
        Span::new(self.file, start, end)
    }

    /// Span of the current token, or the end of the previous one at a boundary.
    fn here_span(&self) -> Span {
        let t = self.raw();
        if t.kind == K::Eof || self.sep().is_some() {
            let end = self.prev_end();
            self.span(end, end)
        } else {
            self.span(t.start, t.end)
        }
    }

    /// Wraps the rest of the current statement in an `Error` node.
    fn recover(&mut self) {
        let m = self.start();
        while self.sep().is_none() && !(self.raw().kind.is_closer() && self.in_brackets()) {
            self.bump();
        }
        self.complete(m, K::Error);
    }

    fn in_brackets(&self) -> bool {
        !self.ctx.is_empty()
    }

    fn enter(&mut self) -> bool {
        if self.depth >= MAX_DEPTH {
            self.error_expected("less deeply nested code");
            if self.raw().kind != K::Eof {
                self.skip_too_deep();
            }
            return false;
        }
        self.depth += 1;
        true
    }

    /// The rest of a too deeply nested construct, to the end of its line or
    /// brackets, as one error: a long `a <| b <| …` nests no deeper.
    fn skip_too_deep(&mut self) {
        let (m, mut open) = (self.start(), 0u32);
        loop {
            match self.raw().kind {
                K::LParen | K::LBracket | K::LBrace => open += 1,
                kind if kind.is_closer() => open = open.saturating_sub(1),
                _ => {}
            }
            self.bump();
            let next = self.current();
            if matches!(next, K::Eof | K::LayoutSep) || next.is_closer() && open == 0 {
                break;
            }
        }
        self.complete(m, K::Error);
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    // ---- blocks ----

    /// Statements separated by line breaks at the block column, or by `;` in
    /// braces. `glue` lets an item start without a separator (e.g. SQL clauses).
    fn items(&mut self, item: fn(&mut Self), braces: bool, glue: fn(&Self) -> bool) {
        self.items_with_stop(item, braces, glue, |_| false);
    }

    fn items_with_stop(
        &mut self,
        item: fn(&mut Self),
        braces: bool,
        glue: fn(&Self) -> bool,
        stop: fn(&Self) -> bool,
    ) {
        let rest = Rest {
            start: self.pos,
            item,
            braces,
            glue,
            stop,
        };
        self.items_from(rest, true);
    }

    /// The items of `rest` from here; `may_start` when the first needs no
    /// separator before it. Whether there was one.
    fn items_from(&mut self, mut rest: Rest<'t>, mut may_start: bool) -> bool {
        let Rest {
            item,
            braces,
            glue,
            stop,
            ..
        } = rest;
        let outer_rest = self.rest;
        let mut any = false;
        let mut item_failed = false;
        loop {
            if braces && self.raw().kind == K::RBrace {
                break;
            }
            if stop(self) {
                break;
            }
            match self.sep() {
                Some(Sep::End) => break,
                Some(Sep::Next) => self.sep_taken = Some(self.pos),
                None if may_start || glue(self) => {}
                // the closer belongs to an enclosing bracket
                None if self.raw().kind.is_closer() && self.in_brackets() => break,
                // a `;` after a block on its own lines ends that block and
                // separates the items of the braces around it
                None if !braces && self.raw().kind == K::Semi && self.in_brackets() => break,
                None => {
                    if !item_failed {
                        self.unexpected();
                    }
                    self.recover();
                    continue;
                }
            }
            let before = self.pos;
            let outer = mem::replace(&mut self.failed, false);
            rest.start = before;
            self.rest = Some(rest);
            item(self);
            any = true;
            item_failed = self.failed;
            self.failed = outer || item_failed;
            may_start = false;
            while braces && self.eat(K::Semi) {
                may_start = true;
            }
            if self.pos == before {
                let t = self.raw();
                if t.kind == K::Eof || (t.kind.is_closer() && self.in_brackets()) {
                    break;
                }
                let m = self.start();
                self.bump();
                self.complete(m, K::Error);
            }
        }
        self.rest = outer_rest;
        any
    }
}

#[cfg(test)]
mod accessor_tests;
#[cfg(test)]
mod arrow_tests;
#[cfg(test)]
mod attr_tests;
#[cfg(test)]
mod branch_tests;
#[cfg(test)]
mod clause_tests;
#[cfg(test)]
mod contract_tests;
#[cfg(test)]
mod defer_tests;
#[cfg(test)]
mod deriving_tests;
#[cfg(test)]
mod exposing_tests;
#[cfg(test)]
mod field_mode_tests;
#[cfg(test)]
mod hole_tests;
#[cfg(test)]
mod let_else_tests;
#[cfg(test)]
mod native_tests;
#[cfg(test)]
mod operator_tests;
#[cfg(test)]
mod placeholder_tests;
#[cfg(test)]
mod plugin_tests;
#[cfg(test)]
mod proof_tests;
#[cfg(test)]
mod provide_tests;
#[cfg(test)]
mod result_tests;
#[cfg(test)]
mod section_owner_tests;
#[cfg(test)]
mod section_tests;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_classes;
#[cfg(test)]
mod type_let_tests;
#[cfg(test)]
mod use_tests;
