//! Block, brace, and delimited layout combinators for [`Parser`].

use std::mem;

use super::{Ctx, K, Parser, RawToken, Rest, Sep, SyntaxKind, Tok, codes};

#[inline]
fn char_width(slice: &str) -> u32 {
    if slice.is_ascii() {
        u32::try_from(slice.len()).expect("columns fit in u32")
    } else {
        u32::try_from(slice.chars().count()).expect("columns fit in u32")
    }
}

fn advance_multiline_col(slice: &str, col: &mut u32, line_has_token: &mut bool, is_trivia: bool) {
    if let Some((_, tail)) = slice.rsplit_once('\n') {
        *col = char_width(tail);
        *line_has_token = !is_trivia;
    } else {
        *col += char_width(slice);
    }
}

/// Drops trivia and computes each token's column and line-start facts.
pub(super) fn collect_tokens(text: &str, raw: &[RawToken]) -> Vec<Tok> {
    let mut toks = Vec::with_capacity(raw.len() / 2 + 1);
    let mut col = 0_u32;
    let mut line_has_token = false;
    let mut indent = 0_u32;
    for &t in raw {
        let kind = t.kind;
        match kind {
            K::Newline => {
                col = 0;
                line_has_token = false;
                continue;
            }
            K::Whitespace => {
                col += t.end - t.start;
                continue;
            }
            K::LineComment | K::DocComment => {
                col += char_width(&text[t.start as usize..t.end as usize]);
                continue;
            }
            K::BlockComment | K::Unknown => {
                advance_multiline_col(
                    &text[t.start as usize..t.end as usize],
                    &mut col,
                    &mut line_has_token,
                    true,
                );
                continue;
            }
            _ => {}
        }
        let line_start = !line_has_token;
        if line_start {
            indent = col;
        }
        toks.push(Tok {
            kind,
            start: t.start,
            end: t.end,
            col,
            line_start,
            line_indent: indent,
        });
        line_has_token = true;
        match kind {
            K::String => {
                let token = &text[t.start as usize..t.end as usize];
                if token.as_bytes().contains(&b'\n') {
                    advance_multiline_col(token, &mut col, &mut line_has_token, false);
                } else {
                    col += char_width(token);
                }
            }
            K::StringStart | K::StringMid | K::StringEnd | K::Char => {
                col += char_width(&text[t.start as usize..t.end as usize]);
            }
            _ => {
                // Identifiers, constructors, keywords, numbers, labels, and punctuation are single-line ASCII.
                col += t.end - t.start;
            }
        }
    }
    let end = u32::try_from(text.len()).expect("source fits in u32");
    toks.push(Tok {
        kind: K::Eof,
        start: end,
        end,
        col: 0,
        line_start: true,
        line_indent: 0,
    });
    toks
}

impl<'t> Parser<'t> {
    /// A following field on the same line must not be eaten as the
    /// previous field's last expression or type argument.
    pub(super) fn missing_record_separator(&self) -> bool {
        self.flags
            .record_field
            .is_some_and(|starts| !self.raw().line_start && starts(self))
    }

    /// Statements separated by line breaks at the block column, or by `;` in
    /// braces. `glue` lets an item start without a separator (e.g. SQL clauses).
    pub(super) fn items(&mut self, item: fn(&mut Self), braces: bool, glue: fn(&Self) -> bool) {
        self.items_with_stop(item, braces, glue, |_| false);
    }

    pub(super) fn items_with_stop(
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
    pub(super) fn items_from(&mut self, mut rest: Rest<'t>, mut may_start: bool) -> bool {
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
                None if braces && !item_failed && self.missing_record_separator() => {
                    self.report_record_separator();
                }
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

    /// Whether a `catch` token starts a new line at the current aligned block
    /// column: used as `glue` in records and foreign metadata where `catch` is
    /// a field or metadata name rather than a postfix handler continuation.
    pub(super) fn at_aligned_catch(&self) -> bool {
        self.raw().line_start && self.at(K::CatchKw) && self.col() == self.aligned_col()
    }

    /// A block after `=`, `->`, `then`, `else` or `try`: aligned on its first
    /// token when that starts a line, otherwise one inline statement.
    pub(super) fn body(&mut self, kind: SyntaxKind, item: fn(&mut Self)) {
        self.body_glued(kind, item, |_| false);
    }

    pub(super) fn body_glued(
        &mut self,
        kind: SyntaxKind,
        item: fn(&mut Self),
        glue: fn(&Self) -> bool,
    ) {
        self.body_with(kind, item, glue, |_| false);
    }

    pub(super) fn body_stop(
        &mut self,
        kind: SyntaxKind,
        item: fn(&mut Self),
        stop: fn(&Self) -> bool,
    ) {
        self.body_with(kind, item, |_| false, stop);
    }

    fn body_with(
        &mut self,
        kind: SyntaxKind,
        item: fn(&mut Self),
        glue: fn(&Self) -> bool,
        stop: fn(&Self) -> bool,
    ) {
        let m = self.start();
        if self.sep().is_some() {
            let span = self.here_span();
            self.error_at(
                codes::S009,
                span,
                "expected an indented block on the next line".into(),
            );
        } else if self.raw().line_start {
            self.push(Ctx::Aligned { col: self.col() });
            self.items_with_stop(item, false, glue, stop);
            self.pop();
        } else {
            // a line at the column of an enclosing mid-line block is its next item
            self.push(Ctx::Inline {
                threshold: self.raw().line_indent.max(self.aligned_col()),
            });
            item(self);
            self.pop();
        }
        self.complete(m, kind);
    }

    /// `{ items }`, aligned on the first item; returns false without `{`.
    pub(super) fn braces(
        &mut self,
        kind: SyntaxKind,
        item: fn(&mut Self),
        glue: fn(&Self) -> bool,
    ) -> bool {
        let opener = self.raw();
        if !self.expect(K::LBrace) {
            return false;
        }
        let m = self.start();
        if self.raw().kind != K::RBrace {
            self.push(Ctx::Aligned { col: self.col() });
            self.items(item, true, glue);
            self.pop();
        }
        self.complete(m, kind);
        self.expect_closer(K::RBrace, opener);
        true
    }

    /// `open items close` separated by `,`, with line breaks insignificant.
    pub(super) fn delimited(&mut self, close: SyntaxKind, item: fn(&mut Self)) {
        let opener = self.raw();
        self.bump();
        self.push(Ctx::Bracket);
        while !self.at(close) && self.sep().is_none() && self.raw().kind != close {
            let before = self.pos;
            item(self);
            if !self.eat(K::Comma) {
                break;
            }
            if self.pos == before {
                break;
            }
        }
        self.pop();
        self.expect_closer(close, opener);
    }
}
