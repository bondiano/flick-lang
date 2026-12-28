//! Lists, tuples, `exposing (…)` and records of every kind: on one line, or
//! one item per line, a bracket's ending with `,` and a record's with none.

use flick_pretty::docvec;

use super::block::Value;
use super::comments::Comment;
use super::expr::Part;
use super::printer::{Calls, Doc, INDENT, Item, Printer, nodes, position, token};
use crate::syntax::cst::{Element, Node, Token};
use crate::syntax::kind::{SyntaxKind as K, keyword};

/// The separator after an item: `(broken, flat)`.
type Separator = (&'static str, &'static str);

/// How the items of a bracket are laid out.
struct Shape {
    /// The separator a comment ending an item's line may follow.
    sep: char,
    /// What follows the opener when it stays on the line: `""` or `" "`.
    pad: &'static str,
    /// What follows the last item when it stays on the line.
    last: &'static str,
    /// Broken one item per line whatever the width: written with a trailing
    /// `,` (a record: a line break after its `{`), a blank line between
    /// items, or a comment.
    force: bool,
    /// Several short items per line, as many as fit.
    fill: bool,
}

/// Items a list of constants may hold several of per line.
fn simple(n: &Node) -> bool {
    match n.kind {
        K::Literal | K::NameExpr | K::UnitExpr => true,
        K::PrefixExpr => n.nodes().all(|c| c.kind == K::Literal),
        _ => false,
    }
}

/// The closing token of `n` and the token right before it, if a token.
fn last_two(n: &Node) -> (Option<Token>, Option<Token>) {
    let mut solid = n
        .children
        .iter()
        .rev()
        .filter(|c| !matches!(c, Element::Token(t) if t.kind.is_trivia()));
    let mut next_token = || match solid.next() {
        Some(Element::Token(t)) => Some(*t),
        _ => None,
    };
    let close = next_token();
    (next_token(), close)
}

impl<'a> Printer<'a> {
    /// Print the comma-linked providers together. Explicitly nested blocks
    /// still have their own braces, so they never join this list.
    pub fn provide_list(&mut self, n: &'a Node, suffix: &[Part]) -> Doc<'a> {
        let Some(kw) = token(n, K::ProvideKw) else {
            return self.generic(n);
        };
        let mut items = Vec::new();
        let mut current = n;
        loop {
            let mut children = current.nodes();
            let (Some(head), Some(body)) = (children.next(), children.next()) else {
                return self.generic(n);
            };
            items.push(head);
            if body.kind != K::ProvideExpr {
                break;
            }
            current = body;
        }
        let Some(open) = position(current, K::LBrace) else {
            return self.generic(n);
        };
        let Element::Token(brace) = current.children[open] else {
            unreachable!("a token position")
        };
        let shape = Shape {
            sep: ',',
            pad: " ",
            last: " ",
            force: current.has_token(K::Comma)
                || self.text[kw.end as usize..brace.start as usize].contains('\n'),
            fill: false,
        };
        let keyword = self.tok(kw);
        let head = self.comma_seq(keyword, &items, brace, &[], shape);
        let body = self.braces(current, open, suffix);
        docvec![self.a, head, body]
    }

    /// `[a, b]`, `(a, b)`, `exposing (a, b)` and their patterns and types.
    pub fn bracket(&mut self, n: &'a Node, suffix: &[Part]) -> Doc<'a> {
        let outer = self.calls;
        if outer == Calls::Lines {
            self.calls = Calls::Bracketed;
        }
        let doc = self.bracketed(n, suffix);
        self.calls = outer;
        doc
    }

    fn bracketed(&mut self, n: &'a Node, suffix: &[Part]) -> Doc<'a> {
        let a = self.a;
        let Some(open) = n.children.iter().position(|c| {
            matches!(
                c,
                Element::Token(t) if matches!(t.kind, K::LParen | K::LBracket | K::LBrace)
            )
        }) else {
            return self.generic(n);
        };
        let (separator, close) = last_two(n);
        let Some(close) = close.filter(|c| c.kind.is_closer()) else {
            return self.generic(n);
        };
        let head = self.elements(n, &n.children[..open]);
        let Element::Token(opener) = n.children[open] else {
            unreachable!("a token position")
        };
        let opener = self.tok(opener);
        let items = nodes(n);
        // `(a,)` is a tuple, `(a)` is not: that `,` is no choice of the author
        let single =
            items.len() == 1 && matches!(n.kind, K::TupleExpr | K::TuplePat | K::TupleType);
        let trailing =
            separator.is_some_and(|s| s.kind == K::Comma) && !items.is_empty() && !single;
        let fill = trailing
            && n.kind == K::ListExpr
            && items.len() > 1
            && items.iter().all(|i| simple(i))
            && items.windows(2).any(|w| {
                !self.text[w[0].range().1 as usize..w[1].range().0 as usize].contains('\n')
            });
        let shape = Shape {
            sep: ',',
            pad: "",
            last: if single { "," } else { "" },
            // a filled list stays on one line when it fits, as in Gleam
            force: trailing && !fill,
            fill,
        };
        let doc = self.comma_seq(opener, &items, close, suffix, shape);
        if head.is_empty() {
            doc
        } else if n.kind == K::ImportGroup {
            docvec![a, head, doc]
        } else {
            docvec![a, head, " ", doc]
        }
    }

    fn comma_seq(
        &mut self,
        opener: Doc<'a>,
        items: &[&'a Node],
        close: Token,
        suffix: &[Part],
        mut shape: Shape,
    ) -> Doc<'a> {
        let count = items.len();
        let mut index = 0;
        // a list broken whatever the width ends its last item with `,` too
        let last_comma = shape.force && shape.last.is_empty();
        self.seq(opener, items, close, suffix, &mut shape, &mut |p, item| {
            index += 1;
            // a `,` may follow the item when the bracket breaks
            p.tail_inline = matches!(
                item.kind,
                K::IfExpr
                    | K::MatchExpr
                    | K::TryExpr
                    | K::CatchExpr
                    | K::FunExpr
                    | K::ClauseFunExpr
            );
            if index == count && !last_comma {
                return (p.node(item), (",", ", "));
            }
            // the comma inside the item's group, which then makes room for it
            (p.with_suffix(item, &[Part::Text(",")]), ("", " "))
        })
    }

    /// `{ a = 1; b = 2 }`, `{ ...r; a = 1 }`, `{ a : T | r }`, `{ a; b = p }`, `.{ a; b }`.
    /// Broken, one field per line with no `;`, as statements are.
    pub fn record(&mut self, n: &'a Node, suffix: &[Part]) -> Doc<'a> {
        let (Some(open), (_, Some(close))) = (position(n, K::LBrace), last_two(n)) else {
            return self.generic(n);
        };
        let Element::Token(opener) = n.children[open] else {
            unreachable!("a token position")
        };
        let items = nodes(n);
        // the author's choice, and what keeps a broken record broken when
        // formatted again: a line break right after the `{`
        let lined = items.first().is_some_and(|first| {
            self.text[opener.end as usize..first.range().0 as usize].contains('\n')
        });
        let opener = self.elements(n, &n.children[..=open]);
        let has_field_attr = n.kind == K::RecordType
            && items
                .iter()
                .any(|i| i.kind == K::RecordTypeField && i.nodes().any(|c| c.kind == K::Attribute));
        let mut shape = Shape {
            sep: ';',
            pad: " ",
            last: " ",
            force: lined || has_field_attr,
            fill: false,
        };
        let tails: Vec<bool> = items.iter().map(|i| i.kind == K::RowTail).collect();
        let mut index = 0;
        self.seq(opener, &items, close, suffix, &mut shape, &mut |p, item| {
            let i = index;
            index += 1;
            let doc = p.node(item);
            let sep = if tails[i] || tails.get(i + 1).copied().unwrap_or(false) {
                ("", " ")
            } else {
                ("", "; ")
            };
            (doc, sep)
        })
    }

    /// `name = value` of a record or a codec, canonicalizing `name = name` to `name`.
    pub fn field(&mut self, n: &'a Node) -> Doc<'a> {
        let (Some(eq), Some(block)) = (position(n, K::Eq), n.nodes().next()) else {
            return self.generic(n);
        };
        if let Some(punned) = self.punned_field(n, eq, block) {
            return punned;
        }
        let head = self.elements(n, &n.children[..=eq]);
        self.body(head, Value::Block(block), n.range().1, &[])
    }

    /// Canonicalizes `name = name` to `name` when `name` is an unadorned
    /// unqualified identifier, not a reserved record-label keyword, with no
    /// comments between the label and the value.
    fn punned_field(&mut self, n: &'a Node, eq: usize, block: &'a Node) -> Option<Doc<'a>> {
        let mut head_tokens = n.children[..eq].iter().filter_map(|c| match c {
            Element::Token(t) if !t.kind.is_trivia() => Some(*t),
            _ => None,
        });
        let (Some(label), None) = (head_tokens.next(), head_tokens.next()) else {
            return None;
        };
        if label.kind != K::Ident {
            return None;
        }
        let name = label.text(self.text);
        if keyword(name).is_some() {
            return None;
        }
        if block.kind != K::Block || !block.child_tokens().all(|t| t.kind == K::Semi) {
            return None;
        }
        let mut exprs = block.nodes();
        let (Some(val), None) = (exprs.next(), exprs.next()) else {
            return None;
        };
        if val.kind != K::NameExpr || val.has_token(K::Dot) {
            return None;
        }
        let mut val_tokens = val.child_tokens();
        let (Some(val_tok), None) = (val_tokens.next(), val_tokens.next()) else {
            return None;
        };
        if val_tok.kind != K::Ident || val_tok.text(self.text) != name {
            return None;
        }
        let end = n.range().1;
        if self.comments.has_in(label.end, end) {
            return None;
        }
        let doc = self.tok(label);
        self.comments.cursor = end;
        Some(doc)
    }

    /// `[@attr ...]* name : Type` of a record type.
    pub fn record_type_field(&mut self, n: &'a Node) -> Doc<'a> {
        let attrs: Vec<&'a Node> = n.nodes().filter(|c| c.kind == K::Attribute).collect();
        if attrs.is_empty() {
            return self.generic(n);
        }
        let a = self.a;
        let first_field = n
            .children
            .iter()
            .position(|c| matches!(c, Element::Token(t) if !t.kind.is_trivia()))
            .unwrap_or(n.children.len());
        let field_start = match n.children.get(first_field) {
            Some(Element::Token(t)) => t.start,
            _ => n.range().1,
        };
        let mut docs = Vec::with_capacity(attrs.len() * 4 + 2);
        for (i, attr) in attrs.iter().enumerate() {
            if i > 0 {
                let comments = self.comments.leading(attr.range().0);
                if !comments.is_empty() {
                    docs.push(self.comment_lines(&comments));
                }
            }
            docs.push(self.generic(attr));
            let next_start = attrs.get(i + 1).map_or(field_start, |next| next.range().0);
            if let Some(trailing) = self.comments.trailing(next_start, None) {
                docs.push(docvec![a, " ", trailing]);
            }
            docs.push(a.line());
        }
        let field_comments = self.comments.leading(field_start);
        if !field_comments.is_empty() {
            docs.push(self.comment_lines(&field_comments));
        }
        docs.push(self.elements(n, &n.children[first_field..]));
        a.concat(docs).force_break(a)
    }

    /// The items between `opener` and the `close` token, with the comments
    /// around them; `build` gives each item's document and separator.
    fn seq(
        &mut self,
        opener: Doc<'a>,
        nodes: &[&'a Node],
        close: Token,
        suffix: &[Part],
        shape: &mut Shape,
        build: &mut dyn FnMut(&mut Self, &'a Node) -> (Doc<'a>, Separator),
    ) -> Doc<'a> {
        let a = self.a;
        let first = nodes.first().map_or(close.start, |n| n.range().0);
        let after = self.comments.trailing(first, None);
        let mut seps = Vec::with_capacity(nodes.len());
        let mut items = self.items(nodes, close.start, Some(shape.sep), &mut |p, n| {
            let (doc, sep) = build(p, n);
            seps.push(sep);
            doc
        });
        for (item, sep) in items.iter_mut().zip(seps) {
            item.sep = sep;
        }
        let dangling = self.comments.leading(close.start);
        let close = if close.kind == K::LBrace {
            // A provider list ends where its block starts. The block prints the brace.
            a.empty()
        } else {
            let close = self.tok(close);
            let suffix = self.suffix(suffix);
            docvec![a, close, suffix]
        };
        if items.is_empty() && after.is_none() && dangling.is_empty() {
            return docvec![a, opener, close];
        }
        let commented = after.is_some()
            || !dangling.is_empty()
            || items
                .iter()
                .any(|i| !i.comments.is_empty() || i.trailing.is_some());
        let blank = items.iter().any(|i| i.blank);
        shape.force |= commented || blank;
        shape.fill &= !blank;
        let first_break = match after {
            Some(c) => docvec![a, " ", c, a.line()],
            None => a.break_("", shape.pad),
        };
        let mut inner = vec![first_break];
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                inner.push(self.separator(&items[i - 1], item, shape.fill));
            }
            inner.push(self.leading(item));
            inner.push(item.doc);
        }
        let Some(last) = items.last() else {
            let inner = docvec![a, a.line(), self.comment_block(&dangling)].nest(a, INDENT);
            return docvec![a, opener, inner, a.line(), close]
                .force_break(a)
                .group(a);
        };
        let doc = if dangling.is_empty() {
            let end = match last.trailing {
                Some(c) => docvec![a, self.str(&format!("{} {c}", last.sep.0)), a.line()],
                None => a.break_(last.sep.0, shape.last),
            };
            docvec![a, opener, a.concat(inner).nest(a, INDENT), end, close]
        } else {
            inner.push(match last.trailing {
                Some(c) => self.str(&format!("{} {c}", last.sep.0)),
                None => a.text(last.sep.0),
            });
            inner.push(self.dangling(&dangling));
            docvec![a, opener, a.concat(inner).nest(a, INDENT), a.line(), close]
        };
        if shape.force {
            doc.force_break(a).group(a)
        } else {
            doc.group(a)
        }
    }

    /// The comments before a closer, on their own lines after the items.
    fn dangling(&self, comments: &[Comment<'a>]) -> Doc<'a> {
        let a = self.a;
        let blank = comments.first().is_some_and(|c| c.blank);
        docvec![
            a,
            a.lines(1 + usize::from(blank)),
            self.comment_block(comments)
        ]
    }

    /// What goes between two items.
    fn separator(&self, previous: &Item<'a>, item: &Item<'a>, fill: bool) -> Doc<'a> {
        let a = self.a;
        let (broken, flat) = previous.sep;
        let blank = a.lines(usize::from(item.blank));
        if let Some(c) = previous.trailing {
            return docvec![a, self.str(&format!("{broken} {c}")), a.line(), blank];
        }
        if !item.comments.is_empty() || item.blank {
            return docvec![a, broken, a.line(), blank];
        }
        if fill {
            a.flex_break(broken, flat)
        } else {
            a.break_(broken, flat)
        }
    }
}
