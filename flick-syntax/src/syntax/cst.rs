//! Lossless concrete syntax tree: every byte of the source, trivia included,
//! belongs to exactly one token, so `tree.text(src) == src`.

use std::fmt::Write;
use std::slice::Iter;

use super::kind::SyntaxKind;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token {
    pub kind: SyntaxKind,
    pub start: u32,
    pub end: u32,
}

impl Token {
    pub fn text(self, src: &str) -> &str {
        &src[self.start as usize..self.end as usize]
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Element {
    Node(Node),
    Token(Token),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node {
    pub kind: SyntaxKind,
    pub children: Vec<Element>,
}

/// Keep traversal shared across the many consumers of the CST. This has no
/// allocation; outlining `next` avoids duplicating token skipping at each use.
struct Nodes<'a>(Iter<'a, Element>);

struct Tokens<'a>(Iter<'a, Element>);

impl Iterator for Tokens<'_> {
    type Item = Token;

    #[inline(never)]
    fn next(&mut self) -> Option<Self::Item> {
        for child in self.0.by_ref() {
            if let Element::Token(token) = child
                && !token.kind.is_trivia()
            {
                return Some(*token);
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.0.len()))
    }
}

impl<'a> Iterator for Nodes<'a> {
    type Item = &'a Node;

    #[inline(never)]
    fn next(&mut self) -> Option<Self::Item> {
        for child in self.0.by_ref() {
            if let Element::Node(node) = child {
                return Some(node);
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.0.len()))
    }
}

impl Node {
    /// All tokens in source order.
    pub fn tokens(&self) -> Vec<Token> {
        fn walk(node: &Node, out: &mut Vec<Token>) {
            for child in &node.children {
                match child {
                    Element::Node(n) => walk(n, out),
                    Element::Token(t) => out.push(*t),
                }
            }
        }
        let mut out = Vec::new();
        walk(self, &mut out);
        out
    }

    pub fn text(&self, src: &str) -> String {
        fn append(node: &Node, src: &str, out: &mut String) {
            for child in &node.children {
                match child {
                    Element::Node(node) => append(node, src, out),
                    Element::Token(token) => out.push_str(token.text(src)),
                }
            }
        }
        let mut out = String::new();
        append(self, src, &mut out);
        out
    }

    /// Direct child tokens that are not trivia.
    pub fn child_tokens(&self) -> impl Iterator<Item = Token> + '_ {
        Tokens(self.children.iter())
    }

    pub fn has_token(&self, kind: SyntaxKind) -> bool {
        self.child_tokens().any(|t| t.kind == kind)
    }

    /// The label token of a `RecordField`: either the direct `Ident`/`Con`
    /// token before `=` (`label = expr`), or the sole `Ident` token inside a
    /// punned `NameExpr` (`{ label }`).
    pub fn record_field_label(&self) -> Option<Token> {
        // A projection shares one label between the written field and
        // the read inside it in its section view.
        if self.kind == SyntaxKind::ProjectionField {
            return self
                .nodes()
                .next()
                .unwrap_or(self)
                .child_tokens()
                .find(|t| t.kind == SyntaxKind::Ident);
        }
        if self.kind != SyntaxKind::RecordField {
            return None;
        }
        if let Some(tok) = self
            .child_tokens()
            .find(|t| matches!(t.kind, SyntaxKind::Ident | SyntaxKind::Con))
        {
            return Some(tok);
        }
        self.nodes()
            .next()
            .filter(|n| n.kind == SyntaxKind::NameExpr)
            .and_then(|n| n.child_tokens().find(|t| t.kind == SyntaxKind::Ident))
    }

    /// The path of field label tokens of a `RecordField`: `[a]` for `a = expr`
    /// or punned `{ a }`, `[a, b, c]` for a dotted update `a.b.c = expr`.
    pub fn record_field_path(&self) -> Vec<Token> {
        if self.kind != SyntaxKind::RecordField {
            return Vec::new();
        }
        let mut path = Vec::new();
        for tok in self.child_tokens() {
            if tok.kind == SyntaxKind::Eq {
                break;
            }
            if matches!(tok.kind, SyntaxKind::Ident | SyntaxKind::Con) {
                path.push(tok);
            }
        }
        if path.is_empty()
            && let Some(tok) = self
                .nodes()
                .next()
                .filter(|n| n.kind == SyntaxKind::NameExpr)
                .and_then(|n| n.child_tokens().find(|t| t.kind == SyntaxKind::Ident))
        {
            path.push(tok);
        }
        path
    }

    /// Whether this `RecordField` updates a dotted path (`a.b = expr`).
    pub fn is_dotted_record_field(&self) -> bool {
        self.kind == SyntaxKind::RecordField && self.has_token(SyntaxKind::Dot)
    }

    /// Whether this `RecordField` is punned (`{ name }`), holding a bare
    /// `NameExpr` with no `=` token.
    pub fn is_punned_record_field(&self) -> bool {
        self.kind == SyntaxKind::RecordField
            && !self.has_token(SyntaxKind::Eq)
            && self
                .nodes()
                .next()
                .is_some_and(|n| n.kind == SyntaxKind::NameExpr)
    }

    /// Byte range of the non-trivia tokens; `0..0` for a node without any.
    #[inline(never)]
    pub fn range(&self) -> (u32, u32) {
        let first = self.code_token(false);
        let last = self.code_token(true);
        (first.map_or(0, |t| t.start), last.map_or(0, |t| t.end))
    }

    /// The first or, from the end, the last token that is not trivia.
    fn code_token(&self, from_end: bool) -> Option<Token> {
        let code = |child: &Element| match child {
            Element::Node(n) => n.code_token(from_end),
            Element::Token(t) => (!t.kind.is_trivia()).then_some(*t),
        };
        if from_end {
            self.children.iter().rev().find_map(code)
        } else {
            self.children.iter().find_map(code)
        }
    }

    pub fn nodes(&self) -> impl Iterator<Item = &Node> {
        Nodes(self.children.iter())
    }

    /// The binary operators down the left of `self`, `self` first, and the
    /// operand below them: `a + b + c` gives `[a + b + c, a + b]` and `a`.
    /// A walker goes down a long chain with it in a loop, not a call each.
    pub fn left_spine(&self) -> (Vec<&Node>, &Node) {
        let (mut spine, mut node) = (Vec::new(), self);
        while node.kind == SyntaxKind::BinExpr
            && let Some(left) = node.nodes().next()
        {
            spine.push(node);
            node = left;
        }
        (spine, node)
    }

    /// Indented S-expression dump without trivia, for tests and debugging.
    pub fn debug_dump(&self, src: &str) -> String {
        fn walk(node: &Node, src: &str, depth: usize, out: &mut String) {
            let _ = writeln!(out, "{}{:?}", "  ".repeat(depth), node.kind);
            for child in &node.children {
                match child {
                    Element::Node(n) => walk(n, src, depth + 1, out),
                    Element::Token(t) if !t.kind.is_trivia() => {
                        let indent = "  ".repeat(depth + 1);
                        let _ = writeln!(out, "{indent}{:?} {:?}", t.kind, t.text(src));
                    }
                    Element::Token(_) => {}
                }
            }
        }
        let mut out = String::new();
        walk(self, src, 0, &mut out);
        out
    }
}

/// The words of `foreign [mode] name …` or a grouped `[mode] name : T …` entry:
/// its mode, when written, and its name. Without a mode the group or signature
/// tells how the host is called.
pub fn foreign_words(decl: &Node) -> (Option<Token>, Option<Token>) {
    let idents: Vec<Token> = (decl.child_tokens())
        .take_while(|t| t.kind != SyntaxKind::Colon)
        .filter(|t| t.kind == SyntaxKind::Ident)
        .collect();
    match idents[..] {
        [mode, name, ..] => (Some(mode), Some(name)),
        [name] => (None, Some(name)),
        [] => (None, None),
    }
}

/// The optional block-level mode (`pure` or `effect`) of a `ForeignGroup`.
pub fn foreign_group_mode(group: &Node) -> Option<Token> {
    (group.kind == SyntaxKind::ForeignGroup)
        .then(|| group.child_tokens().find(|t| t.kind == SyntaxKind::Ident))
        .flatten()
}

/// All `ForeignEntry` nodes inside a `ForeignGroup` (in source order).
pub fn foreign_group_entries(group: &Node) -> impl Iterator<Item = &Node> {
    group
        .nodes()
        .filter(|n| n.kind == SyntaxKind::Members)
        .flat_map(Node::nodes)
        .filter(|n| n.kind == SyntaxKind::ForeignEntry)
}

/// The host symbol name of a `ForeignEntry`: its explicit string literal when
/// written, otherwise its Flick binding name, paired with the token it came from.
pub fn foreign_entry_host_name(entry: &Node, src: &str) -> Option<(String, Token)> {
    if let Some(tok) = entry.child_tokens().find(|t| t.kind == SyntaxKind::String) {
        return Some((super::literal::string_value(tok.text(src)), tok));
    }
    let name = foreign_words(entry).1?;
    Some((name.text(src).to_owned(), name))
}

/// The alternate host symbols declared in a standalone binding or a group entry.
pub fn foreign_specializations<'a>(
    decl: &'a Node,
    src: &'a str,
) -> impl Iterator<Item = (&'a Node, super::attr::SpecializeMode, Token)> + 'a {
    decl.nodes()
        .filter(|n| n.kind == SyntaxKind::ForeignMeta)
        .flat_map(Node::nodes)
        .filter(|n| n.kind == SyntaxKind::Attribute)
        .filter_map(move |attr| {
            let (mode, symbol) = super::attr::specialization(attr, src)?;
            Some((attr, mode, symbol?))
        })
}

/// Whether this native override applies only to the generated pure body.
#[must_use]
pub fn native_is_pure(node: &Node, src: &str) -> bool {
    node.kind == SyntaxKind::NativeOverride
        && node
            .child_tokens()
            .nth(2)
            .is_some_and(|t| t.kind == SyntaxKind::Ident && t.text(src) == "pure")
}

#[cfg(test)]
mod range_tests {
    use super::{Element, Node, Token};
    use crate::syntax::kind::SyntaxKind as K;

    fn token(kind: K, start: u32, end: u32) -> Element {
        Element::Token(Token { kind, start, end })
    }

    #[test]
    fn range_spans_the_code_of_nested_nodes_without_trivia() {
        let inner = |children| {
            Element::Node(Node {
                kind: K::Block,
                children,
            })
        };
        let nested = Node {
            kind: K::Block,
            children: vec![
                token(K::Whitespace, 0, 1),
                inner(vec![token(K::Whitespace, 1, 2), token(K::Ident, 2, 3)]),
                inner(vec![]),
                inner(vec![token(K::Ident, 4, 5), token(K::Whitespace, 5, 6)]),
                token(K::Whitespace, 6, 7),
            ],
        };
        assert_eq!(nested.range(), (2, 5));
        let one = Node {
            kind: K::Block,
            children: vec![token(K::Ident, 3, 4)],
        };
        assert_eq!(one.range(), (3, 4));
        let blank = Node {
            kind: K::Block,
            children: vec![token(K::Whitespace, 3, 4)],
        };
        assert_eq!(blank.range(), (0, 0));
    }
}
