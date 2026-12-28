//! Patterns and guards in `match`, clause functions, `try … with`, and postfix `catch`.

use std::{mem, ptr};

use flick_pretty::docvec;

use super::binary::operator;
use super::block::Value;
use super::expr::Part;
use super::printer::{Doc, INDENT, Printer, node_position, position, token};
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;

impl<'a> Printer<'a> {
    /// `match e with` or `try e with`, then one arm per line.
    pub fn match_(&mut self, n: &'a Node) -> Doc<'a> {
        let a = self.a;
        let inline = mem::take(&mut self.tail_inline);
        let Some(with) = position(n, K::WithKw) else {
            return self.generic(n);
        };
        let head = if n.kind == K::TryExpr {
            self.try_head(n, with)
        } else {
            let (Some(keyword), Some(subject)) = (token(n, K::MatchKw), n.nodes().next()) else {
                return self.generic(n);
            };
            let keyword = self.tok(keyword);
            let subject = self.node(subject);
            let subject = docvec![a, a.break_("", " "), subject].nest(a, INDENT);
            let Element::Token(with) = n.children[with] else {
                unreachable!("a token position")
            };
            let with = self.tok(with);
            docvec![a, keyword, subject, a.break_("", " "), with].group(a)
        };
        let arms = self.arm_lines(n, n.range().1, inline);
        docvec![a, head, a.line(), arms].force_break(a)
    }

    /// `try body with`: one line when the body is one expression that fits.
    fn try_head(&mut self, n: &'a Node, with: usize) -> Doc<'a> {
        let a = self.a;
        let (Some(keyword), Some(block)) = (token(n, K::TryKw), n.nodes().next()) else {
            return self.generic(n);
        };
        let keyword = self.tok(keyword);
        let Element::Token(with) = n.children[with] else {
            unreachable!("a token position")
        };
        let (branch, broken) = self.branch(block, with.start, false);
        let with = self.tok(with);
        let separator = if broken { a.line() } else { a.break_("", " ") };
        let doc = docvec![a, keyword, branch, separator, with];
        if broken {
            doc.force_break(a)
        } else {
            doc.group(a)
        }
    }

    /// `expr catch`, then one arm per line. Mixed pipeline expressions on the
    /// left are parenthesized explicitly so the grouping stays unmistakable.
    pub fn catch_(&mut self, n: &'a Node) -> Doc<'a> {
        let a = self.a;
        let inline = mem::take(&mut self.tail_inline);
        let (Some(subject), Some(catch_kw)) = (n.nodes().next(), token(n, K::CatchKw)) else {
            return self.generic(n);
        };
        let needs_parens = subject.kind == K::BinExpr
            && operator(subject).is_some_and(|op| matches!(op.kind, K::PipeGt | K::LtPipe));
        let mut lhs = if needs_parens {
            let inner = self.with_suffix(subject, &[Part::Text(")")]);
            docvec![a, "(", inner]
        } else {
            self.node(subject)
        };
        let mut forced = matches!(
            subject.kind,
            K::IfExpr | K::MatchExpr | K::TryExpr | K::ForExpr | K::WhileExpr
        );
        if let Some(c) = self.comments.trailing(catch_kw.start, None) {
            lhs = docvec![a, lhs, " ", c];
            forced = true;
        }
        let leading = self.comments.leading(catch_kw.start);
        let comments = if leading.is_empty() {
            a.empty()
        } else {
            forced = true;
            self.comment_lines(&leading)
        };
        let catch_doc = self.tok(catch_kw);
        let sep = if forced { a.line() } else { a.break_("", " ") };
        let head = docvec![a, lhs, sep, comments, catch_doc];
        let head = if forced {
            head.force_break(a)
        } else {
            head.group(a)
        };
        let arms = self.arm_lines(n, n.range().1, inline);
        docvec![a, head, a.line(), arms].force_break(a)
    }

    /// `fun` followed by indented rows. Parentheses around a callback close
    /// on their own line, after any comment belonging to the last row.
    pub fn clause_fun(&mut self, n: &'a Node, closing: &[Part]) -> Doc<'a> {
        let a = self.a;
        let inline = mem::take(&mut self.tail_inline);
        let Some(keyword) = n
            .child_tokens()
            .find(|t| matches!(t.kind, K::FunKw | K::Backslash))
        else {
            return self.generic(n);
        };
        let mut head = self.tok(keyword);
        let first = n.nodes().next().map_or(keyword.end, |arm| arm.range().0);
        if let Some(comment) = self.comments.trailing(first, None) {
            head = docvec![a, head, " ", comment];
        }
        let end = match closing.first() {
            Some(Part::Token(t)) => t.start,
            _ => n.range().1,
        };
        let arms = self.arm_lines(n, end, inline);
        let dangling = self.comments.leading(end);
        let mut rows = docvec![a, a.line(), arms];
        if !dangling.is_empty() {
            rows = docvec![a, rows, a.line(), self.comment_block(&dangling)];
        }
        let close = if closing.is_empty() {
            a.empty()
        } else {
            docvec![a, a.line(), self.suffix(closing)]
        };
        docvec![a, head, rows.nest(a, INDENT), close].force_break(a)
    }

    fn arm_lines(&mut self, n: &'a Node, end: u32, inline: bool) -> Doc<'a> {
        let arms: Vec<&Node> = n
            .nodes()
            .filter(|c| matches!(c.kind, K::MatchArm | K::TypeArm))
            .collect();
        let last = arms.last().copied();
        self.item_lines(&arms, end, None, &mut |p, arm| {
            p.inline_body = inline && last.is_some_and(|l| ptr::eq(l, arm));
            p.arm(arm)
        })
    }

    /// `| pattern when guard -> body`.
    fn arm(&mut self, n: &'a Node) -> Doc<'a> {
        let (Some(arrow), Some(block)) = (position(n, K::Arrow), n.nodes().last()) else {
            return self.generic(n);
        };
        if !matches!(block.kind, K::Block | K::TypeBlock) {
            return self.generic(n);
        }
        let guard = node_position(n, K::Guard);
        let mut head = self.elements(n, &n.children[..guard.unwrap_or(arrow)]);
        for index in guard.into_iter().chain([arrow]) {
            head = self.arm_part(head, &n.children[index]);
        }
        self.body(head, Value::Block(block), n.range().1, &[])
    }

    /// The unparenthesized tuple pattern of a clause. A comment after a
    /// comma belongs to that column, before the next pattern.
    pub fn clause_columns(&mut self, n: &'a Node) -> Doc<'a> {
        let mut parts = n
            .children
            .iter()
            .filter(|part| !matches!(part, Element::Token(t) if t.kind.is_trivia()));
        let Some(Element::Node(first)) = parts.next() else {
            return self.generic(n);
        };
        let first = self.node(first);
        parts.fold(first, |head, part| self.arm_part(head, part))
    }

    /// Keep a comment between parts of an arm at its boundary. The
    /// continuation belongs one level inside the current arm.
    fn arm_part(&mut self, head: Doc<'a>, next: &'a Element) -> Doc<'a> {
        let a = self.a;
        let start = match next {
            Element::Token(t) => t.start,
            Element::Node(n) => n.range().0,
        };
        let trailing = self.comments.trailing(start, None);
        let leading = self.comments.leading(start);
        let space = !matches!(next, Element::Token(t) if t.kind == K::Comma);
        let next = match next {
            Element::Token(t) => self.tok(*t),
            Element::Node(n) => self.node(n),
        };
        if trailing.is_none() && leading.is_empty() {
            return docvec![a, head, if space { " " } else { "" }, next];
        }
        let trailing = trailing.map_or(a.empty(), |c| docvec![a, " ", c]);
        let comments = if leading.is_empty() {
            a.empty()
        } else {
            self.comment_lines(&leading)
        };
        let continuation = docvec![a, a.line(), comments, next].nest(a, INDENT);
        docvec![a, head, trailing, continuation]
    }

    /// `when e`, including a comment explaining the condition on its own line.
    pub fn guard(&mut self, n: &'a Node) -> Doc<'a> {
        let condition = n.children.iter().find(|e| matches!(e, Element::Node(_)));
        let (Some(keyword), Some(condition)) = (token(n, K::WhenKw), condition) else {
            return self.generic(n);
        };
        let head = self.tok(keyword);
        self.arm_part(head, condition)
    }

    /// `p1 | p2 | …`: stays on one line when it fits, or breaks before each
    /// `|` indented under the arm.
    pub fn or_pat(&mut self, n: &'a Node) -> Doc<'a> {
        let a = self.a;
        let parts: Vec<&Element> = n
            .children
            .iter()
            .filter(|e| !matches!(e, Element::Token(t) if t.kind.is_trivia()))
            .collect();
        let Some(Element::Node(first)) = parts.first() else {
            return self.generic(n);
        };
        let mut rest = Vec::new();
        let mut forced = false;
        let mut i = 1;
        while i < parts.len() {
            match parts[i] {
                Element::Token(pipe) if pipe.kind == K::Pipe => {
                    let pipe_doc = self.tok(*pipe);
                    if let Some(Element::Node(next)) = parts.get(i + 1) {
                        let start = pipe.start;
                        let trailing = self.comments.trailing(start, None);
                        let leading = self.comments.leading(start);
                        let next_doc = self.node(next);
                        if trailing.is_none() && leading.is_empty() {
                            rest.push(docvec![a, a.break_("", " "), pipe_doc, " ", next_doc]);
                        } else {
                            forced = true;
                            let trailing = trailing.map_or(a.empty(), |c| docvec![a, " ", c]);
                            let comments = if leading.is_empty() {
                                a.empty()
                            } else {
                                self.comment_lines(&leading)
                            };
                            rest.push(docvec![
                                a,
                                trailing,
                                a.line(),
                                comments,
                                pipe_doc,
                                " ",
                                next_doc
                            ]);
                        }
                        i += 2;
                    } else {
                        rest.push(docvec![a, " ", pipe_doc]);
                        i += 1;
                    }
                }
                Element::Token(t) => {
                    rest.push(docvec![a, " ", self.tok(*t)]);
                    i += 1;
                }
                Element::Node(c) => {
                    rest.push(docvec![a, " ", self.node(c)]);
                    i += 1;
                }
            }
        }
        let head = self.node(first);
        let tail = a.concat(rest).nest_if_broken(a, INDENT);
        let doc = docvec![a, head, tail].group(a);
        if forced { doc.force_break(a) } else { doc }
    }
}
