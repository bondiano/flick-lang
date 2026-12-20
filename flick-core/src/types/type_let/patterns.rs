//! Patterns of type-level `match`, `fun`, `let` and parameters: members of
//! kinds with their fields, `0` and `Succ n`, lists, tuples, literals, rigid
//! type constructors on `Type`, variables and `_`. A pattern binds each name
//! once; a parameter's pattern matches every index of its kind.

use std::slice;

use super::index::Elab;
use crate::diagnostics::codes;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::Checker;
use crate::types::kinds::Kind;
use crate::types::ty::{Ctor, Lit, Pat};

/// The largest `Nat` literal a pattern spells as `Succ`s; a larger one is
/// one value among infinitely many.
// shortcut: a literal above this needs a `_` arm to cover Nat; lift it with a count of Succs
const SPELLED_NAT: i128 = 64;

impl Checker<'_> {
    /// A pattern of kind `expected`, its names bound in `cx` once each.
    pub(super) fn index_pattern(&mut self, pattern: &Node, expected: &Kind, cx: &mut Elab) -> Pat {
        let mark = cx.locals.len();
        let pat = self.pattern_of(pattern, expected, cx);
        for (i, (name, _)) in cx.locals.iter().enumerate().skip(mark) {
            if cx.locals[mark..i].iter().any(|(n, _)| n == name) {
                let span = self.span(pattern);
                self.error(
                    codes::T002,
                    span,
                    format!("`{name}` is bound twice in one pattern: give each part its own name"),
                );
                break;
            }
        }
        pat
    }

    /// A pattern of a parameter or of a local `let`, which must match every
    /// index of its kind.
    pub(super) fn index_irrefutable(
        &mut self,
        pattern: &Node,
        expected: &Kind,
        cx: &mut Elab,
    ) -> Pat {
        let pat = self.index_pattern(pattern, expected, cx);
        if let Some(missing) = self.uncovered(slice::from_ref(&pat), expected) {
            self.error(
                codes::T099,
                self.span(pattern),
                format!(
                    "this pattern does not match `{missing}`: a parameter or a `let` matches every index of its kind"
                ),
            );
        }
        pat
    }

    fn pattern_of(&mut self, pattern: &Node, expected: &Kind, cx: &mut Elab) -> Pat {
        let children: Vec<&Node> = pattern.nodes().collect();
        match pattern.kind {
            K::WildcardPat => Pat::Any,
            K::VarPat => {
                let name = pattern.child_tokens().find(|t| t.kind == K::Ident);
                let name = name.map_or("_", |t| t.text(self.text));
                cx.locals.push((name.to_owned(), expected.clone()));
                Pat::Var
            }
            K::ParenPat if children.len() == 1 => self.pattern_of(children[0], expected, cx),
            K::LitPat => self.literal_pattern(pattern, expected, cx),
            K::ConPat => self.con_pattern(pattern, &children, expected, cx),
            K::TuplePat => {
                let parts: Vec<Kind> = children.iter().map(|_| self.kinds.fresh()).collect();
                self.expect_kind(&Kind::Tuple(parts.clone()), expected, pattern);
                let fields = children
                    .iter()
                    .zip(&parts)
                    .map(|(child, part)| self.pattern_of(child, part, cx))
                    .collect();
                Pat::Con(Ctor::Tuple(children.len()), fields)
            }
            K::ListPat => self.list_pattern(pattern, &children, expected, cx),
            K::OrPat => {
                let mark = cx.locals.len();
                let alternatives = children
                    .iter()
                    .map(|alt| {
                        let pat = self.pattern_of(alt, expected, cx);
                        if cx.locals.len() > mark {
                            cx.locals.truncate(mark);
                            self.error(
                                codes::T002,
                                self.span(alt),
                                "an alternative of a type-level pattern binds no names: write an arm for each",
                            );
                        }
                        pat
                    })
                    .collect();
                Pat::Or(alternatives)
            }
            _ => {
                let text = self.text_of(pattern);
                self.error(
                    codes::T002,
                    self.span(pattern),
                    format!("`{text}` is not a pattern of a type-level expression"),
                );
                Pat::Any
            }
        }
    }

    fn literal_pattern(&mut self, pattern: &Node, expected: &Kind, cx: &mut Elab) -> Pat {
        let literal = |lit| Pat::Con(Ctor::Lit(lit), Vec::new());
        if let Some(token) = pattern.child_tokens().find(|t| t.kind == K::String) {
            self.expect_kind(&Kind::Symbol, expected, pattern);
            return literal(Lit::Symbol(literal::string_value(token.text(self.text))));
        }
        if let Some(token) = pattern.child_tokens().find(|t| t.kind == K::Char) {
            self.expect_kind(&Kind::Char, expected, pattern);
            return literal(Lit::Char(
                literal::char_value(token.text(self.text)).unwrap_or('\0'),
            ));
        }
        let Some(value) = self.literal_number(pattern) else {
            return Pat::Any;
        };
        self.index_number(pattern, value < 0, expected, cx);
        // a `Nat` literal is `Succ` of a smaller one, so `0` and `Succ n` cover `Nat`
        if self.kinds.resolve(expected) == Kind::Int || !(0..=SPELLED_NAT).contains(&value) {
            return literal(Lit::Int(value));
        }
        (0..value).fold(Pat::Con(Ctor::Zero, Vec::new()), |inner, _| {
            Pat::Con(Ctor::Succ, vec![inner])
        })
    }

    fn con_pattern(
        &mut self,
        pattern: &Node,
        fields: &[&Node],
        expected: &Kind,
        cx: &mut Elab,
    ) -> Pat {
        let Some((ctor, kind)) = self.index_con(pattern) else {
            return self.unchecked_fields(fields, cx);
        };
        let name = pattern
            .child_tokens()
            .filter(|t| t.kind == K::Con)
            .last()
            .map_or_else(String::new, |t| t.text(self.text).to_owned());
        if matches!(ctor, Ctor::Let { .. }) {
            self.error(
                codes::T002,
                self.span(pattern),
                format!(
                    "`{name}` is a type-level function: a pattern matches members of kinds, literals, lists and tuples"
                ),
            );
            return self.unchecked_fields(fields, cx);
        }
        let arity = arrows(&self.kinds.resolve_deep(&kind));
        if arity != fields.len() {
            self.error(
                codes::T002,
                self.span(pattern),
                format!(
                    "`{name}` takes {arity} field(s), but the pattern gives {}",
                    fields.len()
                ),
            );
            return self.unchecked_fields(fields, cx);
        }
        let mut rest = kind;
        let mut subs = Vec::new();
        for field in fields {
            let (from, to) = self.arrow_of(&rest, pattern);
            subs.push(self.pattern_of(field, &from, cx));
            rest = to;
        }
        self.expect_kind(&rest, expected, pattern);
        Pat::Con(ctor, subs)
    }

    /// The fields of a pattern already reported: their names stay bound.
    fn unchecked_fields(&mut self, fields: &[&Node], cx: &mut Elab) -> Pat {
        for field in fields {
            let any = self.kinds.fresh();
            self.pattern_of(field, &any, cx);
        }
        Pat::Any
    }

    /// `[]`, `[a, b]` and `[x, ...rest]`: `Cons` cells ending in `Nil`, or
    /// in what the rest matches.
    fn list_pattern(
        &mut self,
        pattern: &Node,
        items: &[&Node],
        expected: &Kind,
        cx: &mut Elab,
    ) -> Pat {
        let element = self.element_kind(pattern, expected);
        let whole = Kind::List(Box::new(element.clone()));
        let (items, rest) = match items.split_last() {
            Some((last, init)) if last.kind == K::RestPat => (init, Some(*last)),
            _ => (items, None),
        };
        let heads: Vec<Pat> = items
            .iter()
            .map(|item| self.pattern_of(item, &element, cx))
            .collect();
        let tail = match rest {
            None => Pat::Con(Ctor::Nil, Vec::new()),
            Some(rest) => match rest.nodes().next() {
                Some(inner) => self.pattern_of(inner, &whole, cx),
                None => Pat::Any,
            },
        };
        heads
            .into_iter()
            .rev()
            .fold(tail, |rest, head| Pat::Con(Ctor::Cons, vec![head, rest]))
    }
}

/// How many arrows a kind has: the fields of a member of that kind.
pub(super) fn arrows(kind: &Kind) -> usize {
    match kind {
        Kind::Arrow(_, result) | Kind::Fun(_, result) => 1 + arrows(result),
        _ => 0,
    }
}
