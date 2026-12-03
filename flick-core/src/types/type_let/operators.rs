//! Literals and operators of type-level expressions. A number takes the
//! numeric kind expected of it, `Nat` when nothing says and `Int` when it
//! is negative; a list has one kind of element; `if`, `&&` and comparisons
//! use the module's `Truth`.

use std::mem;

use super::index::Elab;
use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::Checker;
use crate::types::env::{Form, Found};
use crate::types::kinds::Kind;

impl Checker<'_> {
    pub(super) fn index_literal(&mut self, node: &Node, expected: &Kind, cx: &mut Elab) {
        if node.has_token(K::Char) {
            self.expect_kind(&Kind::Char, expected, node);
            return;
        }
        let Some(value) = self.literal_number(node) else {
            return;
        };
        self.index_number(node, value < 0, expected, cx);
    }

    /// The value of a number literal, `-` included, after reporting one an
    /// index cannot be.
    pub(super) fn literal_number(&mut self, node: &Node) -> Option<i128> {
        let token = node.child_tokens().find(|t| t.kind == K::Number)?;
        let text = token.text(self.text);
        let value =
            literal::integer_value(text).filter(|_| literal::split_number_suffix(text).1.is_none());
        let Some(value) = value else {
            self.error(
                codes::T002,
                self.span(node),
                format!("`{text}` is not an index: a type-level number is a whole number without a suffix"),
            );
            return None;
        };
        Some(if node.has_token(K::Minus) {
            -value
        } else {
            value
        })
    }

    /// A number of kind `expected`, which is `Nat` or `Int`.
    pub(super) fn index_number(
        &mut self,
        node: &Node,
        negative: bool,
        expected: &Kind,
        cx: &mut Elab,
    ) {
        match self.kinds.resolve(expected) {
            Kind::Nat if negative => self.negative_nat(self.span(node), &self.text_of(node)),
            Kind::Nat | Kind::Int => {}
            Kind::Meta(_) => {
                let entry = (
                    self.span(node),
                    self.text_of(node),
                    expected.clone(),
                    negative,
                );
                cx.numbers.push(entry);
            }
            other => {
                let text = self.text_of(node);
                self.error(
                    codes::T002,
                    self.span(node),
                    format!(
                        "`{text}` is a number, but {} is expected here",
                        article(&other)
                    ),
                );
            }
        }
    }

    fn negative_nat(&mut self, span: Span, text: &str) {
        self.error(
            codes::T002,
            span,
            format!("`{text}` is negative, but a `Nat` is expected here: an `Int` index is signed"),
        );
    }

    /// The kind of the elements of a list of kind `expected`.
    pub(super) fn element_kind(&mut self, node: &Node, expected: &Kind) -> Kind {
        if let Kind::List(element) = self.kinds.resolve(expected) {
            return *element;
        }
        let element = self.kinds.fresh();
        self.expect_kind(&Kind::List(Box::new(element.clone())), expected, node);
        element
    }

    /// `a + b`, `a == b`, `x |> F`: operators on indices. `+` on rows is a
    /// union of types.
    pub(super) fn index_operator(
        &mut self,
        node: &Node,
        children: &[&Node],
        expected: &Kind,
        cx: &mut Elab,
    ) {
        let [left, right] = children else {
            return;
        };
        let op = node
            .child_tokens()
            .find(|t| t.kind.binding_power().is_some())
            .map_or(K::Plus, |t| t.kind);
        let row = |n: &Node| matches!(n.kind, K::RowType | K::RecordType);
        if node.kind == K::UnionType
            && (self.kinds.resolve(expected).is_row() || row(left) || row(right))
        {
            return self.as_type(node, expected, cx);
        }
        cx.symbolic = true;
        match op {
            K::Plus | K::Minus | K::Star | K::Slash | K::Percent => {
                self.index(left, expected, cx);
                self.index(right, expected, cx);
                cx.numbers
                    .push((self.span(node), self.text_of(node), expected.clone(), false));
            }
            K::Lt | K::Le | K::Gt | K::Ge | K::EqEq | K::NotEq => {
                let operand = self.kinds.fresh();
                self.index(left, &operand, cx);
                self.index(right, &operand, cx);
                if !matches!(op, K::EqEq | K::NotEq) {
                    cx.numbers
                        .push((self.span(left), self.text_of(left), operand, false));
                }
                let truth = self.truth(node);
                self.expect_kind(&truth, expected, node);
            }
            K::AndAnd | K::OrOr => {
                let truth = self.truth(node);
                self.index(left, &truth, cx);
                self.index(right, &truth, cx);
                self.expect_kind(&truth, expected, node);
            }
            K::PipeGt => {
                let argument = self.infer_index(left, cx);
                self.index(right, &Kind::arrow(argument, expected.clone()), cx);
            }
            _ => {
                let text = node
                    .child_tokens()
                    .find(|t| t.kind == op)
                    .map_or("", |t| t.text(self.text));
                self.error(
                    codes::T002,
                    self.span(node),
                    format!("`{text}` is not an operator of type-level expressions"),
                );
            }
        }
    }

    /// The kind `Truth` of the module or its imports, which `if`, `&&` and
    /// comparisons take or give: a kind with the members `Yes` and `No`.
    pub(super) fn truth(&mut self, node: &Node) -> Kind {
        if let Found::Entity(entity) = self.env.find(Namespace::Type, "Truth")
            && let Some(def) = self.env.type_def(&entity.module, "Truth")
            && let Form::Kind { members, .. } = &def.form
            && members.len() == 2
            && ["Yes", "No"].iter().all(|m| members.iter().any(|n| n == m))
        {
            return def.kind.clone();
        }
        self.error(
            codes::T002,
            self.span(node),
            "a type-level condition has the kind `Truth`: declare `kind Truth = Yes | No`",
        );
        self.kinds.fresh()
    }

    /// The end of a declaration: numbers whose kind is still open take
    /// `Nat`, or `Int` when one of them is negative; an empty list needs
    /// its element's kind.
    pub(super) fn settle_indices(&mut self, cx: &mut Elab) {
        let numbers = mem::take(&mut cx.numbers);
        for (_, _, kind, _) in &numbers {
            if matches!(self.kinds.resolve(kind), Kind::Meta(_)) {
                let negative = numbers.iter().any(|(_, _, k, negative)| {
                    *negative && self.kinds.resolve(k) == self.kinds.resolve(kind)
                });
                let default = if negative { Kind::Int } else { Kind::Nat };
                let _ = self.kinds.unify(kind, &default);
            }
        }
        for (span, text, kind, negative) in numbers {
            match self.kinds.resolve(&kind) {
                Kind::Nat if negative => self.negative_nat(span, &text),
                Kind::Nat | Kind::Int => {}
                other => self.error(
                    codes::T002,
                    span,
                    format!(
                        "`{text}` is a number, but {} is expected here",
                        article(&other)
                    ),
                ),
            }
        }
        for (span, element) in mem::take(&mut cx.empties) {
            if matches!(self.kinds.resolve(&element), Kind::Meta(_)) {
                self.error(
                    codes::T002,
                    span,
                    "the kind of the elements of `[]` is unknown: give the list a kind signature, or use it where its kind is known",
                );
            }
        }
    }
}

/// `a Truth`, `an Int`.
fn article(kind: &Kind) -> String {
    let text = kind.to_string();
    let vowel = text.starts_with(['A', 'E', 'I', 'O', 'U']);
    format!("{} {text}", if vowel { "an" } else { "a" })
}
