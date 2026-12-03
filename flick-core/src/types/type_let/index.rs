//! The kinds of type-level expressions: the body of a `type let` is checked
//! against the kind its signature, or inference, gives the result. A
//! literal takes the numeric kind expected of it, `Nat` when nothing says
//! and `Int` when it is negative; a list has one kind of element; `if`
//! takes a `Truth`; a `fun` parameter has one kind in its body. Ordinary
//! type syntax, such as arrows and records, is converted as a type with the
//! names the expression binds in scope.

use super::patterns::Pat;
use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::convert::{Free, TyVar};
use crate::types::env::{Form, Found};
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::ty::Type;

/// What checking one declaration's expressions keeps.
#[derive(Default)]
pub(super) struct Elab {
    /// The names bound around the expression, innermost last.
    pub(super) locals: Vec<(String, Kind)>,
    /// The module's own terms, which a type-level expression must not use.
    pub(super) terms: Vec<String>,
    /// Numbers and arithmetic, whose kind the end of the declaration
    /// decides: each with its text and whether it is a negative literal.
    pub(super) numbers: Vec<(Span, String, Kind, bool)>,
    /// Empty lists, with the kind of their elements.
    pub(super) empties: Vec<(Span, Kind)>,
    /// An index form without a representation in the applicative reducer.
    pub(super) symbolic: bool,
    /// The reducer represents lists of symbols once their element kind is known.
    pub(super) list_elements: Vec<Kind>,
    /// Whether the parser reported part of the expression.
    pub(super) broken: bool,
}

/// The identity of a type-level constructor a pattern can match.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Ctor {
    /// A member of a `kind`.
    Member {
        module: String,
        name: String,
    },
    Zero,
    Succ,
    Nil,
    Cons,
    Tuple(usize),
    /// A literal of a kind without a finite set of members.
    Lit(String),
    /// A rigid type constructor, matched on a type.
    Type {
        module: String,
        name: String,
    },
    /// A `type let`, which no pattern can match.
    Let,
}

impl Checker<'_> {
    /// Checks a type-level expression against `expected`.
    pub(super) fn index(&mut self, node: &Node, expected: &Kind, cx: &mut Elab) {
        let children: Vec<&Node> = node.nodes().collect();
        match node.kind {
            K::ParenType => self.index(children[0], expected, cx),
            K::TypeBlock => self.index_block(&children, expected, cx),
            K::NameType if node.has_token(K::String) => {
                self.expect_kind(&Kind::Symbol, expected, node);
            }
            K::NameType if node.has_token(K::NoneKw) => self.as_type(node, expected, cx),
            K::NameType => {
                if let Some(found) = self.index_name(node, cx) {
                    self.expect_kind(&found, expected, node);
                }
            }
            K::AppType => self.index_app(node, &children, expected, cx),
            K::LitType => self.index_literal(node, expected, cx),
            K::ListType => {
                let element = self.element_kind(node, expected);
                cx.list_elements.push(element.clone());
                for item in &children {
                    self.index(item, &element, cx);
                }
                if children.is_empty() {
                    cx.empties.push((self.span(node), element));
                }
            }
            K::TupleType if self.kinds.resolve(expected) == Kind::Type => {
                self.as_type(node, expected, cx);
            }
            K::TupleType => {
                cx.symbolic = true;
                let parts: Vec<Kind> = children.iter().map(|_| self.kinds.fresh()).collect();
                self.expect_kind(&Kind::Tuple(parts.clone()), expected, node);
                for (child, part) in children.iter().zip(&parts) {
                    self.index(child, part, cx);
                }
            }
            K::FunType => self.index_fun(&children, expected, node, cx),
            K::IfType => {
                let truth = self.truth(node);
                self.index(children[0], &truth, cx);
                for branch in &children[1..] {
                    self.index(branch, expected, cx);
                }
            }
            K::MatchType => self.index_match(node, &children, expected, cx),
            K::BinaryType | K::UnionType => self.index_operator(node, &children, expected, cx),
            K::Error => cx.broken = true,
            K::HoleType => {
                self.error(
                    codes::T002,
                    self.span(node),
                    "a type-level expression has no holes: write the index",
                );
            }
            _ => self.as_type(node, expected, cx),
        }
    }

    /// The kind of an expression, from the expression alone.
    pub(super) fn infer_index(&mut self, node: &Node, cx: &mut Elab) -> Kind {
        let kind = self.kinds.fresh();
        self.index(node, &kind, cx);
        kind
    }

    /// Ordinary type syntax, converted as a type with the bound names in
    /// scope as type variables of their kinds.
    pub(super) fn as_type(&mut self, node: &Node, expected: &Kind, cx: &Elab) {
        let mark = self.cx.tyvars.len();
        self.cx
            .tyvars
            .extend(cx.locals.iter().map(|(name, kind)| TyVar {
                name: name.clone(),
                ty: Type::Var(name.clone()),
                kind: kind.clone(),
            }));
        self.ty(node, expected, Free::Reject);
        self.cx.tyvars.truncate(mark);
    }

    /// Local `let`s, then the result.
    fn index_block(&mut self, items: &[&Node], expected: &Kind, cx: &mut Elab) {
        let mark = cx.locals.len();
        let Some((result, lets)) = items.split_last() else {
            return;
        };
        for item in lets {
            if item.kind != K::TypeLet {
                let kind = self.kinds.fresh();
                self.index(item, &kind, cx);
                continue;
            }
            let parts: Vec<&Node> = item.nodes().collect();
            let [binder, rest @ ..] = &parts[..] else {
                continue;
            };
            let Some(body) = rest.last() else {
                continue;
            };
            let params: Vec<&Node> = rest
                .iter()
                .filter(|n| n.kind == K::Params)
                .flat_map(|n| n.nodes())
                .collect();
            // `let f x = …` is `let f = fun x -> …`: its parameters scope over its body alone
            let inner = cx.locals.len();
            let mut kinds = Vec::new();
            for param in &params {
                let kind = self.kinds.fresh();
                self.index_irrefutable(param, &kind, cx);
                kinds.push(kind);
            }
            let result_kind = self.infer_index(body, cx);
            cx.locals.truncate(inner);
            let kind = Kind::arrows(kinds.into_iter(), result_kind);
            self.index_irrefutable(binder, &kind, cx);
        }
        self.index(result, expected, cx);
        cx.locals.truncate(mark);
    }

    /// `fun p … -> body`: each parameter takes an arrow of `expected`.
    fn index_fun(&mut self, children: &[&Node], expected: &Kind, node: &Node, cx: &mut Elab) {
        let mark = cx.locals.len();
        let Some((body, params)) = children.split_last() else {
            return;
        };
        let mut rest = expected.clone();
        for param in params {
            let (from, to) = self.arrow_of(&rest, node);
            self.index_irrefutable(param, &from, cx);
            rest = to;
        }
        self.index(body, &rest, cx);
        cx.locals.truncate(mark);
    }

    /// The parameter and the result of an arrow kind, made one if unknown.
    pub(super) fn arrow_of(&mut self, kind: &Kind, node: &Node) -> (Kind, Kind) {
        if let Kind::Arrow(from, to) = self.kinds.resolve(kind) {
            return (*from, *to);
        }
        let (from, to) = (self.kinds.fresh(), self.kinds.fresh());
        self.expect_kind(&Kind::arrow(from.clone(), to.clone()), kind, node);
        (from, to)
    }

    /// `f a b`: the function's kind gives the kind of each argument.
    fn index_app(&mut self, node: &Node, children: &[&Node], expected: &Kind, cx: &mut Elab) {
        let Some((head, args)) = children.split_first() else {
            return;
        };
        let mut kind = self.infer_index(head, cx);
        for arg in args {
            let (from, to) = match self.kinds.resolve(&kind) {
                Kind::Arrow(from, to) => (*from, *to),
                Kind::Meta(_) => self.arrow_of(&kind, head),
                other => {
                    let text = self.text_of(head);
                    self.error(
                        codes::T002,
                        self.span(arg),
                        format!("`{text}` has kind {other}, which takes no more arguments"),
                    );
                    return;
                }
            };
            self.index(arg, &from, cx);
            kind = to;
        }
        self.expect_kind(&kind, expected, node);
    }

    /// The kind of a name in an expression: a bound name, or a type-level
    /// name in scope; a term is an error of its phase.
    fn index_name(&mut self, node: &Node, cx: &mut Elab) -> Option<Kind> {
        let lowercase = node
            .child_tokens()
            .last()
            .is_some_and(|t| t.kind == K::Ident);
        if !lowercase {
            let (ctor, kind) = self.index_con(node)?;
            cx.symbolic |= matches!(ctor, Ctor::Succ | Ctor::Cons)
                && !self.typing.type_names.contains_key(&node.range());
            return Some(kind);
        }
        let name = node.child_tokens().last()?.text(self.text).to_owned();
        if let Some((_, kind)) = cx.locals.iter().rev().find(|(n, _)| *n == name) {
            return Some(kind.clone());
        }
        let span = self.span(node);
        if cx.terms.contains(&name)
            || !matches!(self.env.find(Namespace::Value, &name), Found::Missing)
        {
            self.error(
                codes::T095,
                span,
                format!(
                    "`{name}` is a term, and a type-level expression uses only type-level names: a type-level function is declared with `type let` and capitalized"
                ),
            );
        } else {
            self.error(
                codes::T001,
                span,
                format!(
                    "unknown type-level variable `{name}`: bind it as a parameter or with `let`"
                ),
            );
        }
        None
    }

    /// A capitalized type-level name: its identity as a constructor and
    /// its kind, fresh for each use of a declaration that quantifies.
    pub(super) fn index_con(&mut self, node: &Node) -> Option<(Ctor, Kind)> {
        let path: Vec<String> = node
            .child_tokens()
            .filter(|t| matches!(t.kind, K::Con | K::Ident))
            .map(|t| t.text(self.text).to_owned())
            .collect();
        let (name, qualifier) = path.split_last()?;
        if qualifier.is_empty() && matches!(self.env.find(Namespace::Type, name), Found::Missing) {
            match name.as_str() {
                "Succ" => return Some((Ctor::Succ, Kind::arrow(Kind::Nat, Kind::Nat))),
                "Cons" => {
                    let element = self.kinds.fresh();
                    let list = Kind::List(Box::new(element.clone()));
                    return Some((
                        Ctor::Cons,
                        Kind::arrow(element, Kind::arrow(list.clone(), list)),
                    ));
                }
                _ => {}
            }
            if !matches!(self.env.find(Namespace::Constructor, name), Found::Missing) {
                self.error(
                    codes::T095,
                    self.span(node),
                    format!(
                        "`{name}` is a constructor of a term type: a type-level expression builds indices of a `kind` and types"
                    ),
                );
                return None;
            }
        }
        let (module, def) = self.find_type(node, &qualifier.join("."), name)?;
        self.typing.type_names.insert(
            (node.range().0, node.range().1),
            (module.clone(), name.clone()),
        );
        let member = Ctor::Member {
            module: module.clone(),
            name: name.clone(),
        };
        let (ctor, kind) = match def.form {
            Form::Kind {
                member: Some(kind), ..
            } => (member, kind),
            Form::Kind { .. } => {
                self.error(
                    codes::T002,
                    self.span(node),
                    format!("`{name}` is a kind, and a type-level expression uses its members"),
                );
                return None;
            }
            Form::KindMember if lang::is(Lang::RowNil, &module, name) => (Ctor::Nil, def.kind),
            Form::KindMember if lang::is(Lang::RowCons, &module, name) => (Ctor::Cons, def.kind),
            Form::KindMember => (member, def.kind),
            Form::TypeLet { .. } => (Ctor::Let, def.kind),
            _ => (
                Ctor::Type {
                    module,
                    name: name.clone(),
                },
                def.kind,
            ),
        };
        Some((ctor, self.kinds.instantiate(&kind)))
    }

    /// `match t with | p -> body …`: every arm's pattern has the kind of
    /// `t`, and together they cover it.
    fn index_match(&mut self, node: &Node, children: &[&Node], expected: &Kind, cx: &mut Elab) {
        let Some((scrutinee, arms)) = children.split_first() else {
            return;
        };
        let kind = self.infer_index(scrutinee, cx);
        let mut rows: Vec<Pat> = Vec::new();
        for arm in arms {
            let mark = cx.locals.len();
            let mut parts = arm.nodes();
            if let Some(pattern) = parts.next() {
                rows.push(self.index_pattern(pattern, &kind, cx));
            }
            for body in parts {
                self.index(body, expected, cx);
            }
            cx.locals.truncate(mark);
        }
        if let Some(missing) = self.uncovered(&rows, &kind) {
            self.error(
                codes::T099,
                self.span(node),
                format!(
                    "this `match` does not cover `{missing}`: add an arm for it, or one with `_`"
                ),
            );
        }
    }
}
