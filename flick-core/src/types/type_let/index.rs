//! Type-level expressions, checked and turned into [`Term`]s. The body of a
//! `type let` is checked against the kind its signature, or inference,
//! gives the result; numbers, lists and operators are in
//! [`super::operators`]. A `fun` parameter has one kind in its body.
//! Ordinary type syntax, such as arrows and records, is converted as a type
//! with the names the expression binds in scope.

use std::sync::Arc;

use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::Checker;
use crate::types::convert::{Free, TyVar};
use crate::types::env::{Form, Found};
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::ty::{Builtin, Ctor, Lam, Lit, Pat, Term, Type};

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
    /// The kinds of the subtractions whose kind is open, `?i` in the term.
    pub(super) subtractions: Vec<Kind>,
    /// Whether the parser reported part of the expression.
    pub(super) broken: bool,
    /// Where the expression stands in a type, what a new type variable
    /// there means.
    pub(super) free: Option<Free>,
    /// The values of the names bound outside the expression, the bottom of
    /// `locals`: the type variables around a type it is written in, which a
    /// closure keeps in its environment, where substitution and the region
    /// checks see them.
    pub(super) outer: Vec<Type>,
}

impl Elab {
    /// The de Bruijn index of the local at `position`.
    fn index_of(&self, position: usize) -> u32 {
        u32::try_from(self.locals.len() - 1 - position).expect("few locals")
    }
}

/// What stands for an expression that was reported.
pub(super) fn reported() -> Term {
    Term::Ty(Type::Error, Vec::new())
}

impl Checker<'_> {
    /// Checks a type-level expression against `expected`.
    pub(super) fn index(&mut self, node: &Node, expected: &Kind, cx: &mut Elab) -> Term {
        let children: Vec<&Node> = node.nodes().collect();
        match node.kind {
            K::ParenType => self.index(children[0], expected, cx),
            K::TypeBlock => self.index_block(&children, expected, cx),
            K::NameType if node.has_token(K::String) => {
                self.expect_kind(&Kind::Symbol, expected, node);
                let text = node.child_tokens().find(|t| t.kind == K::String);
                let text = text.map_or("", |t| t.text(self.text));
                Term::Lit(Lit::Symbol(literal::string_value(text)))
            }
            K::NameType if node.has_token(K::NoneKw) => self.as_type(node, expected, cx),
            K::NameType => match self.index_name(node, cx) {
                Some((term, found)) => {
                    self.expect_kind(&found, expected, node);
                    term
                }
                None => reported(),
            },
            K::AppType => self.index_app(node, &children, expected, cx),
            K::LitType => self.index_literal(node, expected, cx),
            K::ListType => {
                let element = self.element_kind(node, expected);
                if children.is_empty() {
                    cx.empties.push((self.span(node), element.clone()));
                }
                let items = children.iter().map(|item| self.index(item, &element, cx));
                Term::List(items.collect())
            }
            K::TupleType if self.kinds.resolve(expected) == Kind::Type => {
                self.as_type(node, expected, cx)
            }
            K::TupleType => {
                let parts: Vec<Kind> = children.iter().map(|_| self.kinds.fresh()).collect();
                self.expect_kind(&Kind::Tuple(parts.clone()), expected, node);
                let items = children.iter().zip(&parts);
                Term::Tuple(
                    items
                        .map(|(child, part)| self.index(child, part, cx))
                        .collect(),
                )
            }
            K::FunType => self.index_fun(&children, expected, node, cx),
            K::IfType => {
                let truth = self.truth(node);
                let condition = self.index(children[0], &truth, cx);
                let mut branches = children[1..].iter().map(|b| self.index(b, expected, cx));
                let yes = branches.next().unwrap_or_else(reported);
                let no = branches.next().unwrap_or_else(reported);
                Term::If(Arc::new(condition), Arc::new(yes), Arc::new(no))
            }
            K::MatchType => self.index_match(node, &children, expected, cx),
            K::BinaryType | K::UnionType => self.index_operator(node, &children, expected, cx),
            K::Error => {
                cx.broken = true;
                reported()
            }
            K::HoleType => {
                self.error(
                    codes::T002,
                    self.span(node),
                    "a type-level expression has no holes: write the index",
                );
                reported()
            }
            _ => self.as_type(node, expected, cx),
        }
    }

    /// An expression and its kind, from the expression alone.
    pub(super) fn infer_index(&mut self, node: &Node, cx: &mut Elab) -> (Term, Kind) {
        let kind = self.kinds.fresh();
        (self.index(node, &kind, cx), kind)
    }

    /// Ordinary type syntax, converted as a type with the bound names in
    /// scope as type variables of their kinds.
    pub(super) fn as_type(&mut self, node: &Node, expected: &Kind, cx: &mut Elab) -> Term {
        let mark = self.cx.tyvars.len();
        self.cx
            .tyvars
            .extend(cx.locals.iter().map(|(name, kind)| TyVar {
                name: name.clone(),
                ty: Type::Var(name.clone()),
                kind: kind.clone(),
            }));
        let ty = self.ty(node, expected, cx.free.unwrap_or(Free::Reject));
        // a variable the type brings in is one of the type around the
        // expression, bound outside it
        let brought = self.cx.tyvars.split_off(mark + cx.locals.len());
        self.cx.tyvars.truncate(mark);
        for var in brought {
            cx.locals.insert(0, (var.name.clone(), var.kind.clone()));
            cx.outer.insert(0, var.ty.clone());
            self.cx.tyvars.push(var);
        }
        // the innermost binding of each name the type may use
        let mut names: Vec<(String, u32)> = Vec::new();
        for (position, (name, _)) in cx.locals.iter().enumerate().rev() {
            if !names.iter().any(|(n, _)| n == name) {
                names.push((name.clone(), cx.index_of(position)));
            }
        }
        Term::Ty(ty, names)
    }

    /// Local `let`s, then the result.
    fn index_block(&mut self, items: &[&Node], expected: &Kind, cx: &mut Elab) -> Term {
        let mark = cx.locals.len();
        let Some((result, lets)) = items.split_last() else {
            return reported();
        };
        let mut bound: Vec<(Pat, Term)> = Vec::new();
        for item in lets {
            if item.kind != K::TypeLet {
                self.infer_index(item, cx);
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
            let mut patterns = Vec::new();
            for param in &params {
                let kind = self.kinds.fresh();
                patterns.push(self.index_irrefutable(param, &kind, cx));
                kinds.push(kind);
            }
            let (mut value, result_kind) = self.infer_index(body, cx);
            cx.locals.truncate(inner);
            for pat in patterns.into_iter().rev() {
                value = Term::Lam(Arc::new(Lam { pat, body: value }));
            }
            let kind = Kind::arrows(kinds.into_iter(), result_kind);
            bound.push((self.index_irrefutable(binder, &kind, cx), value));
        }
        let result = self.index(result, expected, cx);
        cx.locals.truncate(mark);
        bound.into_iter().rev().fold(result, |rest, (pat, value)| {
            Term::Local(pat, Arc::new(value), Arc::new(rest))
        })
    }

    /// `fun p … -> body`: each parameter takes an arrow of `expected`.
    fn index_fun(
        &mut self,
        children: &[&Node],
        expected: &Kind,
        node: &Node,
        cx: &mut Elab,
    ) -> Term {
        let mark = cx.locals.len();
        let Some((body, params)) = children.split_last() else {
            return reported();
        };
        let mut rest = expected.clone();
        let mut pats = Vec::new();
        for param in params {
            let (from, to) = self.arrow_of(&rest, node);
            pats.push(self.index_irrefutable(param, &from, cx));
            rest = to;
        }
        let body = self.index(body, &rest, cx);
        cx.locals.truncate(mark);
        pats.into_iter()
            .rev()
            .fold(body, |body, pat| Term::Lam(Arc::new(Lam { pat, body })))
    }

    /// The parameter and the result of an arrow kind, made one if unknown.
    pub(super) fn arrow_of(&mut self, kind: &Kind, node: &Node) -> (Kind, Kind) {
        if let Kind::Arrow(from, to) | Kind::Fun(from, to) = self.kinds.resolve(kind) {
            return (*from, *to);
        }
        // a parameter or a `fun` of a type-level expression is a function
        let (from, to) = (self.kinds.fresh(), self.kinds.fresh());
        let fun = Kind::Fun(Box::new(from.clone()), Box::new(to.clone()));
        self.expect_kind(&fun, kind, node);
        (from, to)
    }

    /// `f a b`: the function's kind gives the kind of each argument.
    fn index_app(
        &mut self,
        node: &Node,
        children: &[&Node],
        expected: &Kind,
        cx: &mut Elab,
    ) -> Term {
        let Some((head, args)) = children.split_first() else {
            return reported();
        };
        let (mut term, mut kind) = self.infer_index(head, cx);
        for arg in args {
            let (from, to) = match self.kinds.resolve(&kind) {
                Kind::Arrow(from, to) | Kind::Fun(from, to) => (*from, *to),
                Kind::Meta(_) => self.arrow_of(&kind, head),
                other => {
                    let text = self.text_of(head);
                    self.error(
                        codes::T002,
                        self.span(arg),
                        format!("`{text}` has kind {other}, which takes no more arguments"),
                    );
                    return reported();
                }
            };
            let arg = self.index(arg, &from, cx);
            term = Term::App(Arc::new(term), Arc::new(arg));
            kind = to;
        }
        self.expect_kind(&kind, expected, node);
        term
    }

    /// A name in an expression and its kind: a bound name, a variable of the
    /// signature around it, or a type-level name in scope; a term is an
    /// error of its phase.
    fn index_name(&mut self, node: &Node, cx: &mut Elab) -> Option<(Term, Kind)> {
        let lowercase = node
            .child_tokens()
            .last()
            .is_some_and(|t| t.kind == K::Ident);
        if !lowercase {
            let (ctor, kind) = self.index_con(node)?;
            return Some((con_term(ctor), kind));
        }
        let name = node.child_tokens().last()?.text(self.text).to_owned();
        if let Some(position) = cx.locals.iter().rposition(|(n, _)| *n == name) {
            return Some((
                Term::Var(cx.index_of(position)),
                cx.locals[position].1.clone(),
            ));
        }
        if let Some(var) = self.cx.tyvars.iter().rev().find(|v| v.name == name) {
            return Some((Term::Ty(var.ty.clone(), Vec::new()), var.kind.clone()));
        }
        if let Some(free) = cx.free {
            // a variable the type brings in here is bound outside the expression
            let (ty, kind) = self.type_name(node, free)?;
            cx.locals.insert(0, (name, kind.clone()));
            cx.outer.insert(0, ty);
            return Some((Term::Var(cx.index_of(0)), kind));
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
            Form::TypeLet { .. } => (
                Ctor::Let {
                    module: module.clone(),
                    name: name.clone(),
                },
                def.kind,
            ),
            // an operation of the core library is a function
            _ if lang::table().row_operation(&module, name).is_some() => (
                Ctor::Type {
                    module: module.clone(),
                    name: name.clone(),
                },
                def.kind.as_functions(),
            ),
            _ => (
                Ctor::Type {
                    module: module.clone(),
                    name: name.clone(),
                },
                def.kind,
            ),
        };
        Some((ctor, self.kinds.instantiate(&kind)))
    }

    /// `match t with | p -> body …`: every arm's pattern has the kind of
    /// `t`, and together they cover it.
    fn index_match(
        &mut self,
        node: &Node,
        children: &[&Node],
        expected: &Kind,
        cx: &mut Elab,
    ) -> Term {
        let Some((scrutinee, arms)) = children.split_first() else {
            return reported();
        };
        let (subject, kind) = self.infer_index(scrutinee, cx);
        let mut rows: Vec<Pat> = Vec::new();
        let mut terms = Vec::new();
        for arm in arms {
            let mark = cx.locals.len();
            let mut parts = arm.nodes();
            let pat = parts
                .next()
                .map_or(Pat::Any, |p| self.index_pattern(p, &kind, cx));
            let body = parts
                .next()
                .map_or_else(reported, |b| self.index(b, expected, cx));
            cx.locals.truncate(mark);
            rows.push(pat.clone());
            terms.push((pat, body));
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
        Term::Match(Arc::new(subject), terms)
    }
}

/// The term a type-level constructor or name stands for.
fn con_term(ctor: Ctor) -> Term {
    match ctor {
        Ctor::Succ => Term::Builtin(Builtin::Succ),
        Ctor::Cons => Term::Builtin(Builtin::Cons),
        Ctor::Nil => Term::List(Vec::new()),
        Ctor::Let { module, name } => Term::Let { module, name },
        Ctor::Type { module, name }
            if let Some(op) = lang::table().row_operation(&module, &name) =>
        {
            Term::Builtin(Builtin::Row(op))
        }
        Ctor::Member { module, name } | Ctor::Type { module, name } => {
            Term::Ty(Type::con(&module, &name), Vec::new())
        }
        _ => reported(),
    }
}
