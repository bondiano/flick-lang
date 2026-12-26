//! Type-level expressions, checked and turned into [`Term`]s. The body of a
//! `type let` is checked against the kind its signature, or inference,
//! gives the result; numbers, lists and operators are in
//! [`super::operators`]. A `fun` parameter has one kind in its body.
//! Ordinary type syntax, such as arrows and records, is converted as a type
//! with the names the expression binds in scope.

use std::sync::Arc;

use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::Checker;
use crate::types::convert::{Free, TyVar};
use crate::types::kinds::Kind;
use crate::types::ty::{Lam, Lit, Pat, Term, Type};

#[path = "index_names.rs"]
mod names;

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
    /// Pre-order branch/arm byte spans `[start, end]` of `IfType` and `MatchType`.
    #[cfg(not(target_arch = "wasm32"))]
    pub(super) branches: Vec<[u32; 2]>,
    /// Pre-order byte spans of the applications, one for each argument.
    pub(super) calls: Vec<[u32; 2]>,
}

/// How many places of branches and calls [`Elab`] has.
#[derive(Clone, Copy)]
pub(super) struct Noted {
    #[cfg(not(target_arch = "wasm32"))]
    branches: usize,
    calls: usize,
}

impl Elab {
    pub(super) fn noted(&self) -> Noted {
        Noted {
            #[cfg(not(target_arch = "wasm32"))]
            branches: self.branches.len(),
            calls: self.calls.len(),
        }
    }

    /// Drops the places noted since `mark`, whose terms are not kept.
    pub(super) fn forget_since(&mut self, mark: Noted) {
        #[cfg(not(target_arch = "wasm32"))]
        self.branches.truncate(mark.branches);
        self.calls.truncate(mark.calls);
    }

    /// Puts the places noted since `middle` before those from `start` to it.
    pub(super) fn swap_noted(&mut self, start: Noted, middle: Noted) {
        #[cfg(not(target_arch = "wasm32"))]
        self.branches[start.branches..].rotate_left(middle.branches - start.branches);
        self.calls[start.calls..].rotate_left(middle.calls - start.calls);
    }

    /// The de Bruijn index of the local at `position`.
    pub(self) fn index_of(&self, position: usize) -> u32 {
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
                #[cfg(not(target_arch = "wasm32"))]
                {
                    let branch_span = |b: Option<&&Node>| {
                        b.map_or([node.range().0, node.range().1], |n| {
                            [n.range().0, n.range().1]
                        })
                    };
                    cx.branches.push(branch_span(children.get(1)));
                    cx.branches.push(branch_span(children.get(2)));
                }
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
                let mark = cx.noted();
                self.infer_index(item, cx);
                cx.forget_since(mark);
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
        let mark = cx.noted();
        cx.calls
            .extend(args.iter().map(|_| [node.range().0, node.range().1]));
        let (mut term, mut kind) = self.infer_index(head, cx);
        for arg in args {
            let (from, to) = match self.kinds.resolve(&kind) {
                Kind::Arrow(from, to) | Kind::Fun(from, to) => (*from, *to),
                Kind::Meta(_) => self.arrow_of(&kind, head),
                other => {
                    cx.forget_since(mark);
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
        #[cfg(not(target_arch = "wasm32"))]
        for arm in arms {
            cx.branches.push([arm.range().0, arm.range().1]);
        }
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
