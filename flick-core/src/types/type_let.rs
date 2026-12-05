//! Type-level functions and kind signatures. A `type let` is declared with
//! the module's types, a kind signature gives the kind of the declaration
//! of its module that has its name, and the body of a `type let` is checked
//! against that kind ([`index`]): type-level names and the parameters it
//! binds, never a term. Applicative bodies are stored for reduction.

use std::collections::HashMap;
use std::mem;
use std::sync::Arc;

use super::Checker;
use super::convert::Free;
use super::env::{Form, Found, TypeDef};
use super::kinds::Kind;
use super::ty::{Body, Builtin, Fun, Index, Type};
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::Namespace;
use crate::resolve::{ItemKind, declarations, module_syntax};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use eval::Fuel;
pub(super) use eval::Stop;
use index::Elab;
pub(super) use obligations::{Obligations, row_call, waits};

#[derive(Default)]
pub(super) struct State {
    /// Calls written or instantiated where they wait: once their unknowns
    /// are solved, one may reject its input, which is checked at the end.
    pub(super) pending: Vec<(Type, Span)>,
}

/// The index expressions of types, which only a reduction turns into a type.
pub(super) fn is_index_expression(kind: K) -> bool {
    matches!(
        kind,
        K::FunType | K::IfType | K::MatchType | K::LitType | K::ListType | K::BinaryType
    )
}

/// A call of a type-level function: of a `type let`, a `fun` or an
/// operation of the core library.
pub(super) fn is_call(ty: &Type) -> bool {
    matches!(ty, Type::Index(index) if matches!(**index, Index::Apply { .. }))
}

/// Calls `f` on each call of `ty` that is no argument of another: the
/// arguments of a call are obligations of the branch that selects them,
/// checked when it does.
pub(super) fn outer_calls(ty: &Type, f: &mut dyn FnMut(&Type)) {
    if is_call(ty) {
        f(ty);
    } else {
        ty.for_each_child(&mut |child| outer_calls(child, f));
    }
}

/// A call is equal to another type only when it is the same call: what it
/// returns says nothing of its arguments.
pub(super) fn neutral_call_equality(a: &Type, b: &Type) -> Option<bool> {
    (is_call(a) || is_call(b)).then(|| a == b)
}

impl Checker<'_> {
    /// Declares every `type let` of the module, with the kind of its
    /// signature or one to infer.
    pub(super) fn declare_type_lets(&mut self, decls: &[&Node]) {
        for decl in decls.iter().filter(|d| d.kind == K::TypeLetDecl) {
            let Some(name) = self.con_token(decl) else {
                continue;
            };
            let params = decl
                .nodes()
                .filter(|n| n.kind == K::Params)
                .flat_map(Node::nodes)
                .map(|p| self.text_of(p))
                .collect();
            let kind = self.kinds.fresh();
            self.env.define_type(
                &name,
                TypeDef {
                    kind,
                    form: Form::TypeLet {
                        params,
                        recursive: decl.has_token(K::RecKw),
                        body: None,
                    },
                    variance: Vec::new(),
                    native: None,
                    waits: Vec::new(),
                },
            );
            self.env.declare(Namespace::Type, &name);
        }
    }

    /// Gives each declaration the kind of its signature, before the bodies
    /// of the module's types are converted: one signature for a name of the
    /// module that a `type`, a `type alias` or a `type let` declares.
    pub(super) fn kind_signatures(&mut self, decls: &[&Node]) {
        let mut seen: HashMap<String, Span> = HashMap::new();
        for sig in decls.iter().filter(|d| d.kind == K::KindSignature) {
            let Some(name) = self.con_token(sig) else {
                continue;
            };
            let at = self.signature_name_span(sig);
            if let Some(first) = seen.get(&name) {
                self.diagnostic(
                    Diagnostic::error(
                        codes::T093,
                        format!("`{name}` has a kind signature already"),
                        at,
                    )
                    .with_related(*first, "its kind signature"),
                );
                continue;
            }
            seen.insert(name.clone(), at);
            let Some(owner) = self.signature_owner(decls, &name, at) else {
                continue;
            };
            let Some(kind_node) = sig.nodes().last() else {
                continue;
            };
            let mut signed = self.kind_scheme(kind_node);
            if owner_is_type_let(decls, self, &name) {
                signed = signed.as_functions();
            }
            self.apply_kind_signature(owner, &name, &signed, kind_node);
        }
        for decl in decls.iter().filter(|d| d.kind == K::TypeLetDecl) {
            let Some(name) = self.con_token(decl) else {
                continue;
            };
            if seen.contains_key(&name) {
                continue;
            }
            let why = if decl.has_token(K::RecKw) {
                "is recursive"
            } else if self.exposes_type(&name) {
                "is exported"
            } else {
                continue;
            };
            let at = self.signature_name_span(decl);
            self.error(
                codes::T094,
                at,
                format!(
                    "`{name}` {why}, so it needs its kind written: add `type {name} : …` to the module"
                ),
            );
        }
    }

    /// The kind of a kind signature: `forall k l.` at its start binds
    /// variables that each use of the declaration takes fresh.
    fn kind_scheme(&mut self, node: &Node) -> Kind {
        let Some(body) = node.nodes().last().filter(|_| node.kind == K::ForallType) else {
            return self.kind(node);
        };
        let vars = node
            .child_tokens()
            .filter(|t| t.kind == K::Ident)
            .map(|t| t.text(self.text).to_owned())
            .collect();
        let outer = mem::replace(&mut self.kind_vars, vars);
        let kind = self.kind(body);
        self.kind_vars = outer;
        kind
    }

    /// The declaration a kind signature of `name` describes, or `None`
    /// after reporting that there is none.
    fn signature_owner<'n>(
        &mut self,
        decls: &[&'n Node],
        name: &str,
        at: Span,
    ) -> Option<&'n Node> {
        let owner = decls.iter().copied().find(|d| {
            matches!(d.kind, K::TypeDecl | K::TypeLetDecl)
                && self.con_token(d).as_deref() == Some(name)
        });
        if let Some(owner) = owner {
            return Some(owner);
        }
        let other = decls.iter().copied().find(|d| {
            matches!(
                d.kind,
                K::KindDecl | K::ErrorDecl | K::ServiceDecl | K::ClassDecl | K::ModuleTypeDecl
            ) && self.con_token(d).as_deref() == Some(name)
        });
        let message = if other.is_some() {
            format!(
                "a kind signature describes a `type`, a `type alias` or a `type let`; `{name}` is none of them"
            )
        } else if let Found::Entity(entity) = self.env.find(Namespace::Type, name) {
            format!(
                "`{name}` is declared in `{}`: a kind signature describes a declaration of its own module",
                entity.module
            )
        } else {
            format!(
                "no declaration of `{name}` in this module: write `type {name} …` or `type let {name} …`"
            )
        };
        self.error(codes::T093, at, message);
        None
    }

    /// Unifies the kind a declaration has with the one its signature says;
    /// an abstract type without parameters takes the signature's kind.
    fn apply_kind_signature(&mut self, owner: &Node, name: &str, signed: &Kind, kind_node: &Node) {
        let module = self.env.module.clone();
        let Some(def) = self.env.type_def(&module, name) else {
            return;
        };
        let abstract_type = owner.kind == K::TypeDecl
            && !owner.has_token(K::Eq)
            && !owner.nodes().any(|n| n.kind == K::TypeParam);
        if abstract_type {
            if let Some(def) = self.env.type_def_mut(name) {
                def.kind = signed.clone();
            }
            return;
        }
        let declared = def.kind.clone();
        if let Form::TypeLet { params, .. } = &def.form {
            let arrows = arity(&self.kinds.resolve_deep(signed));
            if params.len() > arrows {
                self.error(
                    codes::T002,
                    self.span(kind_node),
                    format!(
                        "`{name}` takes {} parameter(s), but its kind signature has {arrows} arrow(s)",
                        params.len()
                    ),
                );
                return;
            }
        }
        if let Err((found, expected)) = self.kinds.unify(&declared, signed) {
            let (found, expected) = (
                self.kinds.resolve_deep(&found),
                self.kinds.resolve_deep(&expected),
            );
            self.diagnostic(
                Diagnostic::error(
                    codes::T002,
                    format!("`{name}` is declared with kind {found}, but its kind signature says {expected}"),
                    self.span(kind_node),
                )
                .with_related(self.signature_name_span(owner), "the declaration"),
            );
        }
    }

    /// Whether the module header exposes the type-level name `name`.
    fn exposes_type(&self, name: &str) -> bool {
        let Some(root) = self.root else {
            return false;
        };
        let syntax = module_syntax(root, self.text, self.file);
        let Some(header) = syntax.header else {
            return false;
        };
        header
            .exposing
            .iter()
            .flatten()
            .any(|item| match item.kind {
                ItemKind::All => true,
                ItemKind::Con | ItemKind::ConAll => item.name == name,
                ItemKind::Value => false,
            })
    }

    /// The span of a declaration's name.
    fn signature_name_span(&self, decl: &Node) -> Span {
        decl.child_tokens()
            .find(|t| matches!(t.kind, K::Con | K::Ident))
            .map_or_else(|| self.span(decl), |t| Span::new(self.file, t.start, t.end))
    }

    /// Checks every `type let` body against the kind of its declaration
    /// and keeps it to reduce: before the bodies of the module's types,
    /// which may apply it. Returns what [`Self::close_type_lets`] needs.
    pub(super) fn check_type_lets(&mut self, decls: &[&Node]) -> Vec<(String, bool, Span)> {
        let Some(root) = self.root else {
            return Vec::new();
        };
        if !decls.iter().any(|d| d.kind == K::TypeLetDecl) {
            return Vec::new();
        }
        let cyclic = self.cyclic_type_functions(decls);
        // the module's own terms, which a body must not use either
        let terms: Vec<String> = declarations(root, self.text, self.file)
            .into_iter()
            .filter(|d| d.namespace == Namespace::Value)
            .map(|d| d.name)
            .collect();
        let module = self.env.module.clone();
        let mut checked = Vec::new();
        for decl in decls.iter().filter(|d| d.kind == K::TypeLetDecl) {
            let Some(name) = self.con_token(decl) else {
                continue;
            };
            let Some(mut kind) = self.env.type_def(&module, &name).map(|d| d.kind.clone()) else {
                continue;
            };
            let before = self.diagnostics.len();
            let mut cx = Elab {
                terms: terms.clone(),
                ..Elab::default()
            };
            let mut params = Vec::new();
            let written = decl
                .nodes()
                .filter(|n| n.kind == K::Params)
                .flat_map(Node::nodes);
            for param in written {
                let from = match self.kinds.resolve(&kind) {
                    Kind::Arrow(from, to) | Kind::Fun(from, to) => {
                        kind = *to;
                        *from
                    }
                    Kind::Meta(_) => {
                        let (from, to) = self.arrow_of(&kind, decl);
                        kind = to;
                        from
                    }
                    // more parameters than its signature has arrows: reported with the signature
                    _ => {
                        kind = self.kinds.fresh();
                        self.kinds.fresh()
                    }
                };
                params.push(self.index_irrefutable(param, &from, &mut cx));
            }
            let mut term = match decl.nodes().find(|n| n.kind == K::TypeBlock) {
                Some(body) => self.index(body, &kind, &mut cx),
                None => index::reported(),
            };
            self.settle_indices(&mut cx, &mut term);
            let body = Body { params, term };
            let clean = self.diagnostics.len() == before && !cx.broken;
            // a cycle, or a recursion that may not end, keeps its calls
            if !cyclic.contains(&decl.range())
                && (!decl.has_token(K::RecKw)
                    || (clean && self.admits_recursion(decl, &name, &body)))
                && let Some(TypeDef {
                    form: Form::TypeLet { body: kept, .. },
                    ..
                }) = self.env.type_def_mut(&name)
            {
                *kept = Some(Arc::new(body));
            }
            // one with a signature, or one that needs one, was reported with the signatures
            let inferred = !decl.has_token(K::RecKw)
                && !self.exposes_type(&name)
                && !decls.iter().any(|d| {
                    d.kind == K::KindSignature && self.con_token(d).as_deref() == Some(&name)
                });
            checked.push((name, inferred && clean, self.signature_name_span(decl)));
        }
        checked
    }

    /// Closes the kind of each `type let` once the module's types are
    /// converted: what stays open of a binding without a signature is an
    /// error, and `Type` after it, as an interface holds no open kind.
    pub(super) fn close_type_lets(&mut self, checked: Vec<(String, bool, Span)>) {
        let module = self.env.module.clone();
        for (name, open_is_error, at) in checked {
            let Some(kind) = self.env.type_def(&module, &name).map(|d| d.kind.clone()) else {
                continue;
            };
            if open_is_error && self.kinds.resolve_deep(&kind).has_meta() {
                self.error(
                    codes::T094,
                    at,
                    format!(
                        "the body of `{name}` does not determine its kind: add `type {name} : …` to the module"
                    ),
                );
            }
            let closed = self.kinds.zonk(&kind, true);
            if let Some(def) = self.env.type_def_mut(&name) {
                def.kind = closed;
            }
        }
    }

    /// A type node of no other form: an index expression where a type is
    /// expected, checked against its kind and reduced, unless it is the
    /// argument of a call that may never need it; anything else was
    /// reported by the parser.
    pub(super) fn other_type(&mut self, node: &Node, expected: &Kind, free: Free) -> (Type, Kind) {
        if !is_index_expression(node.kind) && node.kind != K::UnionType {
            return (Type::Error, expected.clone());
        }
        let mut cx = Elab {
            free: Some(free),
            ..Elab::default()
        };
        for var in &self.cx.tyvars {
            cx.locals.push((var.name.clone(), var.kind.clone()));
            cx.outer.push(var.ty.clone());
        }
        let mut term = self.index(node, expected, &mut cx);
        self.settle_indices(&mut cx, &mut term);
        let thunk = Type::Index(Box::new(Index::Apply {
            fun: Fun::Thunk {
                term: Arc::new(term),
                env: cx.outer.into(),
            },
            args: Vec::new(),
        }));
        let ty = if self.let_args > 0 {
            thunk
        } else {
            self.reduce_type(&thunk, node)
        };
        (ty, expected.clone())
    }

    /// `Succ` and `Cons` where a type is written, unless a type of that name
    /// is in scope: functions that build a `Nat` and a list.
    pub(super) fn builtin_index(&mut self, qualifier: &str, name: &str) -> Option<(Type, Kind)> {
        if !qualifier.is_empty() || !matches!(self.env.find(Namespace::Type, name), Found::Missing)
        {
            return None;
        }
        let (builtin, kind) = match name {
            "Succ" => (Builtin::Succ, Kind::arrow(Kind::Nat, Kind::Nat)),
            "Cons" => {
                let element = self.kinds.fresh();
                let list = Kind::List(Box::new(element.clone()));
                (
                    Builtin::Cons,
                    Kind::arrow(element, Kind::arrow(list.clone(), list)),
                )
            }
            _ => return None,
        };
        let call = Index::Apply {
            fun: Fun::Builtin(builtin),
            args: Vec::new(),
        };
        Some((Type::Index(Box::new(call)), kind))
    }

    /// The error for an application of a `type let` of another module,
    /// whose body this module does not have.
    /// The normal form of a type-level computation where a type is needed;
    /// a computation over its budget or outside a primitive's domain is
    /// reported.
    pub(in crate::types) fn reduce_type(&mut self, ty: &Type, node: &Node) -> Type {
        let mut fuel = Fuel::new(eval::STEPS);
        match self.normalize_index(ty, &mut fuel) {
            Ok(normal) => normal,
            Err(Stop::Stuck) => ty.clone(),
            Err(stop) => self.reduction_stopped(stop, node),
        }
    }

    /// Reports why the computation written at `node` stops short of a value.
    pub(in crate::types) fn reduction_stopped(&mut self, stop: Stop, node: &Node) -> Type {
        let text = self.text_of(node);
        match stop {
            Stop::Domain(why) => {
                self.error(codes::T096, self.span(node), format!("`{text}` does not reduce: {why}"));
            }
            Stop::Limit(why) => {
                self.error(codes::T100, self.span(node), format!("reducing `{text}` stops: {why}"));
            }
            _ => self.error(
                codes::T100,
                self.span(node),
                format!(
                    "reducing `{text}` takes more than {} steps, or nests too deeply: compute less, or in a tail call",
                    eval::STEPS
                ),
            ),
        }
        Type::Error
    }
}

/// Whether the declaration a kind signature of `name` describes is a
/// `type let`, whose arrows are those of functions.
fn owner_is_type_let(decls: &[&Node], checker: &Checker<'_>, name: &str) -> bool {
    decls
        .iter()
        .any(|d| d.kind == K::TypeLetDecl && checker.con_token(d).as_deref() == Some(name))
}

/// The arrows of a kind: how many parameters it takes.
fn arity(kind: &Kind) -> usize {
    match kind {
        Kind::Arrow(_, result) | Kind::Fun(_, result) => 1 + arity(result),
        _ => 0,
    }
}

mod compare;
mod coverage;
mod cycles;
mod declared;
mod eval;
#[cfg(not(target_arch = "wasm32"))]
mod hidden;
mod index;
mod kind_decl;
mod obligations;
mod operators;
mod patterns;
mod pending;
mod positivity;
mod termination;

#[cfg(test)]
#[path = "type_let_tests.rs"]
mod tests;
