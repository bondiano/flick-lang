//! From the syntax of types, rows and kinds to [`Type`] and [`Kind`], checking
//! kinds on the way: every position decides the kind it expects, and the
//! kinds of type variables follow from where they are used.

use crate::types::Elided;
use std::mem;

use super::Checker;
use super::env::{Form, Found};
use super::kinds::Kind;
use super::regions::admit_owner;
use super::ty::{Binder, Builtin, Fun, Index, Ownership, Row, Scope, Type};
use crate::diagnostics::codes;
use crate::diagnostics::suggest::closest;
use crate::iface::Namespace;
use crate::syntax::cst::{Element, Node};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::lang::{self, Lang};

mod applications;
mod arrows;
pub(super) mod callbacks;
mod kinds;
mod omit;
mod quantified_head;
mod rows;
mod set_names;
mod sets;

use callbacks::localize_callback_rows;
pub use kinds::is_type;
use kinds::with_article;
use rows::{place_braces, written_none};

pub(super) fn node_ownership(node: &Node) -> Ownership {
    if node.has_token(K::LinearKw) {
        Ownership::Linear
    } else if node.has_token(K::AffineKw) {
        Ownership::Affine
    } else {
        Ownership::Unrestricted
    }
}

pub(super) fn as_value_kind(kind: Kind) -> Kind {
    match kind {
        Kind::Arrow(param, result) => Kind::Arrow(param, Box::new(as_value_kind(*result))),
        Kind::Constraint => Kind::Type,
        other => other,
    }
}

/// What a type variable that is not in scope means.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Free {
    /// A signature: quantified over the whole signature.
    Quantify,
    /// A local annotation: a type yet to be inferred.
    Fresh,
    /// A declaration body: only its parameters are in scope.
    Reject,
}

/// A type variable in scope: a `forall` binder while its body is converted,
/// a parameter of a declaration, or a variable of an enclosing signature.
#[derive(Debug, Clone)]
pub struct TyVar {
    pub name: String,
    pub ty: Type,
    pub kind: Kind,
}

impl Checker<'_> {
    /// A signature's type with its new free variables quantified, and
    /// whether the signature starts with a `forall` that binds all of them.
    pub fn signature(&mut self, node: &Node) -> (Type, bool) {
        let mark = self.cx.tyvars.len();
        let hole_ok = mem::replace(&mut self.hole_ok, true);
        self.annotation_contexts.push(self.store.lexical_context());
        let ty = self.ty(node, &Kind::Type, Free::Quantify);
        self.annotation_contexts.pop();
        self.hole_ok = hole_ok;
        let new: Vec<Binder> = self.cx.tyvars[mark..]
            .iter()
            .map(|v| Binder::new(v.name.clone(), self.kinds.resolve(&v.kind)))
            .collect();
        self.cx.tyvars.truncate(mark);
        let (ty, new) = localize_callback_rows(ty, new);
        let explicit = node.kind == K::ForallType && new.is_empty();
        let ty = match (new.is_empty(), ty) {
            (true, ty) => ty,
            (
                false,
                Type::Forall {
                    mut vars,
                    constraints,
                    body,
                },
            ) => {
                vars.splice(0..0, new);
                Type::Forall {
                    vars,
                    constraints,
                    body,
                }
            }
            (false, body) => Type::Forall {
                vars: new,
                constraints: Vec::new(),
                body: Box::new(body),
            },
        };
        let ty = self.default_kinds(&ty);
        self.validate_scheme_quantified_constraints(&ty, self.span(node));
        self.check_owned_payloads(&ty, self.span(node));
        let ty = self.live_scheme(&self.hidden_rows(&ty));
        #[cfg(feature = "ide")]
        self.typing.signature_types.insert(node.range(), ty.clone());
        (ty, explicit)
    }

    /// A local type annotation; its unknown variables are inferred.
    pub fn annotation(&mut self, node: &Node) -> Type {
        let mark = self.cx.tyvars.len();
        let hole_ok = mem::replace(&mut self.hole_ok, true);
        self.annotation_contexts.push(self.store.lexical_context());
        let ty = self.ty(node, &Kind::Type, Free::Fresh);
        self.annotation_contexts.pop();
        self.hole_ok = hole_ok;
        self.cx.tyvars.truncate(mark);
        let ty = self.default_kinds(&ty);
        self.validate_scheme_quantified_constraints(&ty, self.span(node));
        self.check_owned_payloads(&ty, self.span(node));
        self.place_qualifiers(&ty)
    }

    /// Kinds of `forall` binders, with what stayed unknown made `Type`.
    pub fn default_kinds(&mut self, t: &Type) -> Type {
        let out = self.default_kinds_inner(t);
        for (kind, span, text) in mem::take(&mut self.capability_arg_kinds) {
            let found = self.kinds.zonk(&kind, true);
            if !matches!(found, Kind::Type | Kind::ErrorRow) {
                self.error(
                    codes::T002,
                    span,
                    format!(
                        "`{text}` has kind {found}, but a Type or an ErrorRow is expected here"
                    ),
                );
            }
        }
        out
    }

    fn default_kinds_inner(&mut self, t: &Type) -> Type {
        match t {
            Type::Forall {
                vars,
                constraints,
                body,
            } => Type::Forall {
                vars: vars
                    .iter()
                    .map(|v| {
                        Binder::with_ownership(
                            v.name.clone(),
                            self.kinds.zonk(&v.kind, true),
                            v.ownership,
                        )
                    })
                    .collect(),
                constraints: constraints
                    .iter()
                    .map(|c| self.default_kinds_inner(c))
                    .collect(),
                body: Box::new(self.default_kinds_inner(body)),
            },
            _ => t.map_children(&mut |c| self.default_kinds_inner(c)),
        }
    }

    /// Converts a type of kind `expected`, keeping the variables it brings
    /// into scope for the caller to collect.
    #[allow(clippy::too_many_lines)]
    pub fn ty(&mut self, node: &Node, expected: &Kind, free: Free) -> Type {
        let span = self.span(node);
        let children: Vec<&Node> = node.nodes().collect();
        if let Some(path) = self.symbol_route(node, expected) {
            return path;
        }
        let (ty, kind) = match node.kind {
            K::ParenType => return self.ty(children[0], expected, free),
            K::NameType if node.has_token(K::NoneKw) => {
                let kind = self.kinds.resolve(expected);
                if !kind.is_row() && !matches!(kind, Kind::Meta(_)) {
                    self.error(
                        codes::T002,
                        span,
                        format!(
                            "`none` is an empty row, but {} is expected here",
                            with_article(&kind)
                        ),
                    );
                    return Type::Error;
                }
                return written_none(span);
            }
            K::NameType | K::AppType => {
                let (ty, kind) = self.applied(node, &children, free);
                if ty == Type::Error {
                    return ty;
                }
                (ty, kind)
            }
            K::UnitType => (Type::lang(Lang::Unit), Kind::Type),
            K::HoleType => self.hole(span, expected),
            K::TodoType => self.todo_type(span, expected),
            K::TupleType => {
                // a tuple of indices where one is expected or an item is one,
                // of types otherwise
                let wanted = self.kinds.resolve(expected);
                let kinds = match &wanted {
                    Kind::Tuple(kinds) if kinds.len() == children.len() => kinds.clone(),
                    Kind::Meta(_) => children.iter().map(|_| self.kinds.fresh()).collect(),
                    _ => vec![Kind::Type; children.len()],
                };
                let items = children.iter().zip(&kinds);
                let items = items.map(|(c, k)| self.ty(c, k, free)).collect();
                let kinds: Vec<Kind> = kinds.iter().map(|k| self.kinds.resolve(k)).collect();
                let types = kinds
                    .iter()
                    .all(|k| matches!(k, Kind::Type | Kind::Meta(_)));
                let kind = if types && !matches!(wanted, Kind::Tuple(_)) {
                    for k in &kinds {
                        let _ = self.kinds.unify(k, &Kind::Type);
                    }
                    Kind::Type
                } else {
                    Kind::Tuple(kinds)
                };
                (Type::Tuple(items), kind)
            }
            K::ArrowType => (self.arrow(node, &children, free), Kind::Type),
            K::SuspendedType => self.misplaced_suspension(node, expected, free),
            K::ErasedType => self.misplaced_erased(node, expected, free),
            K::NamedParamType => self.misplaced_named_param(node, expected, free),
            K::RecordType => (Type::Record(self.record_type(node, free)), Kind::Type),
            K::RowType => {
                let expected = self.kinds.resolve(expected);
                if expected == Kind::Type && children.is_empty() {
                    (Type::Record(Row::default()), Kind::Type)
                } else {
                    let mut ty = self.row(node, &expected, free);
                    place_braces(&mut ty, node, span.file);
                    (ty, expected)
                }
            }
            // `n + 1` where a number is expected is a sum, not a union of rows
            K::UnionType if matches!(self.kinds.resolve(expected), Kind::Nat | Kind::Int) => {
                self.other_type(node, expected, free)
            }
            K::UnionType => {
                let left = self.ty(children[0], expected, free);
                let right = children
                    .get(1)
                    .map_or(Type::Error, |r| self.ty(r, expected, free));
                let kind = self.kinds.resolve(expected);
                if matches!(kind, Kind::Meta(_)) || kind.is_row() {
                    (Type::Union(Box::new(left), Box::new(right)), kind)
                } else {
                    self.error(
                        codes::T002,
                        span,
                        format!(
                            "`+` joins rows, but {} is expected here",
                            with_article(&kind)
                        ),
                    );
                    return Type::Error;
                }
            }
            K::CaptureType => {
                let base = self.ty(children[0], expected, free);
                let Some(capture) = children.get(1) else {
                    return base;
                };
                let captures = admit_owner(self.capture(capture, free));
                return if matches!(&base, Type::Var(_) | Type::Meta(_) | Type::Skolem(_)) {
                    Type::Bounded {
                        ty: Box::new(base),
                        captures: Box::new(captures),
                    }
                } else {
                    Type::Captured {
                        ty: Box::new(base),
                        captures: Box::new(captures),
                        value: false,
                        elided: Elided::default(),
                    }
                };
            }
            K::ForallType => return self.forall(node, &children, expected, free),
            K::ExistsType => {
                let [contract_node, body_node] = &children[..] else {
                    return Type::Error;
                };
                let Some(binder) = node.child_tokens().find(|t| t.kind == K::Con) else {
                    return Type::Error;
                };
                let binder = binder.text(self.text).to_owned();
                let contract = self.ty(contract_node, &Kind::Module, free);
                let Type::Con { module, name } = &contract else {
                    return Type::Error;
                };
                let Some(def) = self.env.type_def(module, name).cloned() else {
                    return Type::Error;
                };
                let Form::ModuleContract { .. } = def.form else {
                    return Type::Error;
                };
                let witness = self.fresh_module_witness();
                let issued = match self.materialize_existential_witness(&contract, &witness) {
                    Ok(view) => view,
                    Err(message) => {
                        self.error(codes::P010, span, message);
                        return Type::Error;
                    }
                };
                let closed = Scope::default();
                return self.with_lexical_witness(&witness, |this, opened| {
                    let mark = this.opened_modules.len();
                    this.opened_modules.extend(Self::witness_bindings(
                        issued.signature(),
                        issued.view(),
                        &binder,
                    ));
                    let body = this.ty(body_node, &Kind::Type, free);
                    let body = this.resolved_witness_type(&body);
                    this.opened_modules.truncate(mark);
                    Type::Exists {
                        scope: closed,
                        binder: binder.clone(),
                        contract: Box::new(contract.clone()),
                        body: Box::new(super::module_contract::lexical::close_type(
                            &body, opened, &binder, closed,
                        )),
                    }
                });
            }

            K::ConstrainedType => {
                let constraints = self.constraints(children[0], free);
                let body = children
                    .get(1)
                    .map_or(Type::Error, |b| self.ty(b, expected, free));
                return Type::Forall {
                    vars: Vec::new(),
                    constraints,
                    body: Box::new(body),
                };
            }
            _ => self.other_type(node, expected, free),
        };
        if !self.expect_kind(&kind, expected, node) {
            // an ill-kinded type kept in a row would grow that row without end
            return Type::Error;
        }
        self.rows_settled(ty, &kind, node)
    }

    /// `a -> b`, `a ->{r; e} b`. Under unified effects (`#2275`/`#2279`),
    /// empty rows (`a ->{} b`, `a ->{none; none} b`) canonicalize to `a -> b`.
    fn arrow(&mut self, node: &Node, children: &[&Node], free: Free) -> Type {
        let effect_node = children.iter().find(|c| c.kind == K::EffectAnnot).copied();
        let effects = effect_node.and_then(|e| self.arrow_effects(e, free));
        let (param_name, param) = self.parameter(children[0], effects.is_some(), free);
        let result = children.iter().skip(1).find(|c| is_type(c.kind));
        let result = match result {
            Some(r) if effect_node.is_none() && self.spaced_effect_arrow(node, r) => Type::Error,
            Some(r) => self.ty(r, &Kind::Type, free),
            None => Type::Error,
        };
        Type::Fun {
            param_name,
            param: Box::new(param),
            effects,
            stage: super::ty::ArrowStage::Pure,
            result: Box::new(result),
        }
    }

    /// Reports a kind mismatch; false when the kinds differ.
    pub fn expect_kind(&mut self, found: &Kind, expected: &Kind, node: &Node) -> bool {
        let Err((found, expected)) = self.kinds.subkind(found, expected) else {
            return true;
        };
        let text = self.text_of(node);
        if function_for_constructor(&found, &expected) {
            self.error(
                codes::T102,
                self.span(node),
                format!(
                    "`{text}` is a type-level function, which this position cannot take: it takes a type constructor it may match, such as `Option`"
                ),
            );
            return false;
        }
        self.error(
            codes::T002,
            self.span(node),
            format!(
                "`{text}` has kind {found}, but {} is expected here",
                with_article(&expected)
            ),
        );
        false
    }

    fn forall(&mut self, node: &Node, children: &[&Node], expected: &Kind, free: Free) -> Type {
        let mark = self.cx.tyvars.len();
        let mut vars = Vec::new();
        for child in &node.children {
            match child {
                Element::Token(t) if t.kind == K::Ident => {
                    let name = t.text(self.text).to_owned();
                    let kind = self.kinds.fresh();
                    vars.push(Binder::new(name.clone(), kind.clone()));
                    self.cx.tyvars.push(TyVar {
                        ty: Type::Var(name.clone()),
                        name,
                        kind,
                    });
                }
                Element::Node(param) if param.kind == K::TypeParam => {
                    let Some(t) = param.child_tokens().find(|t| t.kind == K::Ident) else {
                        continue;
                    };
                    let name = t.text(self.text).to_owned();
                    let kind = match param.nodes().next() {
                        Some(k) => self.kind(k),
                        None => self.kinds.fresh(),
                    };
                    let ownership = node_ownership(param);
                    vars.push(Binder::with_ownership(
                        name.clone(),
                        kind.clone(),
                        ownership,
                    ));
                    self.cx.tyvars.push(TyVar {
                        ty: Type::Var(name.clone()),
                        name,
                        kind,
                    });
                }
                _ => {}
            }
        }
        let body = children
            .iter()
            .rfind(|n| n.kind != K::TypeParam)
            .map_or(Type::Error, |b| self.ty(b, expected, free));
        // implicit variables met inside stay in scope for the signature
        let implicit: Vec<TyVar> = self.cx.tyvars.drain(mark + vars.len()..).collect();
        self.cx.tyvars.truncate(mark);
        self.cx.tyvars.extend(implicit);
        let ty = match body {
            Type::Forall {
                vars: inner,
                constraints,
                body,
            } if inner.is_empty() => Type::Forall {
                vars,
                constraints,
                body,
            },
            body => Type::Forall {
                vars,
                constraints: Vec::new(),
                body: Box::new(body),
            },
        };
        if *expected == Kind::Constraint {
            quantified_head::flat_quantified(ty)
        } else {
            ty
        }
    }
}

include!("convert_names.rs");

/// Whether a kind mismatch is a function where a constructor is needed.
fn function_for_constructor(found: &Kind, expected: &Kind) -> bool {
    match (found, expected) {
        (Kind::Fun(..), Kind::Arrow(..)) => true,
        (Kind::Arrow(a, b) | Kind::Fun(a, b), Kind::Arrow(c, d) | Kind::Fun(c, d)) => {
            function_for_constructor(c, a) || function_for_constructor(b, d)
        }
        _ => false,
    }
}
