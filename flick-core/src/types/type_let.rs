//! Type-level functions and kind signatures. A `type let` is declared with
//! the module's types, a kind signature gives the kind of the declaration
//! of its module that has its name, and the body of a `type let` is checked
//! against that kind ([`index`]): type-level names and the parameters it
//! binds, never a term. Applicative bodies are stored for reduction.

use std::collections::HashMap;
use std::mem;

use super::Checker;
use super::env::{Form, Found, TypeDef};
use super::kinds::Kind;
use super::ty::Type;
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::Namespace;
use crate::resolve::{ItemKind, declarations, module_syntax};
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use index::Elab;

#[derive(Default)]
pub(super) struct State {
    /// Declaration bodies keep references to functions declared later.
    pub(super) elaborating: bool,
    /// Row-domain obligations that may close during inference.
    pub(super) pending: Vec<(Type, Span)>,
}

/// The index expressions of types, which only a reduction turns into a type.
pub(super) fn is_index_expression(kind: K) -> bool {
    matches!(
        kind,
        K::FunType | K::IfType | K::MatchType | K::LitType | K::ListType | K::BinaryType
    )
}

/// After weak-head reduction a row function is neutral until its argument
/// closes. Its result tells the solver nothing about its inputs.
pub(super) fn neutral_row_equality(a: &Type, b: &Type) -> Option<bool> {
    let neutral = |ty: &Type| {
        matches!(ty, Type::App { .. })
            && super::row_functions::is_row_function(ty.application_head())
    };
    (neutral(a) || neutral(b)).then(|| a == b)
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
            let signed = self.kind_scheme(kind_node);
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

    /// Checks every `type let` body against the kind of its declaration;
    /// what stays open of a binding without a signature is an error, or
    /// `Type` after one: an interface holds no open kind.
    pub(super) fn check_type_lets(&mut self, decls: &[&Node]) {
        let Some(root) = self.root else {
            return;
        };
        if !decls.iter().any(|d| d.kind == K::TypeLetDecl) {
            return;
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
            let params = decl
                .nodes()
                .filter(|n| n.kind == K::Params)
                .flat_map(Node::nodes);
            for param in params {
                let from = match self.kinds.resolve(&kind) {
                    Kind::Arrow(from, to) => {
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
                self.index_irrefutable(param, &from, &mut cx);
            }
            if let Some(body) = decl.nodes().find(|n| n.kind == K::TypeBlock) {
                self.index(body, &kind, &mut cx);
            }
            self.settle_indices(&mut cx);
            // one with a signature, or one that needs one, was reported with the signatures
            let inferred = !decl.has_token(K::RecKw)
                && !self.exposes_type(&name)
                && !decls.iter().any(|d| {
                    d.kind == K::KindSignature && self.con_token(d).as_deref() == Some(&name)
                });
            let clean = self.diagnostics.len() == before && !cx.broken;
            if clean
                && !cx.symbolic
                && !cyclic.contains(&decl.range())
                && cx
                    .list_elements
                    .iter()
                    .all(|element| self.kinds.resolve(element) == Kind::Symbol)
            {
                self.compile_type_function(decl);
            }
            checked.push((name, inferred && clean, decl));
        }
        for (name, open_is_error, decl) in checked {
            let Some(kind) = self.env.type_def(&module, &name).map(|d| d.kind.clone()) else {
                continue;
            };
            if open_is_error && self.kinds.resolve_deep(&kind).has_meta() {
                self.error(
                    codes::T094,
                    self.signature_name_span(decl),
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
    /// needed is reported, anything else was reported by the parser.
    pub(super) fn other_type(&mut self, node: &Node) -> Type {
        if is_index_expression(node.kind) {
            let text = self.text_of(node);
            self.unreduced(node, &format!("`{text}`"));
        }
        Type::Error
    }

    /// Prefer the underlying reduction error when comparing computed types.
    pub(super) fn index_mismatch(&self, left: &Type, right: &Type) -> Option<String> {
        [left, right]
            .into_iter()
            .filter(|ty| self.is_type_computation(ty))
            .find_map(|ty| self.checked_index_head(ty).err())
    }

    pub(super) fn check_pending_indices(&mut self) {
        let mut errors = Vec::new();
        for (ty, span) in mem::take(&mut self.indices.pending) {
            if let Err(message) = self.checked_index_head(&ty)
                && !errors
                    .iter()
                    .any(|(at, text)| *at == span && text == &message)
            {
                errors.push((span, message));
            }
        }
        for (span, message) in errors {
            if !self
                .diagnostics
                .iter()
                .any(|d| d.code == codes::T096 && d.span == Some(span) && d.message == message)
            {
                self.error(codes::T096, span, message);
            }
        }
    }

    /// The error for a type-level computation where a type is needed.
    pub(super) fn unreduced(&mut self, node: &Node, what: &str) {
        self.error(
            codes::T096,
            self.span(node),
            format!("{what} uses a type-level expression that cannot be reduced here"),
        );
    }
}

/// The arrows of a kind: how many parameters it takes.
fn arity(kind: &Kind) -> usize {
    match kind {
        Kind::Arrow(_, result) => 1 + arity(result),
        _ => 0,
    }
}

mod closure;
mod coverage;
mod index;
mod kind_decl;
mod operators;
mod patterns;
mod positivity;

#[cfg(test)]
#[path = "type_let_tests.rs"]
mod tests;
