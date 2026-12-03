//! Type-level functions and kind signatures. A `type let` is declared with
//! the module's types, a kind signature gives the kind of the declaration
//! of its module that has its name, and the body of a `type let` is checked
//! for the phase of its names: type-level names and the parameters it binds,
//! never a term. Applicative bodies are kind-checked and stored for reduction.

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
use crate::syntax::patterns::binders;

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
            let signed = self.kind(kind_node);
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

    /// Checks the names of every `type let` body: type-level names, and the
    /// lowercase parameters and locals the body binds.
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
        for decl in decls.iter().filter(|d| d.kind == K::TypeLetDecl) {
            let before = self.diagnostics.len();
            // Names are phase checked even in expression forms without a reducer.
            let mut scope = Vec::new();
            for child in decl.nodes() {
                if child.kind == K::Params {
                    for param in child.nodes() {
                        self.index_pattern(param, &mut scope);
                    }
                } else {
                    self.index_names(child, &mut scope, &terms);
                }
            }
            if before == self.diagnostics.len() && !cyclic.contains(&decl.range()) {
                self.compile_type_function(decl);
            }
        }
        for decl in decls.iter().filter(|d| d.kind == K::TypeLetDecl) {
            if let Some(name) = self.con_token(decl)
                && let Some(def) = self.env.type_def_mut(&name)
            {
                def.kind = self.kinds.zonk(&def.kind, true);
            }
        }
    }

    /// The names of an index expression, with `scope` the lowercase names
    /// bound around it.
    fn index_names(&mut self, node: &Node, scope: &mut Vec<String>, terms: &[String]) {
        let mark = scope.len();
        match node.kind {
            K::NameType => self.index_name(node, scope, terms),
            K::FunType => {
                for child in node.nodes() {
                    if child.kind == K::TypeBlock {
                        self.index_names(child, scope, terms);
                    } else {
                        self.index_pattern(child, scope);
                    }
                }
            }
            K::TypeArm => {
                let mut parts = node.nodes();
                if let Some(pattern) = parts.next() {
                    self.index_pattern(pattern, scope);
                }
                for body in parts {
                    self.index_names(body, scope, terms);
                }
            }
            K::TypeBlock => {
                // a local `let` scopes over the items after it
                for item in node.nodes() {
                    if item.kind != K::TypeLet {
                        self.index_names(item, scope, terms);
                        continue;
                    }
                    let mut parts = item.nodes();
                    let binder = parts.next();
                    let local = scope.len();
                    for part in parts {
                        if part.kind == K::Params {
                            for param in part.nodes() {
                                self.index_pattern(param, scope);
                            }
                        } else {
                            self.index_names(part, scope, terms);
                        }
                    }
                    scope.truncate(local);
                    if let Some(binder) = binder {
                        self.index_pattern(binder, scope);
                    }
                }
            }
            K::ForallType => {
                scope.extend(
                    node.child_tokens()
                        .filter(|t| t.kind == K::Ident)
                        .map(|t| t.text(self.text).to_owned()),
                );
                for child in node.nodes() {
                    self.index_names(child, scope, terms);
                }
            }
            _ => {
                for child in node.nodes() {
                    self.index_names(child, scope, terms);
                }
            }
        }
        scope.truncate(mark);
    }

    /// A pattern of a type-level `match`, `fun` or `let`: its constructors
    /// are type-level names, and its variables join `scope`.
    fn index_pattern(&mut self, pattern: &Node, scope: &mut Vec<String>) {
        let mut names = Vec::new();
        binders(pattern, &mut names);
        self.index_constructors(pattern);
        scope.extend(names.into_iter().map(|t| t.text(self.text).to_owned()));
    }

    fn index_constructors(&mut self, pattern: &Node) {
        if pattern.kind == K::ConPat {
            self.index_name(pattern, &[], &[]);
        }
        for child in pattern.nodes() {
            self.index_constructors(child);
        }
    }

    /// One name of an index expression: a bound lowercase name, or a
    /// type-level name in scope; a term there is an error of its phase.
    fn index_name(&mut self, node: &Node, scope: &[String], terms: &[String]) {
        let tokens: Vec<_> = node
            .child_tokens()
            .filter(|t| matches!(t.kind, K::Con | K::Ident | K::Dot))
            .collect();
        let path: Vec<&str> = tokens
            .iter()
            .filter(|t| t.kind != K::Dot)
            .map(|t| t.text(self.text))
            .collect();
        let Some((&name, qualifier)) = path.split_last() else {
            return;
        };
        let span = self.span(node);
        let lowercase = tokens.last().is_some_and(|t| t.kind == K::Ident);
        if lowercase && qualifier.is_empty() {
            if scope.iter().any(|s| s == name) {
                return;
            }
            if terms.iter().any(|t| t == name)
                || !matches!(self.env.find(Namespace::Value, name), Found::Missing)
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
            return;
        }
        if qualifier.is_empty()
            && matches!(self.env.find(Namespace::Type, name), Found::Missing)
            && !matches!(self.env.find(Namespace::Constructor, name), Found::Missing)
        {
            self.error(
                codes::T095,
                span,
                format!(
                    "`{name}` is a constructor of a term type: a type-level expression builds indices of a `kind` and types"
                ),
            );
            return;
        }
        let _ = self.find_type(node, &qualifier.join("."), name);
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

#[cfg(test)]
#[path = "type_let_tests.rs"]
mod tests;
