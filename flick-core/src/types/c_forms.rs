//! `@c` attribute validation (`@c "struct"`, `@c "pointer"`, `@c from "lib" "free"`, `@c none`)
//! and `.iface` tag extraction on targets supporting native C FFI.

use std::mem;

use super::Checker;
use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::syntax::attr::attr_parts;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal::string_value;
use crate::types::env::{Abi, Form};
use crate::types::lang::Lang;
use crate::types::ty::Type;

impl Checker<'_> {
    pub(super) fn check_c_attribute(&mut self, node: &Node, name_end: u32, next: Option<&Node>) {
        let Some(parsed) = parse_c_attr(node, name_end, self.text) else {
            self.error(
                codes::S014,
                self.span(node),
                "`@c` takes `\"struct\"`, `\"pointer\"`, `none`, or `from \"<library>\" \"<finalizer>\"`"
                    .to_owned(),
            );
            return;
        };
        let next_kind = next.map(|n| n.kind);
        if parsed == ["none"] {
            if !matches!(next_kind, Some(K::TypeDecl | K::ServiceDecl)) {
                self.error(
                    codes::S014,
                    self.span(node),
                    "`@c none` belongs before the declaration of a type or a service".to_owned(),
                );
            }
            return;
        }
        if next_kind != Some(K::TypeDecl) {
            self.error(
                codes::S014,
                self.span(node),
                "`@c` belongs before the declaration of a `type`".to_owned(),
            );
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "validates @c struct, pointer, finalizer, and none forms on type declarations"
    )]
    pub(super) fn check_c_forms(&mut self, decls: &[&Node]) {
        let mut pending: Vec<&Node> = Vec::new();
        for &decl in decls {
            if decl.kind == K::Attribute {
                pending.push(decl);
                continue;
            }
            let attrs = mem::take(&mut pending);
            if decl.kind != K::TypeDecl {
                continue;
            }
            let c_attrs: Vec<(&Node, Vec<String>)> = attrs
                .into_iter()
                .filter_map(|at| {
                    let parts = attr_parts(at, self.text)?;
                    if parts.namespaced || parts.name != "c" {
                        return None;
                    }
                    Some((at, parse_c_attr(at, parts.name_end, self.text)?))
                })
                .collect();
            if c_attrs.is_empty() {
                continue;
            }
            if c_attrs.len() > 1 {
                self.error(
                    codes::S014,
                    self.span(c_attrs[1].0),
                    "duplicate `@c` attribute on the same `type` declaration".to_owned(),
                );
                continue;
            }
            let (at, ref form) = c_attrs[0];
            let Some(name_tok) = decl.child_tokens().find(|t| t.kind == K::Con) else {
                continue;
            };
            let name = name_tok.text(self.text);
            let Some(def) = self.env.type_def(&self.env.module, name).cloned() else {
                continue;
            };
            let layout_arity = layout_param_count(&def.kind);
            match form.first().map(String::as_str) {
                Some("struct") => {
                    if layout_arity > 0 {
                        self.error(
                            codes::S014,
                            self.span(at),
                            format!("`@c \"struct\"` type `{name}` cannot have type parameters"),
                        );
                        continue;
                    }
                    let valid_adt = match &def.form {
                        Form::Adt {
                            constructors,
                            abi: Abi::Tagged | Abi::Unboxed,
                        } if constructors.len() == 1 => {
                            let ctor = &constructors[0];
                            let entity = self.env.entity(Namespace::Constructor, ctor);
                            let field_count = self
                                .env
                                .value(&entity)
                                .map_or(0, |s| self.params_of(peel_forall(s)).len());
                            field_count >= 1
                        }
                        _ => false,
                    };
                    if !valid_adt {
                        self.error(
                            codes::S014,
                            self.span(at),
                            format!(
                                "`@c \"struct\"` requires `{name}` to be a single-constructor product `type` with at least one field"
                            ),
                        );
                    } else if let Form::Adt { constructors, .. } = &def.form
                        && let Some(ctor) = constructors.first()
                    {
                        self.check_c_struct_decl_abi(name, ctor, self.span(decl));
                    }
                }
                Some("pointer") => {
                    if layout_arity > 0 {
                        self.error(
                            codes::S014,
                            self.span(at),
                            format!("`@c \"pointer\"` type `{name}` cannot have type parameters"),
                        );
                        continue;
                    }
                    let valid_ptr = match &def.form {
                        Form::Nominal { literals, .. } => literals.is_empty(),
                        Form::Adt {
                            constructors,
                            abi: Abi::Unboxed,
                        } if constructors.len() == 1 => {
                            let entity = self.env.entity(Namespace::Constructor, &constructors[0]);
                            self.env.value(&entity).is_some_and(|s| {
                                let params = self.params_of(peel_forall(s));
                                params.len() == 1
                                    && (params[0].is_lang(Lang::UInt64)
                                        || params[0].is_lang(Lang::Int64))
                            })
                        }
                        _ => false,
                    };
                    if !valid_ptr {
                        self.error(
                            codes::S014,
                            self.span(at),
                            format!(
                                "`@c \"pointer\"` requires `{name}` to be an opaque `type` or `unboxed type {name} = {name} UInt64`"
                            ),
                        );
                    }
                }
                Some("from") => {
                    let is_opaque = layout_arity == 0
                        && matches!(&def.form, Form::Nominal { literals, .. } if literals.is_empty());
                    if !is_opaque {
                        self.error(
                            codes::S014,
                            self.span(at),
                            format!(
                                "`@c from` finalizer requires `{name}` to be a non-parameterized opaque `type`"
                            ),
                        );
                    }
                }
                _ => {}
            }
        }
    }

    /// The types and services of this module carrying a `@c` form, for `.iface` tags.
    pub(super) fn c_forms(&self) -> Vec<(String, Vec<String>)> {
        if self
            .options
            .foreign_backend
            .type_form_attribute("c")
            .is_none()
        {
            return Vec::new();
        }
        let decls: Vec<&Node> = self.root.into_iter().flat_map(Node::nodes).collect();
        c_forms_in(&decls, self.text)
    }
}

fn peel_forall(mut ty: &Type) -> &Type {
    while let Type::Forall { body, .. } = ty {
        ty = body;
    }
    ty
}

fn parse_c_attr(node: &Node, name_end: u32, text: &str) -> Option<Vec<String>> {
    let tokens: Vec<(K, &str)> = node
        .child_tokens()
        .filter(|t| t.start >= name_end)
        .map(|t| (t.kind, t.text(text)))
        .collect();
    match tokens.as_slice() {
        [(K::Ident, "none")] => Some(vec!["none".to_owned()]),
        [(K::String, raw)] => {
            let val = string_value(raw);
            matches!(val.as_str(), "struct" | "pointer").then_some(vec![val])
        }
        [
            (K::Ident, "from" | "import"),
            (K::String, lib),
            (K::String, sym),
        ] => {
            let lib_val = string_value(lib);
            let sym_val = string_value(sym);
            (!lib_val.is_empty() && !sym_val.is_empty()).then_some(vec![
                "from".to_owned(),
                lib_val,
                sym_val,
            ])
        }
        _ => None,
    }
}

pub(super) fn c_forms_in(decls: &[&Node], text: &str) -> Vec<(String, Vec<String>)> {
    let mut out = Vec::new();
    let mut pending: Option<Vec<String>> = None;
    for &decl in decls {
        if decl.kind == K::Attribute {
            if let Some(parts) = attr_parts(decl, text)
                && !parts.namespaced
                && parts.name == "c"
                && let Some(parsed) = parse_c_attr(decl, parts.name_end, text)
            {
                pending = Some(parsed);
            }
            continue;
        }
        let form = pending.take();
        if let Some(form) = form
            && matches!(decl.kind, K::TypeDecl | K::ServiceDecl)
            && let Some(name) = decl.child_tokens().find(|t| t.kind == K::Con)
        {
            out.push((name.text(text).to_owned(), form));
        }
    }
    out
}

pub(in crate::types) fn layout_param_count(mut kind: &super::kinds::Kind) -> usize {
    let mut count = 0;
    while let super::kinds::Kind::Arrow(param, rest) | super::kinds::Kind::Fun(param, rest) = kind {
        if is_value_layout_kind(param) {
            count += 1;
        }
        kind = rest;
    }
    count
}

fn is_value_layout_kind(kind: &super::kinds::Kind) -> bool {
    use super::kinds::Kind;
    use super::lang::{self, Lang};
    match kind {
        Kind::Type | Kind::Module | Kind::Var(_) | Kind::Meta(_) => true,
        Kind::App(head, _) => is_value_layout_kind(head),
        Kind::Named { module, name } => ![Lang::RowKeys, Lang::RowFieldType, Lang::RowTruth]
            .iter()
            .any(|role| lang::is(*role, module, name)),
        Kind::Row(inner) => is_value_layout_kind(inner),
        Kind::Arrow(_, result) | Kind::Fun(_, result) => is_value_layout_kind(result),
        Kind::ServiceRow
        | Kind::ErrorRow
        | Kind::CaptureRow
        | Kind::Symbol
        | Kind::Region
        | Kind::Constraint
        | Kind::Service
        | Kind::Nat
        | Kind::Int
        | Kind::Char
        | Kind::List(_)
        | Kind::Tuple(_) => false,
    }
}
