//! `kind` declarations. A kind is declared with its parameters, and each
//! member is a type-level constructor whose fields are kinds: `Leaf` of
//! `kind Tree k = Leaf k | Fork (Tree k) (Tree k)` has the kind
//! `k -> Tree k` for each `k`. The fields of a recursive kind use it only in
//! strictly positive positions ([`super::positivity`]).

use std::mem;

use super::positivity::Declared;
use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::convert::is_type;
use crate::types::env::{Form, TypeDef};
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};

impl Checker<'_> {
    /// Declares every kind of the module, then the members of each: a field
    /// may name any kind of the module, the one it belongs to included.
    pub(in crate::types) fn declare_kinds(&mut self, decls: &[&Node]) {
        let module = self.env.module.clone();
        let mut heads = Vec::new();
        for decl in decls.iter().copied().filter(|d| d.kind == K::KindDecl) {
            let Some(name) = self.con_token(decl) else {
                continue;
            };
            let params = self.kind_params(decl);
            let members = decl
                .nodes()
                .filter(|n| n.kind == K::Variant)
                .filter_map(|v| self.con_token(v))
                .collect();
            self.define_kind_name(
                &name,
                Kind::Named {
                    module: module.clone(),
                    name: name.clone(),
                },
                Form::Kind {
                    params: params.iter().map(|p| (p.clone(), true)).collect(),
                    members,
                    member: None,
                },
            );
            heads.push((decl, name, params));
        }
        let mut declared = Vec::new();
        for (decl, name, params) in heads {
            // `Tree k`: the kind each member builds
            let head = if lang::is(Lang::RowKeys, &module, &name) {
                Kind::List(Box::new(Kind::Symbol))
            } else {
                Kind::Named {
                    module: module.clone(),
                    name: name.clone(),
                }
            };
            let result = params.iter().fold(head, |head, p| {
                Kind::App(Box::new(head), Box::new(Kind::Var(p.clone())))
            });
            let outer = mem::replace(&mut self.kind_vars, params.clone());
            let mut fields = Vec::new();
            for variant in decl.nodes().filter(|n| n.kind == K::Variant) {
                let Some(member) = self.con_token(variant) else {
                    continue;
                };
                let own: Vec<Kind> = variant
                    .nodes()
                    .filter(|field| is_type(field.kind))
                    .map(|field| {
                        let kind = self.kind(field);
                        fields.push((self.span(field), kind.clone()));
                        kind
                    })
                    .collect();
                let kind = Kind::arrows(own.into_iter(), result.clone());
                if member == name {
                    if let Some(TypeDef {
                        form: Form::Kind { member, .. },
                        ..
                    }) = self.env.type_def_mut(&name)
                    {
                        *member = Some(kind);
                    }
                } else {
                    self.define_kind_name(&member, kind, Form::KindMember);
                }
            }
            self.kind_vars = outer;
            declared.push(Declared {
                name,
                params,
                fields,
            });
        }
        self.positivity(&declared);
    }

    fn define_kind_name(&mut self, name: &str, kind: Kind, form: Form) {
        self.env.define_type(
            name,
            TypeDef {
                kind,
                form,
                variance: Vec::new(),
                native: None,
                waits: Vec::new(),
            },
        );
        self.env.declare(Namespace::Type, name);
    }

    /// The parameters of a `kind`: names, each standing for any kind.
    fn kind_params(&mut self, decl: &Node) -> Vec<String> {
        let params: Vec<&Node> = decl.nodes().filter(|n| n.kind == K::TypeParam).collect();
        params
            .into_iter()
            .filter_map(|param| {
                let name = param
                    .child_tokens()
                    .find(|t| t.kind == K::Ident)?
                    .text(self.text)
                    .to_owned();
                if param.nodes().next().is_some() {
                    self.error(
                        codes::T002,
                        self.span(param),
                        format!(
                            "the parameter `{name}` of a kind stands for any kind: write it without an annotation"
                        ),
                    );
                }
                Some(name)
            })
            .collect()
    }
}
