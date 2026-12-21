//! The contracts that `@capability` attributes declare for a type whose
//! representation typing cannot see: a type without a body, or a native type.
//! A native type's covering body, which the targets outside its `@native`
//! condition run, must derive each claim; the built-in modules alone may
//! claim without a `@reviewed` fingerprint.

use std::mem;

use super::contract::arity;
use super::{CLASSES, Verdict, Walk, capability_code, class_name, kind_supports_capability};
use crate::diagnostics::{Diagnostic, codes};
use crate::source::{FileId, Span};
use crate::syntax::capability_attr::{self, Claim};
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::classes::Dict;
use crate::types::env::{CapabilityContract, Form, TypeDef};
use crate::types::kinds::Kind;
use crate::types::lang::Lang;
use crate::types::ty::Type;

fn param_kind(kind: &Kind, index: usize) -> Option<&Kind> {
    let mut cur = kind;
    for _ in 0..index {
        let Kind::Arrow(_, rest) = cur else {
            return None;
        };
        cur = rest;
    }
    match cur {
        Kind::Arrow(param, _) => Some(param),
        _ => None,
    }
}

/// Each declaration of `decls` with the attributes written right before it.
fn stacks<'n>(decls: impl IntoIterator<Item = &'n Node>) -> Vec<(Vec<&'n Node>, &'n Node)> {
    let mut out = Vec::new();
    let mut attrs = Vec::new();
    for decl in decls {
        if decl.kind == K::Attribute {
            attrs.push(decl);
        } else {
            out.push((mem::take(&mut attrs), decl));
        }
    }
    out
}

fn class_of(source: &str) -> Option<Lang> {
    CLASSES
        .into_iter()
        .find(|&class| class_name(class) == source)
}

/// R016 for each type of a module outside the built-in modules that claims
/// a capability without `@reviewed`: no one vouches for the representation
/// that the claim is about.
pub(in crate::types) fn unreviewed_claims(
    tree: &Node,
    text: &str,
    file: FileId,
) -> Vec<Diagnostic> {
    stacks(tree.nodes())
        .into_iter()
        .filter(|(attrs, _)| {
            !attrs
                .iter()
                .any(|a| capability_attr::is(a, text, capability_attr::REVIEWED))
        })
        .filter_map(|(attrs, _)| {
            let claim = attrs
                .iter()
                .find(|a| capability_attr::is(a, text, capability_attr::TAG))?;
            let (start, end) = claim.range();
            Some(Diagnostic::error(
                codes::R016,
                "a `@capability` claim outside the built-in modules needs `@reviewed \"<package>@<version> sha256:<digest>\"`: the compiler cannot see the representation it vouches for",
                Span::new(file, start, end),
            ))
        })
        .collect()
}

impl Checker<'_> {
    /// Reads the `@capability` claims of the types of `decls` into their
    /// definitions, then checks each claim of a native type against its
    /// covering body.
    pub(in crate::types) fn declare_capabilities(&mut self, decls: &[&Node]) {
        let mut represented = Vec::new();
        for (attrs, decl) in stacks(decls.iter().copied()) {
            let claims: Vec<(&Node, Claim)> = (attrs.iter())
                .filter_map(|&a| Some((a, capability_attr::read(a, self.text)?.ok()?)))
                .collect();
            if claims.is_empty() {
                let reviewed = attrs
                    .iter()
                    .find(|a| capability_attr::is(a, self.text, capability_attr::REVIEWED));
                if let Some(&attr) = reviewed {
                    self.error(
                        codes::S014,
                        self.span(attr),
                        "`@reviewed` vouches for the `@capability` claims of its type: write it with them",
                    );
                }
                continue;
            }
            // a misplaced claim is reported by the parser
            if decl.kind != K::TypeDecl {
                continue;
            }
            let Some(name) = decl.child_tokens().find(|t| t.kind == K::Con) else {
                continue;
            };
            let name = name.text(self.text).to_owned();
            let params: Vec<&str> = (decl.nodes())
                .filter(|n| n.kind == K::TypeParam)
                .filter_map(|p| p.child_tokens().find(|t| t.kind == K::Ident))
                .map(|t| t.text(self.text))
                .collect();
            let def_kind = self
                .env
                .type_def(&self.env.module, &name)
                .map(|d| d.kind.clone());
            let mut contracts: Vec<(CapabilityContract, &Node)> = Vec::new();
            for (attr, claim) in claims {
                let Some(class) = class_of(claim.class) else {
                    continue;
                };
                if contracts.iter().any(|(c, _)| c.class == class.name()) {
                    let message = format!("`{name}` claims `{}` twice", claim.class);
                    self.error(codes::S014, self.span(attr), message);
                    continue;
                }
                let mut when = Vec::new();
                for (param, needed) in claim.when {
                    if let (Some(index), Some(need)) =
                        (params.iter().position(|p| *p == param), class_of(needed))
                    {
                        if let Some(kind) = def_kind.as_ref().and_then(|k| param_kind(k, index))
                            && !kind_supports_capability(kind)
                        {
                            let message = format!(
                                "`{param}` has kind {kind}, which cannot carry a storage capability"
                            );
                            self.error(codes::S014, self.span(attr), message);
                            continue;
                        }
                        when.push((index, need.name().to_owned()));
                    } else {
                        let message = format!("`{param}` is not a parameter of `{name}`");
                        self.error(codes::S014, self.span(attr), message);
                    }
                }
                let contract = CapabilityContract {
                    class: class.name().to_owned(),
                    when,
                };
                contracts.push((contract, attr));
            }
            let module = self.env.module.clone();
            let Some(def) = self.env.type_def_mut(&name) else {
                continue;
            };
            def.capabilities = contracts.iter().map(|(c, _)| c.clone()).collect();
            if def.native.is_some() && matches!(def.form, Form::Adt { .. } | Form::Alias { .. }) {
                represented.push((module, name, contracts));
            }
        }
        // every claim of the module is read: a covering body may use another
        for (module, name, contracts) in represented {
            let Some(def) = self.env.type_def(&module, &name).cloned() else {
                continue;
            };
            for (contract, attr) in contracts {
                let Some(why) = self.covering_body_lacks((&module, &name), &def, &contract) else {
                    continue;
                };
                let class = Lang::from_name(&contract.class).unwrap_or(Lang::Send);
                let message = format!(
                    "`{name}` claims `{}`, which its covering body does not have: {why}",
                    class_name(class)
                );
                self.error(capability_code(class), self.span(attr), message);
            }
        }
    }

    /// Why the covering body of the native type `module.name` does not have
    /// the class of `contract` when its arguments have what it lists, if so.
    fn covering_body_lacks(
        &self,
        (module, name): (&str, &str),
        def: &TypeDef,
        contract: &CapabilityContract,
    ) -> Option<String> {
        let class = Lang::from_name(&contract.class)?;
        let params: Vec<Type> = (0..arity(&def.kind))
            .map(|i| Type::Var(format!("${i}")))
            .collect();
        let applied = params.iter().fold(Type::con(module, name), |head, param| {
            Type::app(head, param.clone())
        });
        let givens: Vec<(Type, Dict)> = (contract.when.iter())
            .filter_map(|(index, need)| {
                let c = Type::app(
                    Type::lang(Lang::from_name(need)?),
                    params.get(*index)?.clone(),
                );
                let shown = self.show_exact(&c);
                Some((c, Dict::Given(shown)))
            })
            .collect();
        let mut walk = Walk::new(class);
        walk.covering = Some((module.to_owned(), name.to_owned()));
        match self.capability(&applied, &givens, &mut walk, 0) {
            Verdict::Fails(why) => Some(why),
            Verdict::Holds | Verdict::Stuck => None,
        }
    }
}
