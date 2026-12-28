//! Type-level declarations of a module: kinds of its types, services and
//! classes (inferred together, so declarations may refer to each other in any
//! order), alias bodies, and the types of constructors, service operations
//! and class methods.

use std::collections::HashMap;
use std::mem;

use super::Checker;
use super::class_members::method_names;
use super::convert::{Free, TyVar, is_type, node_ownership};
use super::env::{Abi, Form, Fundep, ModuleNominalKind, ModuleRequirement, TypeDef};
use super::gadt::scheme::{Variant, quantify};
use super::kinds::Kind;
use super::services::{OpClass, Operation};
use super::tags;
use super::ty::{Binder, Type};
use crate::api_diff;
use crate::diagnostics::{Diagnostic, codes};
use crate::iface::{Entity, Namespace};
use crate::resolve;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// A declaration whose body is converted after every name is known.
struct Pending<'n> {
    node: &'n Node,
    name: String,
    params: Vec<Binder>,
}

impl Checker<'_> {
    pub fn declare_types(&mut self, decls: &[&Node]) {
        self.declare_kinds(decls);
        let mut pending = Vec::new();
        for decl in decls {
            if let Some(p) = self.skeleton(decl) {
                pending.push(p);
            }
        }
        self.declare_type_lets(decls);
        self.kind_signatures(decls);
        // `@stores`: foreign or native code puts functions in its values (hidden storage)
        for name in tags::marked(decls, self.text, "stores", K::Con) {
            if let Some(def) = self.env.type_def_mut(&name) {
                if def.native.is_some() {
                    def.stores = true;
                } else if let Form::Nominal { hidden, .. } = &mut def.form {
                    *hidden = true;
                }
            }
        }
        let mut bodies = self.convert_bodies(&pending);
        // Generated implementation aliases must be complete before checking
        // alias cycles or expanding a constructor's scheme. Their headers,
        // like the service headers, were available during body conversion.
        self.finish_services(&pending, &mut bodies);
        // before a constructor's scheme expands an alias it names
        self.break_alias_cycles(&pending);
        for (p, body) in pending.iter().zip(bodies) {
            self.finish(p, body);
        }
        self.declare_capabilities(decls);
        self.finish_module_contracts(&pending);
        // Aliases are converted before contract bodies so a contract may use
        // an alias declared later. Validate `Module Sig` again once the local
        // contract's members are known.
        for p in pending.iter().filter(|p| p.node.kind == K::TypeDecl) {
            let Some(TypeDef {
                form: Form::Alias { body, .. },
                ..
            }) = self.env.type_def(&self.env.module, &p.name)
            else {
                continue;
            };
            let body = body.clone();
            let mut contracts = Vec::new();
            body.visit(&mut |ty| {
                let (head, args) = ty.spine();
                if matches!(head, Type::Con { module, name } if module == "Prelude" && name == "Module")
                    && let [Type::Con { module, name }] = &args[..]
                    && module == &self.env.module
                {
                    contracts.push(*name);
                }
            });
            for contract in contracts {
                let abstract_names: Vec<String> = self
                    .env
                    .type_def(&self.env.module, &contract)
                    .and_then(|def| match &def.form {
                        Form::ModuleContract { requirements } => Some(requirements),
                        _ => None,
                    })
                    .into_iter()
                    .flatten()
                    .filter_map(|r| match r {
                        ModuleRequirement::Nominal {
                            name,
                            identity: None,
                            ..
                        } => Some(name.clone()),
                        _ => None,
                    })
                    .collect();
                for name in abstract_names {
                    self.error(
                        codes::T063,
                        self.span(p.node),
                        format!("`Module {contract}` cannot carry abstract class or service `{name}`; use a manifest identity in the contract"),
                    );
                }
            }
        }
        for p in pending.iter().filter(|p| p.node.kind == K::ErrorDecl) {
            if let Some(variant) = p.node.nodes().find(|n| n.kind == K::Variant) {
                self.check_error_payload(&p.name, self.span(variant));
            }
        }
        for p in &pending {
            self.check_abi(p.node, &p.name);
        }
        let types: Vec<(&Node, &str)> = pending.iter().map(|p| (p.node, &*p.name)).collect();
        self.check_unboxed_cycles(&types);
        for p in pending.iter().filter(|p| p.node.kind == K::TypeDecl) {
            self.check_opaque_decl_ownership(&p.name, &p.params, p.node);
        }
        // after the types: a constructor's parameter takes its kind from the
        // type's body, and a type that applies a `type let` reduces when compared
        let type_lets = self.check_type_lets(decls);
        self.reduce_declared_types();
        #[cfg(not(target_arch = "wasm32"))]
        self.populate_waits();
        self.close_type_lets(type_lets);
    }

    /// Registers the name and kind of a declaration before any body is read.
    #[allow(clippy::too_many_lines)]
    fn skeleton<'n>(&mut self, decl: &'n Node) -> Option<Pending<'n>> {
        let result = match decl.kind {
            K::TypeDecl | K::ErrorDecl => Kind::Type,
            K::ModuleTypeDecl => Kind::Module,
            K::ServiceDecl => Kind::Service,
            K::ClassDecl => Kind::Constraint,
            _ => return None,
        };
        let name = self.con_token(decl)?;
        if decl.kind == K::ServiceDecl
            && (decl.nodes().filter(|n| n.kind == K::Members))
                .flat_map(Node::nodes)
                .any(|m| m.kind == K::Signature && m.has_token(K::ControlKw))
        {
            self.control_effects.insert(name.clone());
        }
        let params: Vec<Binder> = decl
            .nodes()
            .filter(|n| n.kind == K::TypeParam)
            .filter_map(|param| {
                let name = param.child_tokens().find(|t| t.kind == K::Ident)?;
                let kind = match param.nodes().next() {
                    Some(k) => self.kind(k),
                    None => self.kinds.fresh(),
                };
                Some(Binder::with_ownership(
                    name.text(self.text).to_owned(),
                    kind,
                    node_ownership(param),
                ))
            })
            .collect();
        let variants: Vec<String> = decl
            .nodes()
            .filter(|n| n.kind == K::Variant)
            .filter_map(|v| self.con_token(v))
            .collect();
        let has_body = decl.nodes().any(|n| is_type(n.kind));
        let (form, result) = match decl.kind {
            K::TypeDecl if !variants.is_empty() => (
                Form::Adt {
                    constructors: variants,
                    abi: Abi::Tagged,
                },
                result,
            ),
            K::TypeDecl if has_body => (
                Form::Alias {
                    params: params.iter().map(|p| p.name.clone()).collect(),
                    body: Type::Error,
                    opaque: decl.has_token(K::OpaqueKw),
                },
                self.kinds.fresh(),
            ),
            K::TypeDecl => (Form::NOMINAL, result),
            K::ModuleTypeDecl => (
                Form::ModuleContract {
                    requirements: Vec::new(),
                },
                result,
            ),
            K::ErrorDecl => (Form::Error, result),
            K::ServiceDecl => (
                Form::Service {
                    params: params.iter().map(|p| p.name.clone()).collect(),
                    operations: Vec::new(),
                    effect: decl.has_token(K::EffectKw),
                },
                result,
            ),
            _ => (
                Form::Class {
                    params: params.iter().map(|p| p.name.clone()).collect(),
                    param_ownership: super::classes::ownership::normalize_param_ownership(
                        params.iter().map(|p| p.ownership).collect(),
                    ),
                    supers: Vec::new(),
                    fundeps: Vec::new(),
                    methods: Vec::new(),
                    defaults: Vec::new(),
                    default_sigs: Vec::new(),
                    derive: false,
                },
                result,
            ),
        };
        let kind = Kind::arrows(params.iter().map(|p| p.kind.clone()), result);
        self.env.define_type(
            &name,
            TypeDef {
                native: super::ffi::type_native_condition(decl, self.text),
                ownership: node_ownership(decl),
                ..TypeDef::of(kind, form)
            },
        );
        if decl.kind == K::ServiceDecl {
            self.implementation_header(&name, &params);
        }
        self.env.declare(Namespace::Type, &name);
        Some(Pending {
            node: decl,
            name,
            params,
        })
    }

    /// A real service's generated alias header, not an empty record. Its
    /// named head lets earlier declarations refer to the completed record.
    fn implementation_header(&mut self, service: &str, params: &[Binder]) {
        self.env.define_type(
            &format!("{service}.Impl"),
            TypeDef {
                kind: Kind::arrows(params.iter().map(|p| p.kind.clone()), Kind::Type),
                form: Form::Alias {
                    params: params.iter().map(|p| p.name.clone()).collect(),
                    body: Type::Error,
                    opaque: false,
                },
                variance: Vec::new(),
                native: None,
                stores: false,
                waits: Vec::new(),
                ownership: super::ty::Ownership::Unrestricted,
                capabilities: Vec::new(),
            },
        );
    }

    fn with_params<T>(&mut self, params: &[Binder], f: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.cx.tyvars.len();
        self.cx.tyvars.extend(params.iter().map(|p| TyVar {
            name: p.name.clone(),
            ty: Type::Var(p.name.clone()),
            kind: p.kind.clone(),
        }));
        let out = f(self);
        self.cx.tyvars.truncate(mark);
        out
    }

    fn finish_services(&mut self, pending: &[Pending], bodies: &mut [Body]) {
        for (p, body) in pending.iter().zip(bodies) {
            if p.node.kind == K::ServiceDecl {
                self.finish(p, mem::replace(body, Body::None));
            }
        }
    }

    /// Converts what a declaration defines with its parameters in scope.
    fn body(&mut self, p: &Pending) -> Body {
        let decl = p.node;
        match decl.kind {
            K::ModuleTypeDecl => {
                if let Some(signature) = decl.nodes().find(|n| n.kind != K::Members) {
                    match self.static_module_signature(signature) {
                        super::ModuleSignature::Structure { requirements } => {
                            Body::ModuleContract(requirements)
                        }
                        signature @ super::ModuleSignature::Parameterized { .. } => {
                            Body::ModuleSignature(signature)
                        }
                    }
                } else {
                    Body::ModuleContract(self.module_contract(decl))
                }
            }
            K::TypeDecl => {
                let variants: Vec<&Node> = decl.nodes().filter(|n| n.kind == K::Variant).collect();
                if !variants.is_empty() {
                    return Body::Variants(
                        variants.iter().filter_map(|v| self.variant(v)).collect(),
                    );
                }
                let Some(body) = decl.nodes().find(|n| is_type(n.kind)) else {
                    return Body::None;
                };
                let Some(TypeDef { kind, .. }) = self.env.type_def(&self.env.module, &p.name)
                else {
                    return Body::None;
                };
                let mut result = kind.clone();
                for _ in &p.params {
                    result = match self.kinds.resolve(&result) {
                        Kind::Arrow(_, r) => *r,
                        other => other,
                    };
                }
                let converted = self.ty(body, &result, Free::Reject);
                if decl.has_token(K::OpaqueKw) && self.kinds.resolve(&result).is_row() {
                    self.error(
                        codes::T002,
                        self.span(decl),
                        format!(
                            "`{}` cannot be opaque: a set is its row, which a signature that names it must show",
                            p.name
                        ),
                    );
                }
                if let Some(TypeDef {
                    form: Form::Alias { body, .. },
                    ..
                }) = self.env.type_def_mut(&p.name)
                {
                    *body = converted;
                }
                Body::None
            }
            K::ErrorDecl => {
                let payload = decl
                    .nodes()
                    .find(|n| n.kind == K::Variant)
                    .map_or_default(|v| self.payload(v));
                Body::Variants(vec![Variant {
                    name: p.name.clone(),
                    payload,
                    constraints: Vec::new(),
                    indexed: None,
                }])
            }
            K::ServiceDecl => Body::Members(self.operations(decl)),
            K::ClassDecl => {
                let mut supers = Vec::new();
                for context in decl.nodes().filter(|n| n.kind == K::Context) {
                    for c in context.nodes() {
                        supers.extend(self.constraints(c, Free::Reject));
                    }
                }
                let fundeps = decl
                    .nodes()
                    .filter(|n| n.kind == K::Fundep)
                    .filter_map(|f| self.fundep(f, &p.params))
                    .collect();
                let head = Type::apps(
                    Type::con(&self.env.module, &p.name),
                    p.params.iter().map(|b| Type::Var(b.name.clone())),
                );
                let (members, defaults) = self.class_members(decl, head);
                Body::Class(supers, fundeps, members, defaults)
            }
            _ => Body::None,
        }
    }

    /// Fixes the kinds and stores what the declaration defines.
    #[allow(clippy::too_many_lines)]
    fn finish(&mut self, p: &Pending, body: Body) {
        let params: Vec<Binder> = p
            .params
            .iter()
            .map(|b| {
                Binder::with_ownership(b.name.clone(), self.kinds.zonk(&b.kind, true), b.ownership)
            })
            .collect();
        let module = self.env.module.clone();
        // Body conversion has finished for every declaration. Resolve the
        // kinds of binders retained inside aliases too, not only the alias's
        // outer kind; an unused forall binder defaults just as in a signature.
        let alias_body = self
            .env
            .type_def(&module, &p.name)
            .and_then(|definition| match &definition.form {
                Form::Alias { body, .. } => Some(body.clone()),
                _ => None,
            })
            .map(|body| self.default_kinds(&body));
        let Some(def) = self.env.type_def_mut(&p.name) else {
            return;
        };
        def.kind = self.kinds.zonk(&def.kind, true);
        if let (Some(completed), Form::Alias { body, .. }) = (alias_body, &mut def.form) {
            *body = completed;
        }
        let quantify = |body: Type| quantify(&params, body);
        match body {
            Body::None => {}
            Body::ModuleContract(requirements) => {
                def.form = Form::ModuleContract { requirements };
            }
            Body::ModuleSignature(signature) => {
                def.form = Form::ModuleSignature {
                    signature: Box::new(signature),
                };
            }
            Body::Variants(variants) => {
                let error = p.node.kind == K::ErrorDecl;
                self.constructor_schemes(&p.name, error, &params, variants);
            }
            Body::Class(supers, fundeps, members, signed) => {
                let supers: Vec<Type> = supers.iter().map(|s| self.default_kinds(s)).collect();
                let (methods, defaults) = method_names(p.node, self.text, &members);
                if let Some(def) = self.env.type_def_mut(&p.name) {
                    def.form = Form::Class {
                        params: params.iter().map(|b| b.name.clone()).collect(),
                        param_ownership: super::classes::ownership::normalize_param_ownership(
                            params.iter().map(|b| b.ownership).collect(),
                        ),
                        supers,
                        fundeps,
                        methods,
                        defaults,
                        default_sigs: Vec::new(),
                        derive: self.derived.iter().any(|d| d.class == p.name),
                    };
                }
                self.class_schemes(&p.name, members, signed, &quantify);
            }
            Body::Members(members) => {
                let operations = members
                    .into_iter()
                    .map(|(name, ty, class)| Operation {
                        name,
                        ty: self.default_kinds(&quantify(ty)),
                        class,
                    })
                    .collect();
                if let Some(TypeDef {
                    form:
                        Form::Service {
                            operations: ops, ..
                        },
                    ..
                }) = self.env.type_def_mut(&p.name)
                {
                    *ops = operations;
                }
                let implementation = self
                    .env
                    .type_def(&module, &p.name)
                    .and_then(super::services::impl_def);
                if let Some(implementation) = implementation {
                    self.env
                        .define_type(&format!("{}.Impl", p.name), implementation);
                }
            }
        }
    }
}

include!("decls_contracts.rs");
include!("decls_contract_proofs.rs");
include!("decls_order.rs");
include!("decls_signatures.rs");

enum Body {
    ModuleSignature(super::ModuleSignature),
    None,
    ModuleContract(Vec<ModuleRequirement>),
    Variants(Vec<Variant>),
    Members(Vec<(String, Type, OpClass)>),
    /// Superclasses, functional dependencies, methods and default
    /// signatures.
    Class(
        Vec<Type>,
        Vec<Fundep>,
        Vec<(String, Type)>,
        Vec<(String, Type)>,
    ),
}

include!("decls_nominal_snapshots.rs");
