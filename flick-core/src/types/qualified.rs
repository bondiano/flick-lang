//! What a top-level or qualified name refers to: `M.name` of a module, an
//! operation of a service, a companion of a type.

use super::Checker;
use super::gadt::scheme::dicts;
use super::ty::{Row, Type};
use super::typing::{Constructor, Ref, range};
use crate::diagnostics::codes;
use crate::diagnostics::suggest::closest_all;
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::types::Elem;
use crate::types::lang::{self, Lang};

impl Checker<'_> {
    fn opened_value(&mut self, qualifier: &str, name: &str, span: Span) -> Option<Type> {
        let opened = self
            .opened_modules
            .iter()
            .rev()
            .find(|opened| opened.alias == qualifier)
            .cloned()?;
        let Some((_, scheme)) = opened.values.iter().find(|(member, _)| member == name) else {
            self.error(
                codes::T001,
                span,
                format!("opened module `{qualifier}` has no value `{name}`"),
            );
            return Some(Type::Error);
        };
        self.record_name(
            span,
            Ref::PackedField {
                binder: opened.alias,
                field: name.to_owned(),
            },
        );
        Some(self.instantiate(scheme, span))
    }

    /// Records what a top-level name refers to; `ty` is its type at the use,
    /// with its instantiation `type_args`.
    pub(super) fn record_entity_args(
        &mut self,
        entity: &Entity,
        ty: &mut Type,
        type_args: Vec<(super::kinds::Kind, Type)>,
        span: Span,
    ) {
        let parent = self.env.parent(entity);
        let at = range(span);
        let r = match (entity.namespace, parent) {
            (Namespace::Constructor, Some((module, ty_name))) => {
                self.note_constructor(&module, &entity.name, span);
                self.record_con_use(at, entity.clone(), type_args);
                let arity = self.arrow_stages(ty).len();
                let rep = self.env.constructor_rep(&module, &ty_name, &entity.name);
                let dicts = self.env.value(entity).map_or(0, dicts);
                Ref::Constructor(Constructor {
                    module,
                    ty: ty_name,
                    name: entity.name.clone(),
                    arity,
                    rep,
                    dicts,
                    fields: Vec::new(),
                    type_args: Vec::new(),
                })
            }
            (Namespace::Value, Some(_)) => {
                self.record_type_args(at, type_args);
                Ref::Method {
                    module: entity.module.clone(),
                    name: entity.name.clone(),
                }
            }
            _ => {
                #[cfg(not(target_arch = "wasm32"))]
                let type_args = match self.env.value(entity) {
                    Some(scheme) if !self.skip_ir_types => self.with_hidden_args(scheme, type_args),
                    _ => type_args,
                };
                self.record_type_args(at, type_args);
                self.record_pure_impl_ref(entity, at, ty);
                Ref::Value {
                    module: entity.module.clone(),
                    name: entity.name.clone(),
                }
            }
        };
        if lang::is(Lang::RecordLabel, &entity.module, &entity.name) {
            self.record_label(span, ty.clone());
        }
        if lang::is(Lang::WireCodec, &entity.module, &entity.name) {
            self.typing.pending_wire.push((at, span));
        }
        self.record_name(span, r);
    }

    /// `Module.name`, `Module.Con`, or `Service.operation`.
    pub(super) fn qualified(
        &mut self,
        qualifier: &str,
        namespace: Namespace,
        name: &str,
        span: Span,
    ) -> Type {
        if namespace == Namespace::Value
            && let Some(member) = self.class_member(qualifier, name, span)
        {
            return member;
        }
        if let Some(ty) = self.opened_value(qualifier, name, span) {
            return ty;
        }
        if self.env.private_builtin(qualifier) {
            self.error(
                codes::R017,
                span,
                format!("module `{qualifier}` is private to its package; import its public facade instead"),
            );
            return Type::Error;
        }
        // generated code names a companion by its type, a module of the
        // type's name notwithstanding: `Path.schema` of a type `Path`
        if span.start >= self.generated
            && let Some(ty) = self.companion_of(qualifier, name, span)
        {
            return ty;
        }
        // a service in scope with this operation wins over a module of its name
        let operation = match self.env.find_type(qualifier) {
            super::env::Found::Entity(e) => self.env.type_def(&e.module, &e.name).is_some_and(
                |d| matches!(&d.form, super::env::Form::Service { operations, .. } if operations.iter().any(|o| o.name == name)),
            ),
            _ => false,
        };
        // `M.S`: a service of the module named as a value, which has no constructor `S`
        let no_constructor = namespace == Namespace::Constructor
            && self
                .env
                .qualified_module(qualifier)
                .and_then(|(_, i)| i)
                .is_some_and(|i| i.find(namespace, name).is_none());
        if no_constructor {
            let path = format!("{qualifier}.{name}");
            if let super::env::Found::Entity(e) = self.env.find_type(&path)
                && let Some(tag) = self.service_tag(&path, span)
            {
                self.record_name(span, Ref::ServiceTag(format!("{}.{}", e.module, e.name)));
                return tag;
            }
            if let super::env::Found::Entity(_) = self.env.find_type(&path) {
                self.error(
                    codes::T001,
                    span,
                    format!("`{path}` is a type, not a constructor or a service"),
                );
                return Type::Error;
            }
        }
        if !operation && let Some((_, interface)) = self.env.qualified_module(qualifier) {
            // a name the module does not export is reported by name resolution
            let entity = interface
                .and_then(|i| i.find(namespace, name))
                .map(|e| e.entity.clone());
            if entity.is_none() && interface.is_some() && !self.env.is_import(qualifier) {
                // `Order.schema`: a companion of a type named as a module
                if let Some(ty) = self.companion_of(qualifier, name, span) {
                    return ty;
                }
                if let Some(value) = name.strip_suffix("$server") {
                    self.not_a_server_fn(&format!("{qualifier}.{value}"), span);
                    return Type::Error;
                }
                self.error_guess(
                    codes::T001,
                    span,
                    format!("`{qualifier}` does not export `{name}`"),
                    |this| {
                        let Some((_, Some(interface))) = this.env.qualified_module(qualifier)
                        else {
                            return Vec::new();
                        };
                        let exports = interface
                            .exports
                            .iter()
                            .filter(|e| e.entity.namespace == namespace);
                        qualified_guess(qualifier, name, exports.map(|e| e.entity.name.as_str()))
                    },
                );
                return Type::Error;
            }
            let scheme = entity.as_ref().and_then(|e| self.env.value(e).cloned());
            let (mut ty, type_args) = scheme.map_or((Type::Error, Vec::new()), |s| {
                let live = self.live_scheme(&s);
                self.instantiate_args(&live, span)
            });
            match entity {
                Some(entity) => {
                    #[cfg(feature = "ide")]
                    self.record_method_dispatch(qualifier, &entity, span);
                    self.record_entity_args(&entity, &mut ty, type_args, span);
                }
                // reported by name resolution, or taken on trust
                None => self.cx.trusted = true,
            }
            return ty;
        }
        // `Email.parse`: a companion of a type
        if let Some(ty) = self.companion_of(qualifier, name, span) {
            return ty;
        }
        self.service_member(qualifier, name, span)
    }

    /// A class's explicit dictionary constructor or its qualified await method.
    fn class_member(&mut self, qualifier: &str, name: &str, span: Span) -> Option<Type> {
        if name == "dictionary" {
            return self.dictionary_constructor(qualifier, span);
        }
        let method = lang::item(Lang::AwaitMethod);
        if name != method.name {
            return None;
        }
        let super::env::Found::Entity(owner) = self.env.find_type(qualifier) else {
            return None;
        };
        if !lang::is(Lang::Awaitable, &owner.module, &owner.name) {
            return None;
        }
        let entity = method.entity();
        let scheme = self.env.value(&entity)?.clone();
        let live = self.live_scheme(&scheme);
        let (mut ty, type_args) = self.instantiate_args(&live, span);
        self.record_entity_args(&entity, &mut ty, type_args, span);
        Some(ty)
    }

    #[cfg(feature = "ide")]
    fn record_method_dispatch(&mut self, qualifier: &str, entity: &Entity, span: Span) {
        self.typing.method_dispatch.remove(&range(span));
        if entity.namespace != Namespace::Value || self.env.parent(entity).is_none() {
            return;
        }
        let super::env::Found::Entity(owner) = self.env.find_type(qualifier) else {
            return;
        };
        let Some(def) = self.env.type_def(&owner.module, &owner.name) else {
            return;
        };
        let names = match &def.form {
            super::env::Form::Class { .. } => vec!["dictionary".to_owned()],
            super::env::Form::Service { operations, .. } => {
                operations.iter().map(|op| op.name.clone()).collect()
            }
            _ => return,
        };
        self.typing.method_dispatch.insert(range(span), names);
    }

    /// `C.dictionary` turns an explicitly supplied record of methods and
    /// superclass dictionaries into the dictionary value of class `C`.
    fn dictionary_constructor(&mut self, qualifier: &str, span: Span) -> Option<Type> {
        let super::env::Found::Entity(entity) = self.env.find_type(qualifier) else {
            return None;
        };
        if lang::is(Lang::AllFields, &entity.module, &entity.name) {
            self.error(
                codes::C012,
                span,
                format!(
                    "`{}` is a row primitive: only the compiler can supply its field dictionaries",
                    entity.name
                ),
            );
            return Some(Type::Error);
        }
        let def = self.env.type_def(&entity.module, &entity.name)?.clone();
        let super::env::Form::Class {
            params,
            supers,
            methods,
            ..
        } = def.form
        else {
            return None;
        };
        let mut kind = def.kind;
        let mut args = Vec::new();
        for _ in &params {
            let super::Kind::Arrow(param, result) = kind else {
                return None;
            };
            args.push(self.store.fresh_of(&param));
            kind = *result;
        }
        let subst: Vec<(String, Type)> = params.into_iter().zip(args.iter().cloned()).collect();
        let mut fields = Vec::new();
        let mut runtime_slots = Vec::new();
        for (index, superclass) in supers.iter().enumerate() {
            let slot = super::classes::super_slot(&supers, index);
            let head = superclass.substitute(&subst);
            let field_ty = match head {
                Type::Forall {
                    vars,
                    constraints,
                    body,
                } => Type::Forall {
                    vars,
                    constraints,
                    body: Box::new(super::module_contract::dictionary_type(&body)?),
                },
                other => super::module_contract::dictionary_type(&other)?,
            };
            fields.push((Elem::named(&slot), field_ty));
            runtime_slots.push((slot.clone(), format!("${slot}")));
        }
        for method in methods {
            let method_entity = Entity {
                module: entity.module.clone(),
                namespace: Namespace::Value,
                name: method.clone(),
            };
            let scheme = self.env.value(&method_entity)?.clone();
            let method_type = match scheme {
                Type::Forall {
                    vars,
                    constraints,
                    body,
                } => {
                    let vars: Vec<_> = vars
                        .into_iter()
                        .filter(|v| !subst.iter().any(|(name, _)| *name == v.name))
                        .collect();
                    let constraints: Vec<_> = constraints.into_iter().skip(1).collect();
                    if vars.is_empty() && constraints.is_empty() {
                        *body
                    } else {
                        Type::Forall {
                            vars,
                            constraints,
                            body,
                        }
                    }
                }
                ty => ty,
            };
            fields.push((Elem::Named(method), method_type.substitute(&subst)));
        }
        self.typing
            .dictionary_constructors
            .insert(range(span), runtime_slots);
        let class = Type::apps(Type::con(&entity.module, &entity.name), args);
        Some(Type::pure_fun(
            Type::Record(Row::closed(fields)),
            super::module_contract::dictionary_type(&class)?,
        ))
    }

    /// `T.member`, the companion `T$member` of the type `T` in scope.
    fn companion_of(&mut self, qualifier: &str, name: &str, span: Span) -> Option<Type> {
        let super::env::Found::Entity(e) = self.env.find_type(qualifier) else {
            return None;
        };
        if let Some(constructor) = self.prove_member(&e, name, span) {
            return Some(constructor);
        }
        let entity = Entity {
            module: e.module.clone(),
            namespace: Namespace::Value,
            name: super::companion_name(&e.name, name),
        };
        self.check_below(&entity);
        let scheme = self.env.value(&entity).cloned()?;
        let live = self.live_scheme(&scheme);
        let (mut ty, type_args) = self.instantiate_args(&live, span);
        self.record_entity_args(&entity, &mut ty, type_args, span);
        Some(ty)
    }

    /// `Service.operation`, or the error for a qualifier that names nothing.
    fn service_member(&mut self, qualifier: &str, name: &str, span: Span) -> Type {
        let service = match self.env.find_type(qualifier) {
            super::env::Found::Entity(e) => self
                .env
                .type_def(&e.module, &e.name)
                .cloned()
                .map(|d| (e.module, e.name, d)),
            super::env::Found::Unknown => {
                if self.env.hides(qualifier) {
                    self.error(codes::T001, span, unknown_module(qualifier));
                }
                return Type::Error;
            }
            super::env::Found::Missing => None,
        };
        match service.map(|(module, service, d)| (module, service, d.form)) {
            Some((
                module,
                service,
                super::env::Form::Service {
                    params, operations, ..
                },
            )) => {
                if let Some(op) = operations.iter().find(|o| o.name == name) {
                    let ty = self.operation_type(&module, &service, params.len(), &op.ty, span);
                    let stages = self.arrow_stages(&ty);
                    self.record_name(
                        span,
                        Ref::Operation {
                            service: format!("{module}.{service}"),
                            name: name.to_owned(),
                            stages,
                        },
                    );
                    ty
                } else {
                    self.error_guess(
                        codes::T001,
                        span,
                        format!("service `{qualifier}` has no operation `{name}`"),
                        |_| {
                            qualified_guess(
                                qualifier,
                                name,
                                operations.iter().map(|o| o.name.as_str()),
                            )
                        },
                    );
                    Type::Error
                }
            }
            // the witness a plugin's code names for a type without one
            Some(_) if name == "schema" => {
                self.error(
                    codes::D001,
                    span,
                    format!(
                        "`{qualifier}` derives no Schema: add `deriving Schema` to its declaration"
                    ),
                );
                Type::Error
            }
            // a module of a package it does not see, not the type of its name
            Some(_) if self.env.hides(qualifier) => {
                self.error(codes::T001, span, unknown_module(qualifier));
                Type::Error
            }
            Some(_) => {
                self.error(
                    codes::T001,
                    span,
                    format!("`{qualifier}` is a type, not a module or a service"),
                );
                Type::Error
            }
            None => {
                self.error_guess(codes::T001, span, unknown_module(qualifier), |this| {
                    closest_all(qualifier, this.env.qualifier_names())
                        .map(|g| format!("{g}.{name}"))
                        .collect()
                });
                Type::Error
            }
        }
    }
}

/// What `T001` says of a qualifier that names no module a module sees.
pub(crate) fn unknown_module(qualifier: &str) -> String {
    format!("unknown module `{qualifier}`")
}

/// The qualifier of a message [`unknown_module`] wrote: the loader tells a
/// module of a package from one that exists nowhere by it.
pub(crate) fn unknown_module_named(message: &str) -> Option<&str> {
    message.strip_prefix("unknown module `")?.strip_suffix('`')
}

/// `qualifier.candidate` for the candidate closest to a misspelt `name`.
fn qualified_guess<'a>(
    qualifier: &str,
    name: &str,
    candidates: impl Iterator<Item = &'a str>,
) -> Vec<String> {
    closest_all(name, candidates)
        .map(|g| format!("{qualifier}.{g}"))
        .collect()
}
