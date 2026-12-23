//! Static module signatures and their dependency-preserving operations.

use crate::types::Elem;
use std::mem;
use std::sync::Arc;

use super::{
    Form, Kind, ModuleNominalKind, ModuleRequirement as R, ModuleSignature, Rename, Type, TypeDef,
    show_type,
};
use crate::api_diff::{canonical_type, canonical_type_in};
use crate::iface::{Certificate, Decl, Entity, Export, Interface, Namespace, support};

fn rename_module_reference(module: &str, from: &str, to: &str) -> Option<String> {
    if module == from {
        Some(to.into())
    } else {
        module
            .strip_prefix(from)
            .filter(|suffix| suffix.starts_with('.'))
            .map(|suffix| format!("{to}{suffix}"))
    }
}

fn replace_types(ty: &Type, replacements: &[(Type, Type)]) -> Type {
    if let Some((_, new)) = replacements.iter().find(|(old, _)| old == ty) {
        return new.clone();
    }
    map_module_children(ty, &mut |ty| replace_types(ty, replacements))
}

fn display_type(ty: &Type) -> String {
    fn scoped(ty: &Type) -> Type {
        if let Type::Con { module, name } = ty
            && let Some(alias) = module.strip_prefix("$display:")
        {
            return Type::con("", &format!("{alias}.{name}"));
        }
        ty.map_children(&mut scoped)
    }
    show_type(&scoped(ty))
}

/// Module substitution changes service/error identities and their derived
/// set keys together. Record field labels are source names and stay fixed.
fn map_kind_types(kind: &Kind, f: &mut dyn FnMut(&Type) -> Type) -> Kind {
    match kind {
        Kind::Named { module, name } => match f(&Type::con(module, name)) {
            Type::Con { module, name } => Kind::Named {
                module: module.to_string(),
                name: name.to_string(),
            },
            _ => kind.clone(),
        },
        Kind::Row(inner) => Kind::Row(Box::new(map_kind_types(inner, f))),
        Kind::Arrow(input, output) => {
            Kind::arrow(map_kind_types(input, f), map_kind_types(output, f))
        }
        _ => kind.clone(),
    }
}

fn map_module_children(ty: &Type, f: &mut dyn FnMut(&Type) -> Type) -> Type {
    let mut mapped = ty.map_children(f);
    if let Type::Forall { vars, .. } = &mut mapped {
        for var in vars {
            var.kind = map_kind_types(&var.kind, f);
        }
    }
    if let (Type::Row(before), Type::Row(after)) = (ty, &mut mapped) {
        for ((old_key, old), (key, new)) in before.entries.iter().zip(&mut after.entries) {
            if let (
                Type::Con { module, name },
                Type::Con {
                    module: actual,
                    name: member,
                },
            ) = (old.spine().0, new.spine().0)
                && *old_key == format!("{module}.{name}")
            {
                *key = Elem::Named(format!("{actual}.{member}"));
            } else if matches!(
                old_key,
                Elem::Service(_) | Elem::Error(_) | Elem::Capture(_) | Elem::Provided(_)
            ) {
                *key = relabel_contract_elem(old_key, new);
            }
        }
        after.sort();
        after.entries.dedup();
    }
    mapped
}

pub(in crate::types) fn map_definition_types(
    definition: &mut TypeDef,
    f: &mut dyn FnMut(&Type) -> Type,
) {
    definition.kind = map_kind_types(&definition.kind, f);
    match &mut definition.form {
        Form::Alias { body, .. } => *body = f(body),
        Form::TypeLet {
            body: Some(body), ..
        } => Arc::make_mut(body).rename(&mut Rename {
            ty: &mut |t| *t = f(t),
            name: &mut |_, _| {},
        }),
        Form::Class {
            supers,
            default_sigs,
            ..
        } => {
            for ty in supers
                .iter_mut()
                .chain(default_sigs.iter_mut().map(|(_, ty)| ty))
            {
                *ty = f(ty);
            }
        }
        Form::Service { operations, .. } => {
            for operation in operations {
                operation.ty = f(&operation.ty);
            }
        }
        Form::ModuleContract { requirements } => {
            let mut signature = ModuleSignature::Structure {
                requirements: mem::take(requirements),
            };
            signature.map_types(f);
            let ModuleSignature::Structure {
                requirements: mapped,
            } = signature
            else {
                unreachable!()
            };
            *requirements = mapped;
        }
        Form::ModuleSignature { signature } => signature.map_types(f),
        _ => {}
    }
}

fn map_interface_types(interface: &mut Interface, f: &mut dyn FnMut(&Type) -> Type) {
    for export in &mut interface.exports {
        if let Some(ty) = &mut export.scheme {
            *ty = f(ty);
        }
        if let Some(definition) = &mut export.definition {
            map_definition_types(definition, f);
        }
    }
    for support in &mut interface.support_types {
        map_definition_types(&mut support.definition, f);
    }
    if let Some(signature) = &mut interface.parameterized {
        signature.map_types(f);
    }
    for child in interface.modules.values_mut() {
        map_interface_types(child, f);
    }
}

fn map_requirement_types(requirement: &mut R, f: &mut dyn FnMut(&Type) -> Type) {
    match requirement {
        R::Type {
            params, manifest, ..
        } => {
            for param in params {
                param.kind = map_kind_types(&param.kind, f);
            }
            if let Some(ty) = manifest {
                *ty = f(ty);
            }
        }
        R::Value { ty, .. } => *ty = f(ty),
        R::Kind {
            identity,
            definition,
            ..
        } => {
            if let Some(entity) = identity
                && let Type::Con { module, name } = f(&Type::con(&entity.module, &entity.name))
            {
                entity.module = module.to_string();
                entity.name = name.to_string();
            }
            map_definition_types(definition, f);
        }
        R::Dictionary { head, .. } | R::Proof { head, .. } => *head = f(head),
        R::Module { signature, .. } => signature.map_types(f),
        R::Nominal {
            identity,
            definition,
            methods,
            ..
        } => {
            if let Some(entity) = identity
                && let Type::Con { module, name } = f(&Type::con(&entity.module, &entity.name))
            {
                entity.module = module.to_string();
                entity.name = name.to_string();
            }
            for (_, ty) in methods {
                *ty = f(ty);
            }
            if let Some(definition) = definition {
                map_definition_types(definition, f);
            }
        }
    }
}

/// Equality checking may use transparent definitions in a known argument;
/// its abstraction-preserving parameter projection stays unchanged.
pub(crate) fn normalize_module_interface(interface: &mut Interface, witness: &Interface) {
    map_interface_types(interface, &mut |ty| {
        super::module_contract::expand_actual(ty, witness, 32)
    });
}

fn inferred_type_parameters(definition: &TypeDef) -> Vec<super::ty::Binder> {
    let names = match &definition.form {
        Form::Alias { params, .. } | Form::TypeLet { params, .. } => params.as_slice(),
        _ => &[],
    };
    let mut parameters = Vec::new();
    let mut kind = &definition.kind;
    while let Kind::Arrow(parameter, result) = kind {
        let index = parameters.len();
        parameters.push(super::ty::Binder::new(
            names
                .get(index)
                .cloned()
                .unwrap_or_else(|| format!("a{index}")),
            (**parameter).clone(),
        ));
        kind = result;
    }
    parameters
}

/// Local declarations bind fresh result members. Services and errors use
/// different labels while these identities are represented by bound variables.
fn generalize_local_type(ty: &Type, module: &str, names: &[(String, bool)]) -> Type {
    let binding = |name: &str| {
        names
            .iter()
            .find(|(known, _)| known == name || name.strip_suffix("$Dict") == Some(known))
    };
    if let Type::Con {
        module: owner,
        name,
    } = ty
        && owner == module
        && binding(name).is_some()
    {
        return Type::Var(name.to_string());
    }
    let mut mapped = map_module_children(ty, &mut |ty| generalize_local_type(ty, module, names));
    if let (Type::Row(before), Type::Row(after)) = (ty, &mut mapped) {
        for ((old_key, old), (key, new)) in before.entries.iter().zip(&mut after.entries) {
            if let (
                Type::Con {
                    module: owner,
                    name,
                },
                Type::Var(variable),
            ) = (old.spine().0, new.spine().0)
                && owner == module
                && *old_key == format!("{owner}.{name}")
                && let Some((_, service)) = binding(variable)
            {
                *key = if *service {
                    super::ty::service_label(new)
                } else {
                    super::ty::error_label(new)
                }
                .expect("a bound row atom");
            }
        }
        after.sort();
    }
    mapped
}

fn exported_methods(interface: &Interface, class: &Entity) -> Vec<(String, Type)> {
    interface
        .exports
        .iter()
        .filter(|method| {
            method.parent.as_deref() == Some(&class.name)
                && method.entity.module == class.module
                && method.decl == Decl::Method
        })
        .filter_map(|method| Some((method.entity.name.clone(), method.scheme.clone()?)))
        .collect()
}

fn exported_class_method(interface: &Interface, method: &Export) -> bool {
    method.decl == Decl::Method
        && interface.exports.iter().any(|class| {
            class.decl == Decl::Class
                && class.entity.module == method.entity.module
                && method.parent.as_deref() == Some(&class.entity.name)
        })
}

impl ModuleSignature {
    pub(crate) fn normalize_in(&mut self, witness: &Interface) {
        self.map_types(&mut |ty| super::module_contract::expand_actual(ty, witness, 32));
    }

    /// A broken body must not leak inference variables to another checker,
    /// but its declared inputs still constrain applications and cache keys.
    pub(crate) fn inputs_only(&self) -> Self {
        match self {
            Self::Parameterized {
                group_size,
                binder,
                parameter,
                result,
            } => Self::Parameterized {
                group_size: *group_size,
                binder: binder.clone(),
                parameter: parameter.clone(),
                result: Box::new(result.inputs_only()),
            },
            Self::Structure { .. } => Self::Structure {
                requirements: Vec::new(),
            },
        }
    }
    pub(crate) fn definition(&self) -> TypeDef {
        TypeDef::of(
            Kind::Module,
            match self {
                Self::Structure { requirements } => Form::ModuleContract {
                    requirements: requirements.clone(),
                },
                Self::Parameterized { .. } => Form::ModuleSignature {
                    signature: Box::new(self.clone()),
                },
            },
        )
    }
    pub fn from_interface(interface: &Interface) -> Self {
        if let Some(signature) = &interface.parameterized {
            return signature.clone();
        }

        let mut requirements = Vec::new();
        for export in &interface.exports {
            match export.entity.namespace {
                Namespace::Value => {
                    if exported_class_method(interface, export) {
                        continue;
                    }
                    if let Some(ty) = &export.scheme {
                        requirements.push(R::Value {
                            name: export.entity.name.clone(),
                            ty: ty.clone(),
                        });
                    }
                }
                Namespace::Type => {
                    if let Some(definition) = &export.definition {
                        match &definition.form {
                            Form::Class { .. } | Form::Service { .. } => {
                                requirements.push(R::Nominal {
                                    name: export.entity.name.clone(),
                                    category: if matches!(definition.form, Form::Class { .. }) {
                                        ModuleNominalKind::Class
                                    } else {
                                        ModuleNominalKind::Service
                                    },
                                    identity: (export.entity.module != interface.module)
                                        .then(|| export.entity.clone()),
                                    definition: Some(Box::new(definition.clone())),
                                    methods: exported_methods(interface, &export.entity),
                                });
                            }
                            Form::ModuleContract { .. } | Form::ModuleSignature { .. } => {}
                            Form::Kind { .. } | Form::KindMember => requirements.push(R::Kind {
                                name: export.entity.name.clone(),
                                identity: (export.entity.module != interface.module)
                                    .then(|| export.entity.clone()),
                                definition: Box::new(definition.clone()),
                            }),
                            form => {
                                let params = inferred_type_parameters(definition);
                                let manifest = if let Form::Alias { body, .. } = form {
                                    Some(body.clone())
                                } else if export.entity.module != interface.module {
                                    Some(Type::apps(
                                        Type::con(&export.entity.module, &export.entity.name),
                                        params.iter().map(|p| Type::Var(p.name.clone())),
                                    ))
                                } else {
                                    None
                                };
                                requirements.push(R::Type {
                                    name: export.entity.name.clone(),
                                    params,
                                    manifest,
                                    ownership: definition.ownership,
                                });
                            }
                        }
                    }
                }
                Namespace::Constructor => {}
            }
        }
        for (name, child) in &interface.modules {
            requirements.push(R::Module {
                name: name.clone(),
                binder: String::new(),
                signature: Box::new(
                    child
                        .parameterized
                        .clone()
                        .unwrap_or_else(|| Self::from_interface(child)),
                ),
            });
        }
        let names: Vec<_> = requirements
            .iter()
            .filter_map(|r| match r {
                R::Type { name, .. }
                | R::Kind {
                    name,
                    identity: None,
                    ..
                } => Some((name.clone(), false)),
                R::Nominal {
                    name,
                    identity: None,
                    category,
                    ..
                } => Some((name.clone(), *category == ModuleNominalKind::Service)),
                _ => None,
            })
            .collect();
        let mut signature = Self::Structure { requirements };

        signature.map_types(&mut |ty| generalize_local_type(ty, &interface.module, &names));
        signature
    }
    /// Substitute an argument's exported identities, rather than inventing
    /// identities below the name of a module alias.
    pub(crate) fn instantiate_parameter(&mut self, binder: &str, actual: &Interface) {
        fn member(ty: &Type, marker: &str, actual: &Interface) -> Type {
            if let Type::Con { module, name } = ty {
                let suffix = if module == marker {
                    Some("")
                } else {
                    module
                        .strip_prefix(marker)
                        .and_then(|s| s.strip_prefix('.'))
                };
                if let Some(suffix) = suffix {
                    let child = suffix
                        .split('.')
                        .filter(|s| !s.is_empty())
                        .try_fold(actual, |child, name| child.modules.get(name));
                    if let Some(child) = child {
                        if let Some(export) = child.find(Namespace::Type, name) {
                            return Type::con(&export.entity.module, &export.entity.name);
                        }
                        if let Some(class) = name.strip_suffix("$Dict")
                            && let Some(export) = child.find(Namespace::Type, class)
                        {
                            return Type::con(
                                &export.entity.module,
                                &format!("{}$Dict", export.entity.name),
                            );
                        }
                        return Type::con(&child.module, name);
                    }
                }
            }
            map_module_children(ty, &mut |ty| member(ty, marker, actual))
        }
        let marker = format!("$argument({binder})({})", actual.module);
        self.rename_parameter(binder, &marker);
        self.map_types(&mut |ty| member(ty, &marker, actual));
    }

    /// Resolve structure-bound paths through the supplied child identities.
    pub(crate) fn instantiate_members(requirements: &[R], actual: &Interface) -> Vec<R> {
        let mut signature = Self::Structure {
            requirements: requirements.to_vec(),
        };
        for requirement in requirements {
            if let R::Module { name, binder, .. } = requirement
                && !binder.is_empty()
                && let Some(child) = actual.modules.get(name)
            {
                signature.instantiate_parameter(binder, child);
            }
        }
        let Self::Structure { requirements } = signature else {
            unreachable!()
        };
        requirements
    }

    pub fn has_parameterized(&self) -> bool {
        match self {
            Self::Parameterized { .. } => true,
            Self::Structure { requirements } => requirements
                .iter()
                .any(|r| matches!(r, R::Module { signature, .. } if signature.has_parameterized())),
        }
    }
}

#[cfg(test)]
mod tests;

include!("module_signature/relabel.rs");

include!("module_signature/transform.rs");

include!("module_signature/interface.rs");

include!("module_signature/display.rs");

include!("module_signature/contract.rs");

#[cfg(test)]
include!("module_signature/headers.rs");
