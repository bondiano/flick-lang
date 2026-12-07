/// The reference model checks the same flattened runtime names as the IR.
/// This view is not published as the source module's `.iface`.
fn relocate_declarations(
    interface: &Interface,
    child: &str,
    parent: &str,
    local: &str,
) -> Interface {
    let to = Relocation {
        child,
        parent,
        local,
    };
    let mut exports = interface.exports.clone();
    let mut instances: Vec<_> = (interface.instances.iter())
        .filter(|i| i.module == child)
        .cloned()
        .collect();
    for export in &mut exports {
        to.export(export);
    }
    for instance in &mut instances {
        to.declared_instance(instance);
    }
    #[cfg(test)]
    assert_eq!(
        (exports.clone(), instances.clone()),
        declarations_as_json(interface, &to),
        "the walk moves what the JSON form of the declarations moved"
    );
    let mut support_types = interface.support_types.clone();
    for support in &mut support_types {
        to.entity(&mut support.entity);
        to.definition(&mut support.definition);
    }
    #[cfg(not(target_arch = "wasm32"))]
    let local_schemes = {
        let mut local_schemes = interface.local_schemes.clone();
        for entry in &mut local_schemes {
            if let Some(rest) = entry.item.strip_prefix("instance ")
                && let Some((inst, method)) = rest.rsplit_once("::")
            {
                entry.item = format!("instance {}::{method}", runtime_name(local, inst));
            } else if !entry.item.starts_with("destructure ") {
                entry.item = runtime_name(local, &entry.item);
            }
            to.ty(&mut entry.scheme);
        }
        local_schemes
    };
    let mut declarations = Interface {
        exports,
        support_types,
        instances,
        #[cfg(not(target_arch = "wasm32"))]
        local_schemes,
        ..Interface::default()
    };
    // Model method lookup uses the method's field name, while the runtime
    // value in the merged file has a prefixed symbol.
    let method_names: HashSet<String> = interface
        .exports
        .iter()
        .filter_map(|e| e.definition.as_ref())
        .filter_map(|d| match &d.form {
            types::Form::Class { methods, .. } => Some(methods),
            _ => None,
        })
        .flat_map(|methods| methods.iter().cloned())
        .collect();
    let methods: Vec<_> = declarations
        .exports
        .iter()
        .filter(|e| e.entity.namespace == Namespace::Value)
        .cloned()
        .filter_map(|mut e| {
            let prefix = format!("{local}$");
            if !e.entity.name.starts_with(&prefix) {
                return None;
            }
            e.entity.name.replace_range(..prefix.len(), "");
            method_names.contains(&e.entity.name).then_some(e)
        })
        .collect();
    declarations.exports.extend(methods);
    declarations
}

/// The declarations' half of [`Relocation`]: every name of the child in an
/// export or instance, its types, definitions and module signatures.
impl Relocation<'_> {
    /// Parent declarations keep their own entity/member names, but references
    /// to the inline child's types use the same identities as its flattened IR.
    fn declaration_references(&self, declarations: &mut Interface) {
        for export in &mut declarations.exports {
            if let Some(scheme) = &mut export.scheme {
                self.ty(scheme);
            }
            if let Some(definition) = &mut export.definition {
                self.definition_view(definition, false);
            }
        }
        for support in &mut declarations.support_types {
            self.entity(&mut support.entity);
            self.definition_view(&mut support.definition, false);
        }
        for instance in &mut declarations.instances {
            self.binders(&mut instance.vars);
            for ty in &mut instance.context {
                self.ty(ty);
            }
            self.ty(&mut instance.head);
        }
        #[cfg(not(target_arch = "wasm32"))]
        for entry in &mut declarations.local_schemes {
            self.ty(&mut entry.scheme);
        }
    }

    fn export(&self, export: &mut resolve::Export) {
        self.name(&mut export.entity.module, &mut export.entity.name);
        if let Some(parent) = &mut export.parent {
            *parent = format!("{}${parent}", self.local);
        }
        if let Some(scheme) = &mut export.scheme {
            self.ty(scheme);
        }
        if let Some(definition) = &mut export.definition {
            self.definition(definition);
        }
    }

    /// The child's instances a parent's interface publishes, under the names
    /// the parent's file defines them by: an importer names its dictionaries
    /// by these. Their heads keep the child's types, as the checker knows them.
    fn published_instances(&self, interface: &mut Interface) {
        for instance in &mut interface.instances {
            self.name(&mut instance.module, &mut instance.name);
        }
    }

    fn declared_instance(&self, instance: &mut types::Instance) {
        self.name(&mut instance.module, &mut instance.name);
        self.binders(&mut instance.vars);
        for ty in &mut instance.context {
            self.ty(ty);
        }
        self.ty(&mut instance.head);
    }

    fn ty(&self, ty: &mut types::Type) {
        use types::Type as T;
        match ty {
            T::Con { module, name } => {
                self.name(module, name);
            }
            T::App { head, arg } => {
                self.ty(head);
                self.ty(arg);
            }
            T::Fun {
                param,
                effects,
                result,
            } => {
                self.ty(param);
                if let Some(effects) = effects {
                    self.ty(&mut effects.services);
                    self.ty(&mut effects.errors);
                }
                self.ty(result);
            }
            T::Tuple(items) => {
                for item in items {
                    self.ty(item);
                }
            }
            T::Record(row) | T::Row(row) => self.row(row),
            T::Union(a, b)
            | T::Captured {
                ty: a, captures: b, ..
            }
            | T::Bounded { ty: a, captures: b }
            | T::Exists {
                contract: a,
                body: b,
                ..
            } => {
                self.ty(a);
                self.ty(b);
            }
            T::Without { row, .. } => self.ty(row),
            T::Index(index) => {
                index.rename(&mut types::Rename {
                    ty: &mut |t| self.ty(t),
                    name: &mut |module, name| {
                    self.name(module, name);
                },
                });
                **index = index.map_types(&mut |t| {
                    let mut t = t.clone();
                    self.ty(&mut t);
                    t
                });
            }
            T::Forall {
                vars,
                constraints,
                body,
            } => {
                self.binders(vars);
                for constraint in constraints {
                    self.ty(constraint);
                }
                self.ty(body);
            }
            T::Var(_) | T::Symbol(_) | T::Meta(_) | T::Skolem(_) | T::Error => {}
        }
    }

    /// A service or error row names its elements `Child.Member`.
    fn row(&self, row: &mut types::Row) {
        for (elem, ty) in &mut row.entries {
            if let types::Elem::Named(label) = elem {
                self.key(label);
            }
            self.ty(ty);
        }
        if let Some(tail) = &mut row.tail {
            self.ty(tail);
        }
    }

    fn kind(&self, kind: &mut types::Kind) {
        use types::Kind as K;
        match kind {
            K::Named { module, name } => {
                self.name(module, name);
            }
            K::Row(inner) | K::List(inner) => self.kind(inner),
            K::Arrow(param, result) | K::Fun(param, result) | K::App(param, result) => {
                self.kind(param);
                self.kind(result);
            }
            K::Tuple(parts) => parts.iter_mut().for_each(|k| self.kind(k)),
            K::Type
            | K::Nat
            | K::Int
            | K::Char
            | K::Var(_)
            | K::Module
            | K::ServiceRow
            | K::ErrorRow
            | K::CaptureRow
            | K::Symbol
            | K::Region
            | K::Constraint
            | K::Service
            | K::Meta(_) => {}
        }
    }

    fn binders(&self, binders: &mut [types::Binder]) {
        for binder in binders {
            self.kind(&mut binder.kind);
        }
    }

    fn entity(&self, entity: &mut resolve::Entity) {
        self.name(&mut entity.module, &mut entity.name);
    }

    fn definition(&self, definition: &mut types::TypeDef) {
        self.definition_view(definition, true);
    }

    fn definition_view(&self, definition: &mut types::TypeDef, members: bool) {
        use types::Form as F;
        self.kind(&mut definition.kind);
        definition.waits.iter_mut().for_each(|w| self.ty(w));
        match &mut definition.form {
            F::Adt { constructors, .. } => {
                if members {
                    for constructor in constructors {
                        *constructor = format!("{}${constructor}", self.local);
                    }
                }
            }
            F::Alias { body, .. } => self.ty(body),
            F::TypeLet {
                body: Some(body), ..
            } => Arc::make_mut(body).rename(&mut types::Rename {
                ty: &mut |t| self.ty(t),
                name: &mut |module, name| {
                    self.name(module, name);
                },
            }),
            F::ModuleContract { requirements } => self.requirements(requirements, members),
            F::ModuleSignature { signature } => self.signature(signature, members),
            F::Service { operations, .. } => {
                for operation in operations {
                    self.ty(&mut operation.ty);
                }
            }
            F::Class {
                supers,
                default_sigs,
                ..
            } => {
                for ty in supers
                    .iter_mut()
                    .chain(default_sigs.iter_mut().map(|(_, t)| t))
                {
                    self.ty(ty);
                }
            }
            F::Kind {
                member: Some(kind), ..
            } => self.kind(kind),
            F::Nominal { .. }
            | F::Error
            | F::Kind { member: None, .. }
            | F::KindMember
            | F::TypeLet { body: None, .. } => {}
        }
    }

    fn signature(&self, signature: &mut types::ModuleSignature, members: bool) {
        match signature {
            types::ModuleSignature::Structure { requirements } => {
                self.requirements(requirements, members);
            }
            types::ModuleSignature::Parameterized {
                parameter, result, ..
            } => {
                self.signature(parameter, members);
                self.signature(result, members);
            }
        }
    }

    fn requirements(&self, requirements: &mut [types::ModuleRequirement], members: bool) {
        use types::ModuleRequirement as R;
        for requirement in requirements {
            match requirement {
                R::Kind {
                    identity,
                    definition,
                    ..
                } => {
                    let moved = identity
                        .as_ref()
                        .is_some_and(|entity| entity.module == self.child);
                    if let Some(identity) = identity {
                        self.entity(identity);
                    }
                    self.definition_view(definition, members || moved);
                }
                R::Module { signature, .. } => self.signature(signature, members),
                R::Type {
                    params, manifest, ..
                } => {
                    self.binders(params);
                    if let Some(manifest) = manifest {
                        self.ty(manifest);
                    }
                }
                R::Value { ty, .. } | R::Dictionary { head: ty, .. } => self.ty(ty),
                R::Nominal {
                    identity,
                    definition,
                    methods,
                    ..
                } => {
                    let moved = identity
                        .as_ref()
                        .is_some_and(|entity| entity.module == self.child);
                    if let Some(identity) = identity {
                        self.entity(identity);
                    }
                    if let Some(definition) = definition {
                        self.definition_view(definition, members || moved);
                    }
                    for (_, ty) in methods {
                        self.ty(ty);
                    }
                }
            }
        }
    }
}

/// [`relocate_declarations`] through the JSON form of the declarations, the
/// way it was done before its walk: whatever object names the child as its
/// module, with the fields `parent`, `constructors` and `entries`.
#[cfg(test)]
fn declarations_as_json(
    interface: &Interface,
    to: &Relocation<'_>,
) -> (Vec<resolve::Export>, Vec<types::Instance>) {
    let mut own = interface.clone();
    own.instances.retain(|i| i.module == to.child);
    let mut value =
        serde_json::to_value((&own.exports, &own.instances)).expect("declarations serialize");
    relocate_decl_value(&mut value, to.child, to.parent, to.local);
    serde_json::from_value(value).expect("declarations keep their shape")
}

#[cfg(test)]
fn relocate_decl_value(value: &mut serde_json::Value, child: &str, parent: &str, local: &str) {
    match value {
        serde_json::Value::Object(fields) => {
            relocate_name(fields, child, parent, local, false);
            if let Some(serde_json::Value::String(name)) = fields.get_mut("parent") {
                *name = format!("{local}${name}");
            }
            if let Some(serde_json::Value::Array(constructors)) = fields.get_mut("constructors") {
                for constructor in constructors {
                    if let Some(name) = constructor.as_str() {
                        *constructor = format!("{local}${name}").into();
                    }
                }
            }
            if let Some(serde_json::Value::Array(entries)) = fields.get_mut("entries") {
                for entry in entries {
                    if let serde_json::Value::Array(pair) = entry
                        && let Some(serde_json::Value::String(label)) = pair.first_mut()
                        && let Some(member) =
                            label.strip_prefix(child).and_then(|s| s.strip_prefix('.'))
                    {
                        *label = format!("{parent}.{local}${member}");
                    }
                }
            }
            for field in fields.values_mut() {
                relocate_decl_value(field, child, parent, local);
            }
        }
        serde_json::Value::Array(items) => {
            for item in items {
                relocate_decl_value(item, child, parent, local);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod declaration_reference_tests {
    use crate::types::Ownership;
    use super::*;
    use crate::iface::Decl;
    use crate::types::{Abi, Body, Form, Kind, Term, Type, TypeDef};

    /// A body that applies the `type let` `helper` to the type `ty`.
    fn to_box(module: &str, ty: &str, helper: &str) -> Arc<Body> {
        let helper = Term::Let {
            module: module.to_owned(),
            name: helper.to_owned(),
        };
        let boxed = Term::Ty(Type::con(module, ty), Vec::new());
        let term = Term::App(Arc::new(helper), Arc::new(boxed));
        Arc::new(Body {
            params: Vec::new(),
            term,
            at: None,
            #[cfg(not(target_arch = "wasm32"))]
            branches: Vec::new(),
        })
    }

    fn export(name: &str, namespace: Namespace, decl: Decl) -> resolve::Export {
        resolve::Export {
            entity: resolve::Entity {
                module: "Parent".into(),
                namespace,
                name: name.into(),
            },
            decl,
            parent: None,
            scheme: None,
            definition: None,
            blocked: None,
            at: None,
            via: Vec::new(),
        }
    }

    #[test]
    fn parent_reference_relocation_keeps_owned_names_and_is_idempotent() {
        let mut constructor = export("Own", Namespace::Constructor, Decl::Constructor);
        constructor.parent = Some("Own".into());
        constructor.scheme = Some(Type::con("Parent.Child", "Box"));
        let mut own = export("Own", Namespace::Type, Decl::Adt);
        own.definition = Some(TypeDef {
            kind: Kind::Type,
            form: Form::Adt {
                constructors: vec!["Own".into()],
                abi: Abi::Tagged,
            },
            variance: Vec::new(),
            native: None,
            waits: Vec::new(),
         ownership: Ownership::Unrestricted, });
        let mut alias = export("Alias", Namespace::Type, Decl::Alias);
        alias.definition = Some(TypeDef {
            kind: Kind::Type,
            form: Form::Alias {
                params: vec![],
                body: Type::con("Parent.Child", "Box"),
                opaque: false,
            },
            variance: Vec::new(),
            native: None,
            waits: Vec::new(),
         ownership: Ownership::Unrestricted, });
        let mut type_function = export("ToBox", Namespace::Type, Decl::TypeLet);
        type_function.definition = Some(TypeDef::of(
            Kind::Type,
            Form::TypeLet {
                params: vec![],
                body: Some(to_box("Parent.Child", "Box", "Helper")),
                recursive: false,
            },
        ));
        let published = Interface {
            exports: vec![constructor, own, alias, type_function],
            ..Interface::default()
        };
        let mut runtime = published.clone();
        let to = Relocation {
            child: "Parent.Child",
            parent: "Parent",
            local: "Child",
        };
        to.declaration_references(&mut runtime);
        for (before, after) in published.exports.iter().zip(&runtime.exports) {
            assert_eq!(before.entity, after.entity);
            assert_eq!(before.parent, after.parent);
        }
        assert_eq!(
            runtime.exports[0].scheme,
            Some(Type::con("Parent", "Child$Box"))
        );
        assert_eq!(
            runtime.exports[1].definition,
            published.exports[1].definition
        );
        let Some(TypeDef {
            form: Form::Alias { body, .. },
            ..
        }) = &runtime.exports[2].definition
        else {
            panic!("alias")
        };
        assert_eq!(*body, Type::con("Parent", "Child$Box"));
        let Some(TypeDef {
            form: Form::TypeLet {
                body: Some(body), ..
            },
            ..
        }) = &runtime.exports[3].definition
        else {
            panic!("type-level function")
        };
        assert_eq!(*body, to_box("Parent", "Child$Box", "Child$Helper"));
        let once = runtime.clone();
        to.declaration_references(&mut runtime);
        assert_eq!(runtime, once);
        assert_eq!(
            published.exports[0].scheme,
            Some(Type::con("Parent.Child", "Box"))
        );
    }
}
