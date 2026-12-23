//! The built-in modules as every environment sees them.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use super::{Instance, TypeDef, TypeDefs};
use crate::iface::{Entity, Interface, Namespace};
use crate::types::lang;
use crate::types::services::impl_def;
use crate::types::ty::Type;

/// What every module knows of the built-in modules, learned once and shared
/// by the environments of all modules instead of rebuilt for each.
#[derive(Debug, Default)]
pub struct Builtins {
    pub(super) types: TypeDefs,
    pub(super) values: HashMap<Entity, Cow<'static, Type>>,
    pub(super) parents: HashMap<Entity, String>,
    /// The exports of the prelude, by plain name.
    pub(super) prelude: HashMap<(Namespace, String), Entity>,
    /// Each built-in module, by name; its name is also its qualifier. The
    /// shared environment borrows the interfaces that live for the process.
    pub(super) interfaces: HashMap<String, Cow<'static, Interface>>,
    pub(super) instances: Vec<Cow<'static, Instance>>,
    pub(super) seen: HashSet<(String, String)>,
}

impl Builtins {
    pub fn new(interfaces: &[Interface]) -> Builtins {
        let mut builtins = Builtins::default();
        for interface in interfaces {
            builtins.add(interface);
        }
        builtins
    }

    /// [`Builtins::new`] over interfaces that outlive it, without copies.
    pub fn borrowing(interfaces: &'static [Interface]) -> Builtins {
        let mut builtins = Builtins::default();
        for interface in interfaces {
            builtins.add_borrowed(interface);
        }
        builtins
    }

    /// [`Builtins::add`] of an interface that outlives it, without a copy.
    pub fn add_borrowed(&mut self, interface: &'static Interface) {
        self.learn(interface, Cow::Borrowed, Cow::Borrowed, Cow::Borrowed);
        (self.interfaces).insert(interface.module.clone(), Cow::Borrowed(interface));
    }

    /// Learns one more built-in module, after the ones it depends on.
    pub fn add(&mut self, interface: &Interface) {
        self.learn(
            interface,
            |scheme| Cow::Owned(scheme.clone()),
            |def| Cow::Owned(def.clone()),
            |instance| Cow::Owned(instance.clone()),
        );
        (self.interfaces).insert(interface.module.clone(), Cow::Owned(interface.clone()));
    }

    /// What every module knows of `interface`: its instances and exports.
    fn learn<'a>(
        &mut self,
        interface: &'a Interface,
        keep: impl Fn(&'a Type) -> Cow<'static, Type>,
        keep_def: impl Fn(&'a TypeDef) -> Cow<'static, TypeDef>,
        keep_instance: impl Fn(&'a Instance) -> Cow<'static, Instance>,
    ) {
        for instance in &interface.instances {
            if self
                .seen
                .insert((instance.module.clone(), instance.name.clone()))
            {
                self.instances.push(keep_instance(instance));
            }
        }
        learn_exports(
            &mut self.types,
            &mut self.values,
            &mut self.parents,
            interface,
            keep,
            keep_def,
        );
        if interface.module == lang::prelude() {
            for export in &interface.exports {
                self.prelude.insert(
                    (export.entity.namespace, export.entity.name.clone()),
                    export.entity.clone(),
                );
            }
        }
    }
}

/// Records the definitions, schemes and constructor parents an interface exports.
pub(super) fn learn_exports<'a, T>(
    types: &mut TypeDefs,
    values: &mut HashMap<Entity, T>,
    parents: &mut HashMap<Entity, String>,
    interface: &'a Interface,
    keep: impl Fn(&'a Type) -> T,
    keep_def: impl Fn(&'a TypeDef) -> Cow<'static, TypeDef>,
) {
    for support in &interface.support_types {
        if let Some(implementation) = impl_def(&support.definition) {
            types.define(
                &support.entity.module,
                format!("{}.Impl", support.entity.name),
                Cow::Owned(implementation),
            );
        }
        types.define(
            &support.entity.module,
            support.entity.name.clone(),
            keep_def(&support.definition),
        );
    }
    for export in &interface.exports {
        let entity = &export.entity;
        if let Some(def) = &export.definition {
            if let Some(implementation) = impl_def(def) {
                let name = format!("{}.Impl", entity.name);
                types.define(&entity.module, name, Cow::Owned(implementation));
            }
            types.define(&entity.module, entity.name.clone(), keep_def(def));
        }
        if let Some(scheme) = &export.scheme {
            values.insert(entity.clone(), keep(scheme));
        }
        if let Some(parent) = &export.parent {
            parents.insert(entity.clone(), parent.clone());
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{ptr, slice};

    use super::Builtins;
    use crate::types::{self, Env};

    #[test]
    fn a_borrowed_builtin_keeps_its_original_value_scheme() {
        let (interface, entity, scheme) = types::builtins()
            .iter()
            .find_map(|interface| {
                interface
                    .exports
                    .iter()
                    .find_map(|export| Some((interface, &export.entity, export.scheme.as_ref()?)))
            })
            .expect("a typed built-in export");
        let interfaces = slice::from_ref(interface);
        let borrowed = Builtins::borrowing(interfaces);
        let env = Env::from_interfaces(&[], &borrowed);
        assert!(ptr::eq(env.value(entity).expect("known export"), scheme));
        let owned = Builtins::new(interfaces);
        assert_eq!(
            Env::from_interfaces(&[], &owned).value(entity),
            Some(scheme)
        );
    }
}
