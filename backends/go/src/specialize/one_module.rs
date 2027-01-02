//! Specialization module by module: the instances the code of a module needs
//! belong to that module, whichever defines the generic code, so its Go code
//! depends on no use elsewhere.

use std::collections::HashSet;

use flick_backend_support::Known;
use flick_backend_support::reach::{self, Key};
use flick_backend_support::specialize as core_spec;
use flick_backend_support::specialize::{SpecializeConfig, SpecializeError, SpecializeStats};
use flick_ir::{Item, Module};

use super::{aliases, materialize, post_opt};
use crate::codegen::around::Around;
use crate::codegen::{DerivedInstances, TypeDecls};

/// The name in a module of the instance `name` of a function of `home`.
pub(super) fn instance_name(name: &str, home: &str) -> String {
    format!("{name}@{home}")
}

/// The module that defines what the item `name` of `module` is an instance of.
pub(crate) fn home<'a>(module: &'a str, name: &'a str) -> &'a str {
    match name.rsplit_once('@') {
        Some((instance, home)) if is_instance(instance) => home,
        _ => module,
    }
}

/// Whether `name` is that of an instance.
pub(super) fn is_instance(name: &str) -> bool {
    name.contains("$s_") || name.contains("$m_")
}

/// What the Go code knows of the types of the program.
#[derive(Clone, Copy)]
pub(crate) struct Types<'a> {
    pub lang: &'a Known<'a>,
    pub decls: &'a TypeDecls<'a>,
    pub derived: &'a DerivedInstances<'a>,
}

/// The items of `module` that its specialization from `roots` makes: some take
/// the place of the one with their name, the others are instances.
pub(crate) fn specialize(
    module: &Module,
    roots: &[Key],
    around: &dyn Around,
    types: Types<'_>,
    config: &SpecializeConfig,
) -> Result<(Vec<(String, Item)>, SpecializeStats), SpecializeError> {
    let config = SpecializeConfig {
        retain_fallback_bodies: false,
        ..config.clone()
    };
    let mut staged = Vec::new();
    let stats = core_spec::specialize_module(module, roots, around, &config, &mut |def, index| {
        let symbols = materialize::SymbolMap {
            index,
            home: &module.name,
            lang: types.lang,
            decls: types.decls,
            derived: types.derived,
        };
        staged.extend(materialize::materialize_one_def(def, &symbols));
    })?;
    aliases::follow(&mut staged, &module.name);
    post_opt::simplify_staged(&mut staged, &module.name, &|module| around.is_own(module));
    // in an order that does not tell which of the roots asked first
    staged.sort_by(|(a, _), (b, _)| a.cmp(b));
    Ok((staged, stats))
}

/// `module` with the instances that its code from `roots` needs.
#[cfg(feature = "component")]
pub(crate) fn instances(
    module: &Module,
    roots: &[Key],
    around: &dyn Around,
    types: Types<'_>,
    config: &SpecializeConfig,
) -> Result<Module, SpecializeError> {
    let (items, _) = specialize(module, roots, around, types, config)?;
    let mut made = module.clone();
    apply(&mut made, items);
    Ok(made)
}

/// Puts the `items` of a specialization into their module.
pub(crate) fn apply(module: &mut Module, items: Vec<(String, Item)>) {
    for (name, item) in items {
        materialize::upsert_value_item(module, &name, item);
    }
}

/// The names `reached` of each module of `modules`.
pub(super) fn roots(modules: &[&Module], reached: &HashSet<(usize, usize)>) -> Vec<Vec<Key>> {
    let of_module = |(m, module): (usize, &&Module)| {
        let items = (module.items.iter().enumerate()).filter(|&(i, _)| reached.contains(&(m, i)));
        let names = items.flat_map(|(_, item)| reach::defined(item));
        names.map(|name| (module.name.clone(), name)).collect()
    };
    modules.iter().enumerate().map(of_module).collect()
}
