//! Specialization module by module: the instances the code of a module needs
//! belong to that module, whichever defines the generic code, so its Go code
//! depends on no use elsewhere.

use std::cell::OnceCell;
use std::collections::{BTreeSet, HashMap, HashSet};

use flick_backend_support::Known;
use flick_backend_support::reach::{self, Key};
use flick_backend_support::specialize as core_spec;
use flick_backend_support::specialize::{
    Definitions, SpecializeConfig, SpecializeError, SpecializeStats,
};
use flick_ir::{Item, Module, TypeDecl};

use super::{materialize, post_opt};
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

/// The program around the module that is specialized.
pub(crate) trait Around: Definitions {
    /// Whether `module` is one of the program's, not a built-in one.
    fn is_own(&self, module: &str) -> bool;
}

/// What the Go code knows of the types of the program.
#[derive(Clone, Copy)]
pub(crate) struct Types<'a> {
    pub lang: &'a Known<'a>,
    pub decls: &'a TypeDecls<'a>,
    pub derived: &'a DerivedInstances,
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
    post_opt::simplify_staged(&mut staged, &module.name, &|module| around.is_own(module));
    // in an order that does not tell which of the roots asked first
    staged.sort_by(|(a, _), (b, _)| a.cmp(b));
    Ok((staged, stats))
}

/// Puts the `items` of a specialization into their module.
pub(crate) fn apply(module: &mut Module, items: Vec<(String, Item)>) {
    for (name, item) in items {
        materialize::upsert_value_item(module, &name, item);
    }
}

/// The modules of a program that is there as a whole.
pub(super) struct Whole<'a> {
    modules: HashMap<&'a str, OfModule<'a>>,
}

struct OfModule<'a> {
    module: &'a Module,
    own: bool,
    items: HashMap<String, &'a Item>,
    types: HashMap<&'a str, &'a TypeDecl>,
    growing: OnceCell<BTreeSet<String>>,
}

impl<'a> Whole<'a> {
    pub(super) fn new(modules: impl Iterator<Item = (&'a Module, bool)>) -> Self {
        let of_module = |(module, own): (&'a Module, bool)| {
            let items = module.items.iter();
            let items = items
                .flat_map(|item| (reach::defined(item).into_iter()).map(move |name| (name, item)));
            let of_module = OfModule {
                module,
                own,
                items: items.collect(),
                types: (module.types.iter())
                    .map(|decl| (&*decl.name, decl))
                    .collect(),
                growing: OnceCell::new(),
            };
            (&*module.name, of_module)
        };
        Self {
            modules: modules.map(of_module).collect(),
        }
    }
}

impl Definitions for Whole<'_> {
    fn item(&self, module: &str, name: &str) -> Option<&Item> {
        self.modules.get(module)?.items.get(name).copied()
    }

    fn type_decl(&self, module: &str, name: &str) -> Option<&TypeDecl> {
        self.modules.get(module)?.types.get(name).copied()
    }

    fn grows(&self, module: &str, name: &str) -> bool {
        self.modules.get(module).is_some_and(|of| {
            (of.growing)
                .get_or_init(|| core_spec::growing(of.module))
                .contains(name)
        })
    }
}

impl Around for Whole<'_> {
    fn is_own(&self, module: &str) -> bool {
        self.modules.get(module).is_some_and(|of| of.own)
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
