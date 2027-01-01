//! Lowering definitions of a compilation each on its own, with what of the
//! library and of the other modules that takes.

use std::borrow::Cow;
use std::collections::BTreeSet;

use super::reachability::{Names, collect_interface_refs, collect_module_refs};
use super::{combined_modules_from, reachable_builtins, root_layer};
use crate::iface::Interface;
use crate::ir::memory::Name as MemoryName;
use crate::ir::{Module, lang_items};
use crate::opt::perceus::LowerError;
use crate::opt::perceus::apart::{Lowered, Others, Sources, lower_apart, sole_tags};
use crate::project::{Compilation, Compiled};
use crate::types::{self, NativeOverrideEnv};

/// The modules of the library that a program reaches.
pub struct Library {
    modules: Vec<Cow<'static, Module>>,
    declarations: Vec<&'static Interface>,
}

impl Library {
    /// Those that the modules `names` reach, and those every program does, as
    /// `env` selects among their native clauses.
    pub fn reached_by(names: &BTreeSet<String>, env: Option<&NativeOverrideEnv>) -> Self {
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        let reached = reachable_builtins(&[], &[], &[], &names);
        Self {
            modules: combined_modules_from(&[], &reached, env),
            declarations: reached.iter().map(|b| &**b.declarations).collect(),
        }
    }

    /// The layer of the services of the host, if the program reaches them.
    pub fn root(&self) -> Option<MemoryName> {
        root_layer(&self.modules)
    }

    /// The tags [`sole_tags`] gives for a module of it.
    pub fn sole_tags(&self, module: &str) -> Vec<String> {
        let module = self.modules.iter().find(|m| m.name == module);
        module.map_or_default(|module| sole_tags(module))
    }
}

/// What lowering definitions apart asks of a module only once.
pub struct Outline {
    /// The modules of the library it names.
    pub library: Vec<String>,
    /// Its constructors with fields that are the only one of their type.
    pub sole_tags: Vec<String>,
}

/// The outline of `module`, which has no C types: a program with those is
/// lowered as a whole.
pub fn outline(module: &Compiled) -> Option<Outline> {
    let forms = module.ir.types.iter().flat_map(|decl| &decl.foreign_forms);
    if forms.into_iter().any(|form| form.attr == "c") {
        return None;
    }
    let mut names = Names::default();
    collect_module_refs(&module.ir, &mut names);
    collect_interface_refs(&module.declarations, &mut names);
    let sources = types::builtin_sources().iter();
    let mut library: Vec<String> = (sources.filter(|(name, _)| names.0.contains(*name)))
        .map(|(name, _)| (*name).to_owned())
        .collect();
    library.sort_unstable();
    Some(Outline {
        library,
        sole_tags: sole_tags(&module.ir),
    })
}

/// Whether nothing tells at once that the program has to be lowered as a
/// whole: a module that stands in for one of the library changes what its
/// code may trust, and only a whole program shows what a function allocates.
pub fn stands_apart(compilation: &Compilation) -> bool {
    let library: BTreeSet<&str> = (types::builtin_sources().iter())
        .map(|(name, _)| *name)
        .collect();
    (compilation.modules.iter())
        .all(|m| !library.contains(m.name.as_str()) && m.ir.exports().no_alloc.is_empty())
}

/// Lowers `first` and all that they ask for, except what `skip` tells of,
/// from the library and the modules of `compilation` at the places `own`.
///
/// # Errors
///
/// Returns why a definition cannot be lowered, or not on its own.
pub fn lower_definitions(
    compilation: &Compilation,
    library: &Library,
    own: &[usize],
    first: Vec<MemoryName>,
    skip: &(dyn Fn(&MemoryName) -> bool + Sync),
) -> Result<Lowered, LowerError> {
    let modules = &compilation.modules;
    let exports = modules.iter().map(|m| (m.name.as_str(), m.ir.exports()));
    let others = Others::new(exports.collect());
    let of_library: Vec<&Module> = library.modules.iter().map(AsRef::as_ref).collect();
    let own: Vec<&Module> = own.iter().map(|&i| &*modules[i].ir).collect();
    let lang = lang_items();
    let sources = Sources {
        library: &of_library,
        own: &own,
        declarations: &library.declarations,
        lang: &lang,
        others: &others,
    };
    lower_apart(&sources, first, skip)
}
