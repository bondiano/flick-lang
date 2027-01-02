//! Lowering definitions of a compilation each on its own, with what of the
//! library and of the other modules that takes.

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap};
use std::sync::LazyLock;

use flick_backend_support::specialize::apart::ModuleIndex;
pub use flick_backend_support::specialize::apart::{Work, is_copy};

use super::reachability::{Names, collect_module_refs};
use super::{combined_modules_from, reachable_builtins, root_layer};
use crate::iface::Interface;
use crate::ir::memory::Name as MemoryName;
use crate::ir::{Exports, Module, lang_items};
use crate::opt::perceus::LowerError;
pub use crate::opt::perceus::apart::{Definition, Part, Read, too_many_copies};
use crate::opt::perceus::apart::{Project, Sources, lower_apart, sole_tags};
pub use crate::project::deep_json::read as read_json;
use crate::project::{Compilation, ModuleIr};
use crate::types::{self, NativeOverrideEnv};

pub use digests::{Digests, short};
pub use optimized::{Optimized, optimizer, read_optimized};

mod digests;
mod optimized;
#[cfg(test)]
mod tests;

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

/// The code of a module, read when something looks into it.
pub type Code<'a> = LazyLock<ModuleIr, Box<dyn FnOnce() -> ModuleIr + Send + 'a>>;

/// The modules of a project by their names, as the build lowers them.
#[derive(Default)]
pub struct Modules<'a>(pub HashMap<&'a str, Code<'a>>);

impl Modules<'_> {
    fn code(&self, module: &str) -> Option<&ModuleIr> {
        self.0.get(module).map(|code| &**code)
    }
}

impl Project for Modules<'_> {
    fn has(&self, module: &str) -> bool {
        self.0.contains_key(module)
    }

    fn exports(&self, module: &str) -> Option<&Exports> {
        Some(self.code(module)?.exports())
    }
}

type Index<'a> = LazyLock<ModuleIndex<'a>, Box<dyn FnOnce() -> ModuleIndex<'a> + Send + 'a>>;

/// What the definitions of a program are specialized by, of each module by
/// its name.
pub struct Indices<'a>(HashMap<&'a str, Index<'a>>);

impl<'a> Indices<'a> {
    pub fn new<'p: 'a>(project: &'a Modules<'p>, library: &'a Library) -> Self {
        let mut all: HashMap<&str, Index<'_>> = HashMap::new();
        for module in &library.modules {
            let index = Index::new(Box::new(|| ModuleIndex::new(module)));
            all.insert(&module.name, index);
        }
        for (name, code) in &project.0 {
            all.insert(name, Index::new(Box::new(|| ModuleIndex::new(code))));
        }
        Self(all)
    }

    fn of(&self, name: &str) -> Option<&ModuleIndex<'a>> {
        self.0.get(name).map(|index| &**index)
    }
}

/// What lowering definitions apart asks of the code of a module only once.
pub struct Outline {
    /// The modules of the library it names. Those that only its types and
    /// signatures name are not here: nothing runs what they have.
    pub library: Vec<String>,
    /// Its constructors with fields that are the only one of their type.
    pub sole_tags: Vec<String>,
}

/// The outline of `module`, which has no C types: a program with those is
/// lowered as a whole.
pub fn outline(module: &Module) -> Option<Outline> {
    let forms = module.types.iter().flat_map(|decl| &decl.foreign_forms);
    if forms.into_iter().any(|form| form.attr == "c") {
        return None;
    }
    let mut names = Names::default();
    collect_module_refs(module, &mut names);
    let sources = types::builtin_sources().iter();
    let mut library: Vec<String> = (sources.filter(|(name, _)| names.0.contains(*name)))
        .map(|(name, _)| (*name).to_owned())
        .collect();
    library.sort_unstable();
    Some(Outline {
        library,
        sole_tags: sole_tags(module),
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
/// from the library and the modules `own` of `project`; specialized when there
/// are `indices` for that.
///
/// # Errors
///
/// Returns why a definition cannot be lowered, or not on its own.
pub fn lower_definitions(
    project: &Modules<'_>,
    library: &Library,
    indices: Option<&Indices<'_>>,
    own: &BTreeSet<String>,
    first: Vec<(MemoryName, Option<Work>)>,
    skip: &(dyn Fn(&MemoryName) -> bool + Sync),
) -> Result<Vec<Definition>, LowerError> {
    let of_library: Vec<&Module> = library.modules.iter().map(AsRef::as_ref).collect();
    let own = own.iter().filter_map(|name| project.code(name));
    let own: Vec<&Module> = own.map(|code| &**code).collect();
    let lang = lang_items();
    let index = |name: &str| indices?.of(name);
    let sources = Sources {
        library: &of_library,
        own: &own,
        declarations: &library.declarations,
        lang: &lang,
        project,
        specialized: indices.is_some().then_some(&index),
    };
    lower_apart(&sources, first, skip)
}
