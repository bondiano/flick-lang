//! JavaScript target emission from portable IR and plain frontend projections.

mod js;
mod lexical;
#[cfg(feature = "release-opt")]
mod reach;
pub mod runner;
pub mod ts;

pub use flick_backend_support::{EffectBridge, Known, exports, loops, names, order, tail};
#[cfg(feature = "release-opt")]
pub use js::{
    Maker, SyncCandidate, collect_sync_calls, direct_methods, exported_worker, exported_worker_for,
    layouts_of, makers, program_layouts, sync_candidate, sync_candidates,
};
#[cfg(feature = "component")]
pub use js::{ModuleFormat, js_with_format};
pub use js::{StubItem, adapter_stubs, collect_adapter_stubs, js, relative, stub_items};
pub use lexical::{RuntimeLayout, js_parts, prefix_key};
#[cfg(feature = "component")]
pub use lexical::{js_parts_with_format, lexical_rows};
pub use names::{ident, instance as instance_export, qualified_id, tag};
#[cfg(feature = "release-opt")]
pub use reach::{ReachModule, ReachedBuiltins, reachable_builtin_items};

use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::BuildHasher;

use crate::effects::runtime_specifier;
#[cfg(feature = "source-maps")]
use flick_ir::Span;
use flick_ir::{Module, TypeDecl};

/// All type declarations across a program, indexed by `(module_name, type_name)`.
pub type TypeDecls<'a> = HashMap<(&'a str, &'a str), &'a TypeDecl>;

/// The dictionaries and arity of the functions, by module and name, whose full
/// call at a Sync stage gives its value at once.
pub type SyncCalls = HashMap<(String, String), (usize, usize)>;

/// What the modules of the program have by module and name: a whole table, or
/// one that is looked up entry by entry where it is.
pub trait Table<V> {
    fn entry(&self, module: &str, name: &str) -> Option<V>;
}

impl<V: Clone, S: BuildHasher> Table<V> for HashMap<(String, String), V, S> {
    fn entry(&self, module: &str, name: &str) -> Option<V> {
        self.get(&(module.to_owned(), name.to_owned())).cloned()
    }
}

/// The type declarations of the program by module and name.
pub trait Types {
    fn decl(&self, module: &str, name: &str) -> Option<&TypeDecl>;
}

impl Types for TypeDecls<'_> {
    fn decl(&self, module: &str, name: &str) -> Option<&TypeDecl> {
        self.get(&(module, name)).copied()
    }
}

/// The methods each module exports as a constant of its instance.
pub trait DirectMethods {
    /// Whether `instance` of `module` has `method` as one, or any.
    fn has(&self, module: &str, instance: &str, method: Option<&str>) -> bool;
}

impl<S: BuildHasher> DirectMethods for HashSet<(String, String, String), S> {
    fn has(&self, module: &str, instance: &str, method: Option<&str>) -> bool {
        match method {
            Some(method) => {
                self.contains(&(module.to_owned(), instance.to_owned(), method.to_owned()))
            }
            None => (self.iter()).any(|(m, i, _)| m == module && i == instance),
        }
    }
}

/// Collects every type declaration across `modules` for closed-type codegen.
pub fn collect_type_decls(modules: &[Module]) -> TypeDecls<'_> {
    let mut out = HashMap::new();
    for module in modules {
        for decl in &module.types {
            out.insert((module.name.as_str(), decl.name.as_str()), decl);
        }
    }
    out
}

/// The directory of the output under which the built-in modules are.
pub const BUILTIN_DIR: &str = "_flick";

/// The import specifier the build gives the foreign module `spec` named in
/// `module`.
pub struct Resolved {
    pub module: String,
    pub spec: String,
    pub specifier: String,
}

/// Release worker shape exported by a module for a value or foreign (#1070, #1071).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Worker {
    /// Leading dictionary parameters (`0` for unconstrained functions).
    pub dicts: usize,
    /// Value parameters.
    pub arity: usize,
    /// For a pure unbridged foreign with multi-arg pure callbacks (#1070),
    /// the callback arities per argument (`name$u<arity>` = `$f_name`).
    pub raw_callbacks: Option<Vec<Option<usize>>>,
    /// The type parameter of the elements of the arrays it makes: the worker
    /// takes the typed array for them last (see `js::layout`).
    pub layout: Option<usize>,
}

impl Worker {
    /// Total JS parameters of the worker (`dicts + arity`).
    #[must_use]
    pub const fn total(&self) -> usize {
        self.dicts + self.arity
    }
}

/// Where modules are and who owns them, as the build lays them out.
#[derive(Clone, Copy)]
pub struct Options<'a> {
    /// The built-in modules, written under [`BUILTIN_DIR`].
    pub builtins: &'a [&'a str],
    /// Explicit physical output paths supplied by a component request.
    /// The native development adapter uses its established default layout.
    pub paths: Option<&'a BTreeMap<String, String>>,
    /// The package of each module that belongs to one, for its constructor
    /// ids.
    pub packages: &'a BTreeMap<String, String>,
    /// The import specifier the build gives a foreign module named in a
    /// module, by the two: one named relative to its module, shipped beside
    /// it. Another is a package's,
    /// which the runtime decides (see [`Options::foreign`]).
    pub resolved: &'a [Resolved],
    /// Emit TypeScript (`--emit ts`) instead of JavaScript: with the types
    /// of the exports of the module to compile, which the build prepares
    /// for each physical module of it as it writes the module.
    pub typescript: Option<&'a BTreeMap<String, ts::Typed>>,
    /// The release profile: worker functions for known full applications
    /// and direct methods of canonical instances.
    pub release: bool,
    /// In release, the worker shape that a module, this one included, exports
    /// for its value `name` (see [`exported_worker`]); a full application calls it.
    pub workers: &'a dyn Table<Worker>,
    /// In release, the methods each module exports as a constant of its
    /// instance (see [`direct_methods`]): by module, instance and method.
    pub direct: &'a dyn DirectMethods,
    /// In release, which top-level values keep their label; debug labels
    /// every value whose type has a label annotation.
    pub labels: Labels,
    /// Compile for Flick's own runtime instead of Effect (see `js::kernel`).
    pub rt: bool,
    /// Whether RT code may import the optional Effect adapter.
    pub effect_bridge: EffectBridge,
    /// The program's lang items, the built-in entities the code knows.
    pub lang: &'a Known<'a>,
    /// Precomputed `(module, item) -> message` map for adapter-only stubs across
    /// the program when `rt` runs without `@flick-lang/effect-ts`.
    pub adapter_stubs: Option<&'a HashMap<(String, String), String>>,
    /// Program-wide type declarations for closed-type equality in release (#1068).
    pub types: Option<&'a dyn Types>,
    /// Runtime-owned `ForeignMode::Sync` bindings `(module, name) -> (dicts, arity)`
    /// that return plain values directly on `rt` without yielding.
    pub sync_calls: Option<&'a dyn Table<(usize, usize)>>,
}

#[cfg(feature = "release-opt")]
impl Options<'_> {
    /// In release, the worker shape `module` exports for `name`.
    pub(crate) fn worker(&self, module: &str, name: &str) -> Option<Worker> {
        self.workers.entry(module, name)
    }

    /// In release, whether `module` exports `method` of `instance` as a
    /// constant.
    pub(crate) fn is_direct(&self, module: &str, instance: &str, method: &str) -> bool {
        self.direct.has(module, instance, Some(method))
    }
}

impl Options<'_> {
    #[inline]
    #[cfg_attr(
        all(target_arch = "wasm32", not(feature = "component")),
        allow(clippy::unused_self)
    )]
    pub(crate) fn typescript(&self) -> bool {
        #[cfg(all(target_arch = "wasm32", not(feature = "component")))]
        {
            false
        }
        #[cfg(not(all(target_arch = "wasm32", not(feature = "component"))))]
        {
            self.typescript.is_some()
        }
    }

    /// The output path of a module, relative to the output directory:
    /// `App/Users.js`.
    pub fn path(&self, module: &str) -> String {
        self.paths
            .and_then(|paths| paths.get(module))
            .cloned()
            .unwrap_or_else(|| module_path(self.builtins, self.typescript(), module))
    }

    /// The import specifier of a foreign module `spec` named in `module`.
    pub fn foreign(&self, module: &str, spec: &str) -> String {
        let found = self
            .resolved
            .iter()
            .find(|r| r.module == module && r.spec == spec);
        found.map_or_else(|| runtime_specifier(self.rt, spec), |r| r.specifier.clone())
    }

    /// The package `module` belongs to, if any.
    pub(crate) fn package(&self, module: &str) -> Option<&str> {
        self.packages.get(module).map(String::as_str)
    }

    /// In release, whether `module` exports any direct method for `instance`
    /// (meaning constructing the instance dictionary runs no program code).
    pub(crate) fn has_direct_instance(&self, module: &str, instance: &str) -> bool {
        self.direct.has(module, instance, None)
    }
}

/// The output path of `module`, relative to the output directory, in
/// TypeScript or JavaScript: the built-in modules are under [`BUILTIN_DIR`].
pub fn module_path(builtins: &[&str], typescript: bool, module: &str) -> String {
    let ext = if typescript { "ts" } else { "js" };
    let file = format!("{}.{ext}", module.replace('.', "/"));
    if builtins.contains(&module) {
        format!("{BUILTIN_DIR}/{file}")
    } else {
        file
    }
}

/// `[build] labels`: the top-level values a release build labels
/// `Module.name` for debugging tools.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Labels {
    /// Every declared label.
    #[default]
    All,
    /// Only labels declared as `@label component`.
    Components,
    None,
}

/// A compiled module.
#[derive(Debug)]
pub struct Output {
    pub code: String,
    #[cfg(feature = "source-maps")]
    /// Each generated position, 0-based line and UTF-16 column, with the
    /// source node it comes from and, at the name of a top-level value, its
    /// Flick name.
    pub mappings: Vec<(u32, u32, Span, Option<String>)>,
    /// The Flick modules the code imports, types included.
    pub imports: Vec<String>,
}
