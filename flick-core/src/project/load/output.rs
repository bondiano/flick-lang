//! Compiled output structures (`Compilation`, `Compiled`) produced by project
//! loading.

use std::collections::BTreeMap;
#[cfg(slim)]
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_ir::{Exports, Initialization};
use flick_plugin::ProjectionFact;

use super::{Loaded, Lowered};
#[cfg(not(slim))]
use super::{Tree, checking};
use crate::ir;
#[cfg(feature = "native-project")]
use crate::ir::identity::ModuleRecord;
use crate::plugin::expansion::Expansion;
#[cfg(not(slim))]
use crate::project::environment::ResolvedEnvironment;
#[cfg(feature = "native-project")]
use crate::project::target;
#[cfg(not(slim))]
use crate::project::target_preflight;
use crate::project::{KeptInterface, ModuleIr, companion_of, normalize};
use crate::resolve::Interface;
#[cfg(not(slim))]
use crate::resolve::ModuleSyntax;
use crate::source::FileId;
#[cfg(not(slim))]
use crate::source::SourceMap;
#[cfg(not(slim))]
use crate::types::NativeOverrideEnv;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Root {
    Source,
    Test,
    /// The project's proof root, which only `flick prove` selects.
    Proof,
    /// The source directory of the named source package.
    Package(String),
    /// A file outside the project roots; the directory its module path
    /// starts in, when its header matches its path.
    Other(Option<PathBuf>),
}

impl Root {
    pub(super) fn same_package(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Source | Self::Test | Self::Proof, Self::Source | Self::Test | Self::Proof) => {
                true
            }
            (Self::Package(a), Self::Package(b)) => a == b,
            (Self::Other(a), Self::Other(b)) => a == b,
            _ => false,
        }
    }
}

/// The module `m` of the build, lowered.
pub(super) fn compiled(
    m: &Loaded,
    (ir, declarations, _, projections): Lowered,
    interface: KeptInterface,
) -> Compiled {
    Compiled {
        name: m.name.clone(),
        path: m.path.clone(),
        file: m.file,
        test: m.root == Root::Test || companion_of(&m.name).is_some(),
        package: match &m.root {
            Root::Package(name) => Some(name.clone()),
            _ => None,
        },
        imports: m
            .syntax
            .imports
            .iter()
            .chain(&m.syntax.inline_imports)
            .chain(&m.syntax.implicit)
            .filter(|i| !i.module.starts_with("$scope:"))
            .map(|i| i.module.clone())
            .chain(
                m.virtual_of
                    .iter()
                    .flat_map(|v| v.capture.scopes.iter().map(|s| s.module.clone())),
            )
            .collect(),
        ir,
        declarations,
        interface,
        expansion: m.expansion.clone(),
        projections,
        #[cfg(not(slim))]
        parse: Some(Arc::clone(&m.parse)),
        #[cfg(not(slim))]
        syntax: Some(Arc::clone(&m.syntax)),
    }
}

/// The modules of a build: the project's and those of its libraries.
#[derive(Default)]
#[cfg_attr(not(slim), derive(Clone))]
pub struct Compilation {
    pub modules: Vec<Compiled>,
    /// The libraries of `[dependencies]`, each with its source directory.
    pub libraries: Vec<(String, PathBuf)>,
    /// What the closure asks of backends' ecosystems.
    #[cfg(feature = "native-project")]
    pub target_dependencies: Vec<target::Wanted>,
    /// Checkout-independent module provenance inputs preserved from loading.
    #[cfg(feature = "native-project")]
    pub provenance_records: BTreeMap<String, ModuleRecord>,
    /// Dependency packages that declare `[package] when = "<cond>"`, by package name.
    #[cfg(not(slim))]
    pub package_when: BTreeMap<String, String>,
    /// Own project's `(package name, when condition)` when `[package] when` is set.
    #[cfg(not(slim))]
    pub own_package_when: Option<(String, String)>,
    /// The environment resolved for this compilation, when a target/environment
    /// was selected and resolved cleanly.
    #[cfg(not(slim))]
    pub environment: Option<ResolvedEnvironment>,
    /// The environment the `@native` clauses were selected in, by which a
    /// build selects those of the built-in modules too. A project's load
    /// always records it; `None` (a compilation made otherwise) keeps the
    /// default selection their shared IR lowers.
    #[cfg(not(slim))]
    pub native_overrides: Option<NativeOverrideEnv>,
}

#[cfg(not(slim))]
impl Compilation {
    /// This compilation with `modules` in the place of its own, which are not
    /// copied.
    pub(crate) fn with_modules(&self, modules: Vec<Compiled>) -> Self {
        Self {
            modules,
            libraries: self.libraries.clone(),
            #[cfg(feature = "native-project")]
            target_dependencies: self.target_dependencies.clone(),
            #[cfg(feature = "native-project")]
            provenance_records: self.provenance_records.clone(),
            package_when: self.package_when.clone(),
            own_package_when: self.own_package_when.clone(),
            environment: self.environment.clone(),
            native_overrides: self.native_overrides.clone(),
        }
    }
}

/// A module that checked cleanly, lowered to the IR.
#[cfg_attr(not(slim), derive(Clone))]
pub struct Compiled {
    pub name: String,
    pub path: PathBuf,
    pub file: FileId,
    /// Whether it is in the test root.
    pub test: bool,
    /// The source package it belongs to; `None` for the project's own.
    pub package: Option<String>,
    /// The modules it imports.
    pub imports: Vec<String>,
    pub ir: ModuleIr,
    /// Every top-level entity with its type, for the reference model.
    pub declarations: KeptInterface,
    pub interface: KeptInterface,
    /// The module with its plugin blocks expanded, when it has any.
    pub expansion: Option<Arc<Expansion>>,
    /// Versioned target-facing facts projected by plugins for this module.
    pub projections: Vec<ProjectionFact>,
    /// The parsed tree of the unexpanded module, reused by target preflight.
    #[cfg(not(slim))]
    pub(crate) parse: Option<Arc<Tree>>,
    /// The module's header and import syntax, reused by target preflight.
    #[cfg(not(slim))]
    pub(crate) syntax: Option<Arc<ModuleSyntax>>,
}

pub(super) fn collect_compiled(
    lowered: Option<Vec<Option<Lowered>>>,
    failed: bool,
    interfaces: Vec<Option<KeptInterface>>,
    modules: &[Loaded],
    own_package: Option<&str>,
) -> Vec<Compiled> {
    match lowered {
        Some(lowered) if !failed => lowered
            .into_iter()
            .zip(interfaces)
            .zip(modules)
            .filter_map(|((lowered, interface), m)| {
                if m.scope_of.is_some() {
                    return None;
                }
                let interface = interface?;
                let lowered = lowered.or_else(|| {
                    interface.outline().parameterized.as_ref()?;
                    let mut template = ir::Module {
                        builtin: false,
                        name: m.name.clone(),
                        items: Vec::new(),
                        preambles: Vec::new(),
                        labels: BTreeMap::new(),
                        initialization: Initialization::default(),
                        types: Vec::new(),
                        records: BTreeMap::new(),
                        package: m.package(own_package).map(str::to_owned),
                        exports: Exports::default(),
                    };
                    ir::fill_exports(&mut template, &interface);
                    Some((template.into(), interface.clone(), Vec::new(), Vec::new()))
                })?;
                Some(compiled(m, lowered, interface))
            })
            .collect(),
        _ => Vec::new(),
    }
}

impl Compilation {
    /// Whether `module` (of `self.modules`) is available in `self.environment`
    /// (both its own `@when` and its package's `[package] when` hold, or no
    /// environment was resolved).
    #[cfg(not(slim))]
    pub fn module_available(&self, module: &str) -> bool {
        let Some(env) = &self.environment else {
            return true;
        };
        let Some(compiled) = self.modules.iter().find(|m| m.name == module) else {
            return true;
        };
        if let Some(cond) = &compiled.interface.outline().when
            && !env.matches(cond)
        {
            return false;
        }
        let pkg_cond = match &compiled.package {
            Some(pkg) => self.package_when.get(pkg).map(String::as_str),
            None => self.own_package_when.as_ref().map(|(_, c)| c.as_str()),
        };
        pkg_cond.is_none_or(|cond| env.matches(cond))
    }

    /// Returns a copy of `self` with gated-out modules and dead items that
    /// reference unavailable modules/facades or missing Effect-adapter bindings
    /// removed, so backends never emit or statically import unavailable code.
    #[cfg(not(slim))]
    #[must_use]
    pub fn prune_for_environment(&self, sources: &SourceMap, by_class: bool) -> Self {
        target_preflight::prune_compilation(self, sources, by_class)
    }

    /// The library of `[dependencies]` that `module` belongs to, with its
    /// source directory.
    pub fn library_of(&self, module: &str) -> Option<(&str, &Path)> {
        let module = self.modules.iter().find(|m| m.name == module)?;
        let package = module.package.as_deref()?;
        (self.libraries.iter())
            .find(|(name, _)| name == package)
            .map(|(name, dir)| (name.as_str(), dir.as_path()))
    }

    /// The file of the foreign module `spec` when the build ships it beside
    /// `module`: a relative non-`.fl` file of a library inside its source
    /// directory. Any other relative file stays where it is, and the output
    /// refers to it.
    pub fn shipped_foreign(&self, module: &str, spec: &str) -> Option<PathBuf> {
        if (!spec.starts_with("./") && !spec.starts_with("../"))
            || Path::new(spec)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("fl"))
        {
            return None;
        }
        let (_, dir) = self.library_of(module)?;
        let source = self.modules.iter().find(|m| m.name == module)?;
        let path = normalize(&source.path.parent()?.join(spec));
        path.starts_with(dir).then_some(path)
    }
}

/// Fills the exports again of the modules whose code names more of others, or
/// exports more, than their own check found.
pub(super) fn finish_exports(
    compiled: &mut [Compiled],
    privates: &BTreeMap<String, Arc<Interface>>,
) {
    #[cfg(not(slim))]
    let moved = checking::relocate_inline_importers(compiled);
    #[cfg(slim)]
    let moved = HashSet::<usize>::new();
    for (at, c) in compiled.iter_mut().enumerate() {
        // the code of a module with a loaded test companion exports to it all
        // it declares; a build never loads a companion, nor makes this code
        let private = privates.get(&c.name);
        if private.is_some() || moved.contains(&at) {
            ir::fill_exports(
                c.ir.make_mut(),
                private.unwrap_or_else(|| c.interface.shared()),
            );
        } else {
            debug_assert!(
                !c.ir.is_read() || {
                    let mut filled = (*c.ir).clone();
                    ir::fill_exports(&mut filled, &c.interface);
                    filled == *c.ir
                },
                "`{}` exports other than its check found",
                c.name
            );
        }
    }
}
