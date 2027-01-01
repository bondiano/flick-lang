//! Modules of fetched packages that earlier runs checked and lowered. A host
//! keeps them under a key of everything their checking depends on and
//! hands them back; a run takes their interfaces and IR instead of parsing
//! and checking their sources again.

#[cfg(feature = "native-project")]
use std::collections::{BTreeMap, BTreeSet, HashMap};
#[cfg(feature = "native-project")]
use std::hash::{DefaultHasher, Hash, Hasher};
#[cfg(feature = "native-project")]
use std::io::ErrorKind;
#[cfg(feature = "native-project")]
use std::mem;
#[cfg(feature = "native-project")]
use std::path::{Path, PathBuf};
#[cfg(feature = "native-project")]
use std::str;
#[cfg(feature = "native-project")]
use std::sync::Arc;

use super::{Compiled, Fresh, Loader};
#[cfg(feature = "native-project")]
use super::{Loaded, PackageCache, Root, Shared, Tree, Virtual, module_path};
#[cfg(feature = "native-project")]
use crate::diagnostics::{Diagnostic, Severity, codes};
#[cfg(feature = "native-project")]
use crate::iface::IFACE_VERSION;
#[cfg(feature = "native-project")]
use crate::implicit_packages::OFFICIAL_SOURCE_PACKAGES;
use crate::project::ModuleIr;
#[cfg(feature = "native-project")]
use crate::project::cache::Key;
#[cfg(feature = "native-project")]
use crate::project::packages::{Library, Packages};
#[cfg(feature = "native-project")]
use crate::project::{Host, Project};
#[cfg(feature = "native-project")]
use crate::query::Fingerprint;
#[cfg(feature = "native-project")]
use crate::source::Span;
#[cfg(feature = "native-project")]
use crate::source::{FileId, SourceMap};
#[cfg(feature = "native-project")]
use crate::{resolve, syntax};
#[cfg(feature = "native-project")]
pub use module::CachedModule;

#[cfg(feature = "native-project")]
mod module;

/// Without a project of packages no module is saved.
#[cfg(not(feature = "native-project"))]
#[derive(Clone)]
pub enum CachedModule {}

/// The saved modules a run may use.
#[derive(Default)]
pub(super) struct Precompiled {
    /// The key and source directory of each package that has one.
    #[cfg(feature = "native-project")]
    pub(super) packages: BTreeMap<String, (String, PathBuf)>,
    /// The saved modules by name, with their package.
    #[cfg(feature = "native-project")]
    pub(super) saved: BTreeMap<String, (String, CachedModule)>,
    /// The saved modules the run used, in the order it took them.
    #[cfg(feature = "native-project")]
    pub(super) used: Vec<String>,
    /// The packages whose plugin blocks tell the blocks of other modules
    /// something, which a saved module would no longer do.
    #[cfg(feature = "native-project")]
    pub(super) telling: BTreeSet<String>,
}

impl Precompiled {
    /// The lowered IR of a saved source-package module, if any.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(super) fn ir(&self, name: &str) -> Option<&ModuleIr> {
        #[cfg(feature = "native-project")]
        return self.saved.get(name).map(|(_, module)| module.ir());
        #[cfg(not(feature = "native-project"))]
        {
            let _ = name;
            None
        }
    }

    /// The fetched libraries of `packages` with their keys and saved modules. A
    /// library's key covers the compiler, what checking reads of the
    /// configuration of the project, its sources, the plugins its blocks may
    /// be of and the keys of the libraries it depends on. A `--rt` build
    /// keeps the configuration of the project, so the mode counts on its own.
    #[cfg(feature = "native-project")]
    pub(super) fn new(
        host: &dyn Host,
        packages: &Packages,
        project: &Project,
        cache: &PackageCache,
        stages_by_class: bool,
    ) -> Self {
        let libraries: HashMap<&str, _> = packages
            .libraries()
            .map(|(name, dir, library)| (name, (dir, library)))
            .collect();
        let config = format!(
            "{:?} {stages_by_class} {}",
            project.config.checked(),
            project.config.sql_dialect
        );
        let plugins = plugin_parts(host, packages, project);
        let mut keys: HashMap<String, Option<String>> = HashMap::new();
        let mut out = Precompiled::default();
        for (&name, (dir, library)) in &libraries {
            // the modules of an official package in a directory of the user are
            // kept one by one; its key is for the packages that depend on it
            let edited = OFFICIAL_SOURCE_PACKAGES.contains(&name) && library.checksum.is_none();
            if let Some(key) = key_of(name, &libraries, &config, &plugins, cache, &mut keys)
                && !edited
            {
                out.packages
                    .insert(name.to_owned(), (key, dir.to_path_buf()));
            }
        }
        for (package, (key, _)) in &out.packages {
            for module in (cache.saved)(key).unwrap_or_default() {
                out.saved
                    .insert(module.name.clone(), (package.clone(), module));
            }
        }
        out
    }

    /// The digest of the interface of the saved module `name`.
    #[cfg(feature = "native-project")]
    pub(super) fn digest_of(&self, name: &str) -> Option<Fingerprint> {
        self.saved.get(name).map(|(_, module)| module.digest)
    }

    /// The package of the saved module `name`.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(super) fn package_of(&self, name: &str) -> Option<&str> {
        #[cfg(feature = "native-project")]
        return self.saved.get(name).map(|(package, _)| package.as_str());
        #[cfg(not(feature = "native-project"))]
        {
            let _ = name;
            None
        }
    }

    /// Source file path of a saved package module on disk, if known.
    #[cfg(all(feature = "ide", feature = "native-project"))]
    pub(super) fn saved_path(&self, name: &str) -> Option<PathBuf> {
        let (package, module) = self.saved.get(name)?;
        let (_, dir) = self.packages.get(package)?;
        Some(dir.join(&module.path))
    }

    /// Whether the modules under `root` are saved under a key.
    #[cfg(feature = "native-project")]
    pub(super) fn saves(&self, root: &Root) -> bool {
        matches!(root, Root::Package(name) if self.packages.contains_key(name))
    }

    /// Whether the saved module `name` belongs to the package in `dir`.
    #[cfg(feature = "native-project")]
    fn covers(&self, dir: &Path, name: &str) -> bool {
        self.saved.get(name).is_some_and(|(package, _)| {
            self.packages
                .get(package)
                .is_some_and(|(_, at)| at.as_path() == dir)
        })
    }

    #[cfg(feature = "native-project")]
    /// What to save after a clean run: for each package with a module the
    /// run compiled from source, its saved modules and those.
    pub(super) fn fresh(
        &self,
        compiled: &[Compiled],
        sources: &SourceMap,
        unsaved: &[&str],
    ) -> Vec<Fresh> {
        let mut by_package: BTreeMap<&str, BTreeMap<String, CachedModule>> = BTreeMap::new();
        for c in compiled {
            let Some(package) = c.package.as_deref().filter(|p| !unsaved.contains(p)) else {
                continue;
            };
            let Some((_, dir)) = self.packages.get(package) else {
                continue;
            };
            if let Some(module) = CachedModule::of(c, dir, &sources.get(c.file).text) {
                by_package
                    .entry(package)
                    .or_default()
                    .insert(module.name.clone(), module);
            }
        }
        by_package
            .into_iter()
            .map(|(package, mut modules)| {
                for (owner, module) in self.saved.values() {
                    if owner == package {
                        modules
                            .entry(module.name.clone())
                            .or_insert_with(|| module.clone());
                    }
                }
                Fresh {
                    key: self.packages[package].0.clone(),
                    modules: modules.into_values().collect(),
                }
            })
            .collect()
    }
}

/// What the blocks of each package with a plugin depend on besides their
/// text: its component and what of it the project turns off.
#[cfg(feature = "native-project")]
fn plugin_parts<'p>(
    host: &dyn Host,
    packages: &'p Packages,
    project: &Project,
) -> HashMap<&'p str, Vec<u8>> {
    (packages.plugin_candidates())
        .filter_map(|(name, component)| {
            let mut parts = host.read(component?).unwrap_or_default();
            if let Some(grants) = project.config.plugins.get(name) {
                parts.extend(format!("{:?}", grants.disable).bytes());
            }
            Some((name, parts))
        })
        .collect()
}

/// The key of library `name`, once for each library; `None` when its
/// sources or a library it depends on cannot be identified.
#[cfg(feature = "native-project")]
fn key_of(
    name: &str,
    libraries: &HashMap<&str, (&Path, &Library)>,
    config: &str,
    plugins: &HashMap<&str, Vec<u8>>,
    cache: &PackageCache,
    keys: &mut HashMap<String, Option<String>>,
) -> Option<String> {
    if let Some(known) = keys.get(name) {
        return known.clone();
    }
    // a cycle of libraries gets no key
    keys.insert(name.to_owned(), None);
    let &(dir, library) = libraries.get(name)?;
    let mut key = Key::default();
    // Hosts may reuse their salt across compiler builds. Embedded IR semantics
    // and interface layout must invalidate saved modules independently of it.
    key.add("iface-version", IFACE_VERSION.to_le_bytes());
    key.add("ir-version", flick_ir::VERSION);
    key.add("salt", cache.salt);
    key.add("config", config);
    key.add("name", name);
    if let Some(origin) = &library.origin {
        key.add("locked origin", origin.as_bytes());
    }
    key.add(
        "sources",
        (cache.identity)(name, dir, library.checksum.as_deref())?,
    );
    for declared in library.declares.iter().map(String::as_str).chain([name]) {
        if let Some(plugin) = plugins.get(declared) {
            key.add(format!("plugin {declared}"), plugin.clone());
        }
    }
    let mut locked = library.origin.is_some() && library.checksum.is_some();
    for dependency in &library.dependencies {
        let found = key_of(dependency, libraries, config, plugins, cache, keys)?;
        locked &= found.starts_with("locked-v1-");
        key.add(format!("dependency {dependency}"), found);
    }
    let domain = if locked { "locked-v1" } else { "local-v1" };
    let key = format!("{domain}-{}", key.sha256());
    keys.insert(name.to_owned(), Some(key.clone()));
    Some(key)
}

#[cfg(feature = "native-project")]
/// The hash of a source text; saved modules are only read by the binary
/// that saved them, whose hasher does not change.
fn hash(text: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    text.hash(&mut hasher);
    hasher.finish()
}

impl Loader<'_> {
    /// Uses the saved module `name` of the package in `dir`, and what it
    /// imports, instead of loading their sources; false when none is saved.
    #[cfg(feature = "native-project")]
    pub(super) fn use_saved(&mut self, dir: &Path, name: &str) -> bool {
        if !self.precompiled.covers(dir, name) {
            return false;
        }
        if self.from_packages.contains_key(name) || self.by_name.contains_key(name) {
            return true;
        }
        if self.restore_template(name) {
            return true;
        }
        let (_, module) = &self.precompiled.saved[name];
        let imports = module.imports.clone();
        let interface = Shared::Counted(module.interface.clone());
        self.from_packages.insert(name.to_owned(), interface);
        self.precompiled.used.push(name.to_owned());
        for import in imports {
            self.find_in_packages(&import);
        }
        true
    }

    /// Finds `name`, imported by a saved module, as a module of a source
    /// package or a built-in one.
    #[cfg(feature = "native-project")]
    fn find_in_packages(&mut self, name: &str) {
        if self.by_name.contains_key(name) || self.from_packages.contains_key(name) {
            return;
        }
        for dir in self.sources_of(name) {
            if !self.use_saved(&dir, name) {
                let _ = self.load(&dir.join(module_path(name)));
            }
        }
        if !self.by_name.contains_key(name)
            && !self.from_packages.contains_key(name)
            && let Some(builtin) = self.built_in_interface(name)
        {
            (self.from_packages).insert(name.to_owned(), Shared::BuiltIn(builtin));
        }
    }

    /// What to save of the modules of source packages in `compiled`, when
    /// `save`; a build or environment preflight also compiles the saved modules
    /// it used, and when all are `clear` only looks at their files.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(super) fn finish_packages(
        &mut self,
        compiled: &mut Vec<Compiled>,
        keep_saved_ir: bool,
        clear: bool,
        save: bool,
    ) -> Vec<Fresh> {
        // without a project of packages nothing is saved: the browser build
        // carries none of the serialization of the IR
        #[cfg(not(feature = "native-project"))]
        let _ = (compiled, keep_saved_ir, clear, save);
        #[cfg(not(feature = "native-project"))]
        return Vec::new();
        #[cfg(feature = "native-project")]
        {
            let fresh = if save {
                // A saved module tells plugins nothing, its key has no file
                // of another language, nor the target `@native` depends on.
                let unsaved: Vec<&str> = (self.modules.iter())
                    .filter_map(|m| match &m.root {
                        Root::Package(name) => Some((m, name)),
                        _ => None,
                    })
                    .filter(|(m, name)| {
                        m.loader.is_some()
                            || self.precompiled.telling.contains(*name)
                            || m.has_native_override()
                    })
                    .map(|(_, name)| name.as_str())
                    .collect();
                self.precompiled.fresh(compiled, self.sources, &unsaved)
            } else {
                Vec::new()
            };
            // A build or selected target/environment checks reachable uses in
            // package bodies, including bodies reused from an earlier check.
            if keep_saved_ir && clear {
                for name in mem::take(&mut self.precompiled.used) {
                    self.saved_file(&name);
                }
            } else if keep_saved_ir {
                let saved = self.saved_compiled();
                compiled.extend(saved);
            }
            // One order whether a package was checked or taken as saved: a
            // program and the keys of its units follow it.
            compiled.sort_by_cached_key(|m| m.package.as_ref().map(|_| m.name.clone()));
            fresh
        }
    }

    /// The file of a saved module, which has to be the text that it was
    /// checked from; adds what is wrong with it to the diagnostics.
    #[cfg(feature = "native-project")]
    fn saved_file(&mut self, name: &str) -> Option<(PathBuf, FileId)> {
        let (package, module) = &self.precompiled.saved[name];
        let dir = &self.precompiled.packages[package].1;
        let path = dir.join(&module.path);
        let bytes = match (self.host.read(&path), &module.source_text) {
            (Ok(bytes), _) => bytes,
            (Err(err), Some(text)) if err.kind() == ErrorKind::NotFound => text.clone().into(),
            (Err(err), _) => {
                let message = format!("cannot read `{}`: {err}", self.host.display(&path));
                self.diagnostics
                    .push(Diagnostic::new(codes::P001, Severity::Error, message));
                return None;
            }
        };
        let (file, _) = self.sources.add_bytes(self.host.display(&path), bytes);
        // spans into another text would point past it
        if hash(&self.sources.get(file).text) != module.source {
            self.diagnostics
                .push(package_changed(&self.host.display(&path)));
            return None;
        }
        Some((path, file))
    }

    #[cfg(feature = "native-project")]
    /// The saved modules the run used, compiled: each in its file again,
    /// which a source map points into.
    fn saved_compiled(&mut self) -> Vec<Compiled> {
        let used = mem::take(&mut self.precompiled.used);
        let mut out = Vec::new();
        for name in used {
            let Some((path, file)) = self.saved_file(&name) else {
                continue;
            };
            let (package, module) = &self.precompiled.saved[&name];
            out.push(Compiled {
                name: module.name.clone(),
                path,
                file,
                test: false,
                package: Some(package.clone()),
                imports: module.imports.clone(),
                ir: module.ir_in(file),
                declarations: module.declarations.clone(),
                interface: module.interface.clone(),
                expansion: None,
                projections: module.projections.clone(),
                #[cfg(not(slim))]
                parse: None,
                #[cfg(not(slim))]
                syntax: None,
            });
        }
        out
    }
}

#[cfg(feature = "native-project")]
include!("precompiled_templates.rs");
