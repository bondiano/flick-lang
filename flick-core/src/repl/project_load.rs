//! Project loading, `:load <file>`, and `:module <M>` support on [`Session`].

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, ErrorKind};
use std::mem;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::project_scope::build_private_view;
use super::search::ModuleOrigin;
use super::{ROOT, Session};
use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::Interface;
use crate::ir;
use crate::plugin::Expander;
use crate::plugin::reach::Outside;
#[cfg(feature = "native-project")]
use crate::project::Foreign;
#[cfg(not(target_arch = "wasm32"))]
use crate::project::ResolvedEnvironment;
#[cfg(not(target_arch = "wasm32"))]
use crate::project::config::BackendEnvironment;
#[cfg(feature = "native-project")]
use crate::project::target::Wanted;
use crate::project::{
    BackendTags, Compilation, Host, ModuleCache, Project, TargetOverride, compile_for, module_name,
    normalize,
};
use crate::source::{FileId, SourceMap};

/// Checked state kept in [`Session`] for one loaded project or `:load`ed module.
#[derive(Debug, Clone)]
pub(super) struct LoadedModuleState {
    pub(super) name: String,
    pub(super) path: PathBuf,
    pub(super) file: FileId,
    pub(super) package: Option<String>,
    /// Exported interface (normal visibility).
    pub(super) interface: Interface,
    /// Full top-level declarations (including non-exported bindings).
    pub(super) declarations: Arc<Interface>,
    /// Merged public + private interface visible when `:module <M>` focuses this module.
    pub(super) private_view: Interface,
    pub(super) ir: Arc<ir::Module>,
}

/// Result of loading a project's source files into a [`Session`].
pub struct LoadedProject {
    pub compilation: Compilation,
    pub diagnostics: Vec<Diagnostic>,
    pub module_names: Vec<String>,
}

/// Result of loading one `.fl` file into a [`Session`] via `:load`.
pub struct LoadedFile {
    pub module: String,
    pub path: PathBuf,
    pub compilation: Compilation,
    pub diagnostics: Vec<Diagnostic>,
    pub was_loaded: bool,
}

/// Overlay [`Host`] serving synthetic `Repl.*` files from memory first and
/// delegating project files, dependencies, and plugins to an optional external host.
pub(super) struct SessionHost<'a> {
    pub(super) files: &'a BTreeMap<PathBuf, String>,
    pub(super) pinned: Option<&'a BTreeMap<PathBuf, String>>,
    pub(super) source_root: PathBuf,
    pub(super) external: Option<&'a (dyn Host + Send + Sync)>,
}

impl Host for SessionHost<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if let Some(text) = self.files.get(path) {
            return Ok(text.as_bytes().to_vec());
        }
        if let Some(pinned) = self.pinned
            && let Some(text) = pinned.get(&normalize(path))
        {
            return Ok(text.as_bytes().to_vec());
        }
        if let Some(ext) = self.external {
            return ext.read(path);
        }
        Err(ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        if self.files.contains_key(path) {
            return path
                .strip_prefix(&self.source_root)
                .or_else(|_| path.strip_prefix(ROOT))
                .unwrap_or(path)
                .display()
                .to_string();
        }
        if let Some(ext) = self.external {
            return ext.display(path);
        }
        path.strip_prefix(ROOT)
            .unwrap_or(path)
            .display()
            .to_string()
    }

    fn plugin(&self, package: &str, component: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        match self.external {
            Some(ext) => ext.plugin(package, component),
            None => Err(format!("no dependency provides plugin \"{package}\"")),
        }
    }

    fn cached(&self, key: &[u8]) -> Option<Vec<u8>> {
        self.external.and_then(|ext| ext.cached(key))
    }

    fn save(&self, key: &[u8], value: &[u8]) {
        if let Some(ext) = self.external {
            ext.save(key, value);
        }
    }

    fn outside(&self) -> Option<Arc<dyn Outside>> {
        self.external.and_then(Host::outside)
    }

    #[cfg(feature = "native-project")]
    fn foreign(&self, project: &Project) -> Foreign {
        self.external
            .map_or_else(Foreign::default, |ext| ext.foreign(project))
    }

    #[cfg(feature = "native-project")]
    fn verify(&self, project: &Project, wanted: &[Wanted]) -> Vec<Diagnostic> {
        self.external
            .map_or_else(Vec::new, |ext| ext.verify(project, wanted))
    }

    #[cfg(feature = "native-project")]
    fn stages_by_class(&self, project: &Project) -> bool {
        self.external.is_none_or(|ext| ext.stages_by_class(project))
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn handles_service(
        &self,
        project: &Project,
        environment: &BackendEnvironment,
        service: &str,
    ) -> Option<bool> {
        self.external
            .and_then(|ext| ext.handles_service(project, environment, service))
    }

    fn backend_tags(&self, project: &Project) -> Vec<BackendTags> {
        self.external
            .map_or_else(Vec::new, |ext| ext.backend_tags(project))
    }

    fn loads_backends(&self) -> bool {
        self.external.is_some_and(Host::loads_backends)
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn check_target(
        &self,
        project: &Project,
        compilation: &Compilation,
        sources: &SourceMap,
        environment: &ResolvedEnvironment,
        stages_by_class: bool,
    ) -> Vec<Diagnostic> {
        self.external.map_or_else(Vec::new, |ext| {
            ext.check_target(project, compilation, sources, environment, stages_by_class)
        })
    }
}

impl Session {
    /// Creates a REPL session backed by an external Flick [`Project`] and [`Host`],
    /// targeting `target` (typically `"vm"`).
    #[must_use]
    pub fn with_project(
        project: Project,
        sources: SourceMap,
        host: Arc<dyn Host + Send + Sync>,
        target: impl Into<String>,
    ) -> Self {
        let mut session = Self::with_target(target);
        session.project = project;
        session.sources = sources;
        session.external_host = Some(host);
        session.has_external_project = true;
        session
    }

    /// Creates an empty session backed by `host` (for standalone `:load <file>`
    /// outside any Flick project).
    #[must_use]
    pub fn with_host(host: Arc<dyn Host + Send + Sync>, target: impl Into<String>) -> Self {
        let mut session = Self::with_target(target);
        session.external_host = Some(host);
        session
    }

    /// Returns the virtual path for synthetic REPL module `module` (e.g. `Repl.P1`).
    #[must_use]
    pub(super) fn repl_module_path(&self, module: &str) -> PathBuf {
        let rel = format!("{}.fl", module.replace('.', "/"));
        normalize(&self.project.source_root().join(rel))
    }

    /// Returns the active [`Project`] associated with this session.
    #[must_use]
    pub fn project(&self) -> &Project {
        &self.project
    }

    /// Whether this session was opened inside a real external Flick project.
    #[must_use]
    pub const fn has_external_project(&self) -> bool {
        self.has_external_project
    }

    /// Names of all project and `:load`ed modules currently loaded in this session.
    #[must_use]
    pub fn loaded_module_names(&self) -> Vec<String> {
        self.loaded_modules.keys().cloned().collect()
    }

    /// All tracked source file paths (project roots + `:load`ed files).
    #[must_use]
    pub fn tracked_file_paths(&self) -> Vec<PathBuf> {
        let mut all = BTreeSet::new();
        for p in &self.project_roots {
            all.insert(p.clone());
        }
        for p in &self.loaded_files {
            all.insert(p.clone());
        }
        for m in self.loaded_modules.values() {
            if m.package.is_none() {
                all.insert(m.path.clone());
            }
        }
        all.into_iter().collect()
    }

    /// The module currently focused via `:module <M>`, if any.
    #[must_use]
    pub fn active_module(&self) -> Option<&str> {
        self.active_module.as_deref()
    }

    /// Returns the [`ModuleCache`] explain reasons from the most recent reload/check.
    #[must_use]
    pub fn last_cache_reasons(&self) -> Vec<(String, String)> {
        self.cache.reasons()
    }

    /// Focuses `module` via `:module <M>` (bringing its non-exported names into
    /// scope for read-only exploration), or clears focus with `None` / `"-"` / `"Repl"`.
    pub fn set_active_module(&mut self, module: Option<&str>) -> Result<Option<String>, String> {
        let Some(raw) = module.map(str::trim).filter(|s| !s.is_empty()) else {
            self.active_module = None;
            self.rebuild_extra_interfaces();
            return Ok(None);
        };
        if raw == "-" || raw == "Repl" {
            self.active_module = None;
            self.rebuild_extra_interfaces();
            return Ok(None);
        }
        if !self.loaded_modules.contains_key(raw) {
            return Err(format!(
                "module `{raw}` is not loaded in this session (use `:load <file>` or `:browse`)"
            ));
        }
        let target = raw.to_owned();
        self.active_module = Some(target.clone());
        self.rebuild_extra_interfaces();
        Ok(Some(target))
    }

    /// Compiles and loads `roots` (a project's source files and transitive
    /// dependencies) through the ordinary project pipeline.
    pub fn load_project_files(
        &mut self,
        roots: &[PathBuf],
    ) -> Result<LoadedProject, Vec<Diagnostic>> {
        let normalized_roots: Vec<PathBuf> = roots.iter().map(|p| normalize(p)).collect();
        if normalized_roots.is_empty() {
            self.project_roots.clear();
            return Ok(LoadedProject {
                compilation: Compilation::default(),
                diagnostics: Vec::new(),
                module_names: Vec::new(),
            });
        }
        self.cache.explain(true);
        let (diagnostics, compilation) = self.compile_roots(&normalized_roots, true, false);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return Err(diagnostics);
        }
        self.project_roots = normalized_roots;
        self.commit_loaded_compilation(&compilation);
        let module_names = self.loaded_module_names();
        Ok(LoadedProject {
            compilation,
            diagnostics,
            module_names,
        })
    }

    /// Checks and loads a single `.fl` file into the live session (`:load <file>`).
    /// On error, the session keeps its previous loaded state.
    pub fn load_file(&mut self, path: &Path) -> Result<LoadedFile, Vec<Diagnostic>> {
        let normalized = normalize(path);
        let mut roots = self.tracked_roots();
        if !roots.contains(&normalized) {
            roots.push(normalized.clone());
        }
        self.cache.explain(true);
        let (diagnostics, compilation) = self.compile_roots(&roots, true, false);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return Err(diagnostics);
        }
        let target_mod = compilation
            .modules
            .iter()
            .find(|m| normalize(&m.path) == normalized)
            .map(|m| m.name.clone())
            .ok_or_else(|| {
                let file = self.sources.add(normalized.display().to_string(), "");
                vec![self.input_error(
                    file,
                    format!("file `{}` did not produce a Flick module", path.display()),
                )]
            })?;
        let was_loaded = self.loaded_modules.contains_key(&target_mod);
        if !self.loaded_files.contains(&normalized) && !self.project_roots.contains(&normalized) {
            self.loaded_files.push(normalized.clone());
        }
        self.commit_loaded_compilation(&compilation);
        Ok(LoadedFile {
            module: target_mod,
            path: normalized,
            compilation,
            diagnostics,
            was_loaded,
        })
    }

    /// Commits a clean project/file [`Compilation`] into [`Session::loaded_modules`]
    /// and updates open imports and search/completion interfaces.
    pub fn commit_loaded_compilation(&mut self, compilation: &Compilation) {
        self.last_failed_reload_fingerprint = None;
        for compiled in &compilation.modules {
            if compiled.name.starts_with("Repl.") || compiled.test {
                continue;
            }
            let norm_path = normalize(&compiled.path);
            let source_text = self.sources.get(compiled.file).text.clone();
            self.pinned_modules.insert(norm_path.clone(), source_text);
            let view = build_private_view(&compiled.interface, &compiled.declarations);
            self.loaded_modules.insert(
                compiled.name.clone(),
                LoadedModuleState {
                    name: compiled.name.clone(),
                    path: norm_path,
                    file: compiled.file,
                    package: compiled.package.clone(),
                    interface: compiled.interface.clone(),
                    declarations: Arc::clone(&compiled.declarations),
                    private_view: view,
                    ir: Arc::clone(&compiled.ir),
                },
            );
        }
        self.rebuild_extra_interfaces();
    }

    pub(super) fn tracked_roots(&self) -> Vec<PathBuf> {
        let mut roots = Vec::with_capacity(self.project_roots.len() + self.loaded_files.len());
        for p in &self.project_roots {
            if !roots.contains(p) {
                roots.push(p.clone());
            }
        }
        for p in &self.loaded_files {
            if !roots.contains(p) {
                roots.push(p.clone());
            }
        }
        roots
    }

    pub(super) fn session_host(&self) -> SessionHost<'_> {
        SessionHost {
            files: &self.files,
            pinned: None,
            source_root: self.project.source_root(),
            external: self.external_host.as_deref(),
        }
    }

    pub(super) fn effective_target(
        &self,
        current_repl_module: Option<&str>,
    ) -> Option<TargetOverride> {
        let mut access = self.focused_phrases.clone();
        if let (Some(repl_mod), Some(focus)) = (current_repl_module, self.active_module.as_ref()) {
            access.insert(repl_mod.to_owned(), focus.clone());
        }
        match (&self.target, access.is_empty()) {
            (Some(base), _) => {
                let mut ov = base.clone();
                ov.repl_private_access = access;
                Some(ov)
            }
            (None, false) => Some(TargetOverride {
                repl_private_access: access,
                ..TargetOverride::default()
            }),
            (None, true) => None,
        }
    }

    pub(super) fn compile_roots(
        &mut self,
        roots: &[PathBuf],
        use_session_cache: bool,
        use_pinned: bool,
    ) -> (Vec<Diagnostic>, Compilation) {
        if use_session_cache {
            let mut cache = mem::take(&mut self.cache);
            let out = self.compile_roots_with(roots, None, &mut cache, use_pinned);
            self.cache = cache;
            out
        } else {
            let mut local_cache = ModuleCache::default();
            self.compile_roots_with(roots, None, &mut local_cache, use_pinned)
        }
    }

    pub(super) fn compile_roots_with(
        &mut self,
        roots: &[PathBuf],
        target_override: Option<&TargetOverride>,
        cache: &mut ModuleCache,
        use_pinned: bool,
    ) -> (Vec<Diagnostic>, Compilation) {
        let current_repl_mod = roots
            .first()
            .filter(|r| self.files.contains_key(*r))
            .and_then(|r| {
                let rel = r
                    .strip_prefix(self.project.source_root())
                    .or_else(|_| r.strip_prefix(ROOT))
                    .ok()?;
                module_name(rel)
            });
        let target = match target_override {
            Some(ov) => {
                let mut cloned = ov.clone();
                if cloned.repl_private_access.is_empty() {
                    cloned.repl_private_access.clone_from(&self.focused_phrases);
                    if let (Some(repl_mod), Some(focus)) =
                        (current_repl_mod.as_deref(), self.active_module.as_ref())
                    {
                        cloned
                            .repl_private_access
                            .insert(repl_mod.to_owned(), focus.clone());
                    }
                }
                Some(cloned)
            }
            None => self.effective_target(current_repl_mod.as_deref()),
        };
        let host = SessionHost {
            files: &self.files,
            pinned: use_pinned.then_some(&self.pinned_modules),
            source_root: self.project.source_root(),
            external: self.external_host.as_deref(),
        };
        let project = if self.has_external_project || self.external_host.is_none() {
            Some(&self.project)
        } else {
            roots
                .iter()
                .any(|r| self.files.contains_key(r))
                .then_some(&self.project)
        };
        let (diagnostics, compilation, _) = compile_for(
            &host,
            &mut self.sources,
            project,
            roots,
            None,
            target.as_ref(),
            Some(cache),
        );
        (diagnostics, compilation)
    }

    /// Returns the visible interface for a loaded project/`:load`ed module
    /// (including private declarations when focused by `:module <M>`).
    pub(super) fn loaded_module_interface(&self, module: &str) -> Option<&Interface> {
        let state = self.loaded_modules.get(module)?;
        if self.active_module.as_deref() == Some(module) {
            Some(&state.private_view)
        } else {
            Some(&state.interface)
        }
    }

    /// Returns the loaded source text for a project/`:load`ed module, if present.
    pub(super) fn loaded_module_source(&self, module: &str) -> Option<&str> {
        let state = self.loaded_modules.get(module)?;
        Some(self.sources.get(state.file).text.as_str())
    }

    pub(super) fn rebuild_extra_interfaces(&mut self) {
        let active = self.active_module.as_deref();
        let mut next: Vec<(Interface, ModuleOrigin)> = self
            .extra_interfaces
            .iter()
            .filter(|(iface, _)| !self.loaded_modules.contains_key(&iface.module))
            .cloned()
            .collect();
        for state in self.loaded_modules.values() {
            let iface = if active == Some(state.name.as_str()) {
                state.private_view.clone()
            } else {
                state.interface.clone()
            };
            let origin = if state.package.is_some() {
                ModuleOrigin::Dependency
            } else {
                ModuleOrigin::Project
            };
            next.push((iface, origin));
        }
        self.extra_interfaces = next;
    }
}
