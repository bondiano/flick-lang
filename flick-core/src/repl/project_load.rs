//! Project loading, `:load <file>`, and `:module <M>` support on [`Session`].

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::Session;
use super::project_scope::build_private_view;
use super::reload::ProjectRevision;
use super::search::ModuleOrigin;
pub(super) use super::session_host::SessionHost;
use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::Interface;
use crate::ir;
#[cfg(feature = "native-project")]
use crate::project::host_std;
use crate::project::{Compilation, Host, Project, normalize};
use crate::source::{FileId, SourceMap};
use crate::types::written;

/// Checked state kept in [`Session`] for one loaded project or `:load`ed module.
#[derive(Debug, Clone)]
pub(super) struct LoadedModuleState {
    pub(super) name: String,
    pub(super) path: PathBuf,
    pub(super) file: FileId,
    pub(super) package: Option<String>,
    /// True when registered from an attached VM process without local `.fl` files.
    pub(super) attached: bool,
    /// Exported interface (normal visibility).
    pub(super) interface: Interface,
    /// Full top-level declarations (including non-exported bindings).
    pub(super) declarations: Arc<Interface>,
    /// Merged public + private interface visible when `:module <M>` focuses this module.
    pub(super) private_view: Interface,
    pub(super) ir: Arc<ir::Module>,
}

/// Checked project compilation staged before runtime initialization commits it.
pub struct PreparedProject {
    pub compilation: Compilation,
    pub diagnostics: Vec<Diagnostic>,
    pub module_names: Vec<String>,
    roots: Vec<PathBuf>,
}

/// Result of loading a project's source files into a [`Session`].
pub struct LoadedProject {
    pub compilation: Compilation,
    pub diagnostics: Vec<Diagnostic>,
    pub module_names: Vec<String>,
    pub revision: ProjectRevision,
}

/// Checked standalone `.fl` file staged before runtime initialization commits it.
pub struct PreparedFile {
    pub module: String,
    pub path: PathBuf,
    pub compilation: Compilation,
    pub diagnostics: Vec<Diagnostic>,
    pub was_loaded: bool,
}

/// Result of loading one `.fl` file into a [`Session`] via `:load`.
pub struct LoadedFile {
    pub module: String,
    pub path: PathBuf,
    pub compilation: Compilation,
    pub diagnostics: Vec<Diagnostic>,
    pub was_loaded: bool,
    pub revision: ProjectRevision,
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
        session.attach_project(project, sources, host);
        session
    }

    /// Backs a session with `project`, its manifest among `sources`, read
    /// through `host`, as [`Self::with_project`] does, keeping the target it
    /// was made for: its phrases see the packages the manifest declares.
    pub fn attach_project(
        &mut self,
        project: Project,
        sources: SourceMap,
        host: Arc<dyn Host + Send + Sync>,
    ) {
        self.project = project;
        self.sources = sources;
        self.external_host = Some(host);
        self.has_external_project = true;
    }

    /// Creates an empty session backed by `host` (for standalone `:load <file>`
    /// outside any Flick project).
    #[must_use]
    pub fn with_host(host: Arc<dyn Host + Send + Sync>, target: impl Into<String>) -> Self {
        let mut session = Self::with_target(target);
        session.attach_host(host);
        session
    }

    /// Backs a session outside any project with `host`, as [`Self::with_host`]
    /// does, keeping the target it was made for.
    pub fn attach_host(&mut self, host: Arc<dyn Host + Send + Sync>) {
        // phrases see the graph of a run without a manifest, as `:load` does
        #[cfg(feature = "native-project")]
        (self.project.config.dependencies).extend(host_std(host.as_ref()));
        self.external_host = Some(host);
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

    /// Current accepted revision of loaded project and `:load`ed modules.
    ///
    /// Returns [`ProjectRevision::NONE`] (`0`) before any project or file has
    /// been accepted.
    #[must_use]
    pub const fn project_revision(&self) -> ProjectRevision {
        self.project_revision
    }

    /// Sets the current project revision (used when carrying a monotonic
    /// revision onto a freshly rebuilt session during full reload).
    pub fn set_project_revision(&mut self, revision: ProjectRevision) {
        self.project_revision = revision;
    }

    /// Updates the tracked project source roots after an accepted reload.
    pub fn set_project_roots(&mut self, roots: &[PathBuf]) {
        self.project_roots = roots.iter().map(|p| normalize(p)).collect();
    }

    /// All tracked source file paths (project roots, `:load`ed and test files).
    #[must_use]
    pub fn tracked_file_paths(&self) -> Vec<PathBuf> {
        let mut all = BTreeSet::new();
        for p in &self.project_roots {
            all.insert(p.clone());
        }
        for p in self.loaded_files.iter().chain(&self.test_roots) {
            all.insert(p.clone());
        }
        for m in self.loaded_modules.values() {
            if m.package.is_none() && !m.attached {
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

    /// Returns the [`crate::project::ModuleCache`] explain reasons from the most recent reload/check.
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
        let id = self.module_id(raw);
        let raw = id.as_deref().unwrap_or(raw);
        if !self.loaded_modules.contains_key(raw) {
            return Err(format!(
                "module `{raw}` is not loaded in this session (use `:load <file>` or `:browse`)"
            ));
        }
        let target = raw.to_owned();
        self.active_module = Some(target.clone());
        self.rebuild_extra_interfaces();
        Ok(Some(written(&target).into_owned()))
    }

    /// Compiles `roots` without committing them into [`Session::loaded_modules`]
    /// or advancing [`Session::project_revision`], so runtimes can initialize
    /// modules before publishing the revision via [`Session::commit_prepared_project`].
    pub fn prepare_project_files(
        &mut self,
        roots: &[PathBuf],
    ) -> Result<PreparedProject, Vec<Diagnostic>> {
        let normalized_roots: Vec<PathBuf> = roots.iter().map(|p| normalize(p)).collect();
        if normalized_roots.is_empty() {
            return Ok(PreparedProject {
                compilation: Compilation::default(),
                diagnostics: Vec::new(),
                module_names: Vec::new(),
                roots: normalized_roots,
            });
        }
        self.cache.explain(true);
        let (diagnostics, compilation) = self.compile_roots(&normalized_roots, true, false);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return Err(diagnostics);
        }
        let mut module_names: Vec<String> = compilation
            .modules
            .iter()
            .filter(|m| !m.name.starts_with("Repl.") && !m.test)
            .map(|m| m.name.clone())
            .collect();
        module_names.sort();
        module_names.dedup();
        Ok(PreparedProject {
            compilation,
            diagnostics,
            module_names,
            roots: normalized_roots,
        })
    }

    /// Commits a [`PreparedProject`] into this session, advancing
    /// [`Session::project_revision`] when at least one project root is loaded.
    pub fn commit_prepared_project(&mut self, prepared: PreparedProject) -> LoadedProject {
        if prepared.roots.is_empty() {
            self.project_roots.clear();
            return LoadedProject {
                compilation: prepared.compilation,
                diagnostics: prepared.diagnostics,
                module_names: Vec::new(),
                revision: self.project_revision,
            };
        }
        self.project_roots = prepared.roots;
        let revision = self.commit_loaded_compilation(&prepared.compilation);
        let module_names = self.loaded_module_names();
        LoadedProject {
            compilation: prepared.compilation,
            diagnostics: prepared.diagnostics,
            module_names,
            revision,
        }
    }

    /// Compiles and loads `roots` (a project's source files and transitive
    /// dependencies) through the ordinary project pipeline.
    pub fn load_project_files(
        &mut self,
        roots: &[PathBuf],
    ) -> Result<LoadedProject, Vec<Diagnostic>> {
        let prepared = self.prepare_project_files(roots)?;
        Ok(self.commit_prepared_project(prepared))
    }

    /// Checks a standalone `.fl` file without committing it into the session
    /// yet, so runtimes can initialize its definitions before calling
    /// [`Session::commit_prepared_file`].
    pub fn prepare_load_file(&mut self, path: &Path) -> Result<PreparedFile, Vec<Diagnostic>> {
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
        Ok(PreparedFile {
            module: target_mod,
            path: normalized,
            compilation,
            diagnostics,
            was_loaded,
        })
    }

    /// Commits a [`PreparedFile`] into this session and advances
    /// [`Session::project_revision`].
    pub fn commit_prepared_file(&mut self, prepared: PreparedFile) -> LoadedFile {
        if !self.loaded_files.contains(&prepared.path)
            && !self.project_roots.contains(&prepared.path)
        {
            self.loaded_files.push(prepared.path.clone());
        }
        let revision = self.commit_loaded_compilation(&prepared.compilation);
        LoadedFile {
            module: prepared.module,
            path: prepared.path,
            compilation: prepared.compilation,
            diagnostics: prepared.diagnostics,
            was_loaded: prepared.was_loaded,
            revision,
        }
    }

    /// Checks and loads a single `.fl` file into the live session (`:load <file>`).
    /// On error, the session keeps its previous loaded state.
    pub fn load_file(&mut self, path: &Path) -> Result<LoadedFile, Vec<Diagnostic>> {
        let prepared = self.prepare_load_file(path)?;
        Ok(self.commit_prepared_file(prepared))
    }

    /// Commits a clean project/file [`Compilation`] into [`Session::loaded_modules`],
    /// updates open imports and search/completion interfaces, and advances
    /// [`Session::project_revision`] by one.
    pub fn commit_loaded_compilation(&mut self, compilation: &Compilation) -> ProjectRevision {
        self.last_failed_reload_fingerprint = None;
        // `:test --affected` reads it; the browser runs no tests
        #[cfg(not(target_arch = "wasm32"))]
        self.record_change(compilation);
        for compiled in &compilation.modules {
            if compiled.name.starts_with("Repl.") || compiled.test {
                continue;
            }
            self.forget_redefinitions(&compiled.name);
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
                    attached: false,
                    interface: (*compiled.interface).clone(),
                    declarations: Arc::clone(&compiled.declarations),
                    private_view: view,
                    ir: Arc::clone(&compiled.ir),
                },
            );
        }
        self.pin_tests();
        self.rebuild_extra_interfaces();
        self.project_revision = self.project_revision.next();
        self.project_revision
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
            buffer: None,
            source_root: self.project.source_root(),
            external: self.external_host.as_deref(),
            packages: self.selected_packages(),
            package_selection: (!self.has_external_project).then_some(self.package_selection),
        }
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
