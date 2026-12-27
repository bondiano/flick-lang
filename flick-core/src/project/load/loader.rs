use std::mem;
use std::sync::Arc;

use super::{
    Diagnostic, Edit, Loaded, Loader, ModuleSyntax, Path, PathBuf, Root, Severity, Span, codes,
    expected_name, io, module_path,
};
use crate::clock::{micros, timed};
use crate::implicit_packages::STD;
use crate::project::{COMPANION, COMPANIONS, PackageSelection, companion_module, companion_of};
use crate::resolve::{self, Header, Import, Interface, Item, ItemKind, TESTS};
use crate::source::FileId;
use crate::syntax::{self, Parse};
use crate::types::{self, STD_PRELUDE};
use tracing::debug;

impl Loader<'_> {
    /// The interfaces of the built-in modules, in the mode of this run.
    pub(super) fn builtins(&self) -> &'static [Interface] {
        types::builtins_of(self.stages_by_class)
    }

    /// The built-in interface named `name`, including `Std.Prelude` when no
    /// source `std` package is loaded from disk.
    pub(super) fn built_in_interface(&self, name: &str) -> Option<&'static Interface> {
        self.builtins()
            .iter()
            .find(|i| i.module == name)
            .or_else(|| (name == STD_PRELUDE).then(types::std_prelude).flatten())
    }

    /// The diagnostics of the run without the warnings it does not report:
    /// those the project allows, and those of source packages, whose
    /// dependent does not answer for them.
    pub(super) fn reported(&mut self) -> Vec<Diagnostic> {
        let package_files: Vec<FileId> = self
            .modules
            .iter()
            .filter(|m| matches!(m.root, Root::Package(_)))
            .map(|m| m.file)
            .collect();
        let allowed = self.project.map(|p| &p.config.allow);
        let mut diagnostics = mem::take(&mut self.diagnostics);
        diagnostics.retain(|d| {
            d.severity != Severity::Warning
                || (d.span.is_none_or(|s| !package_files.contains(&s.file))
                    && allowed.is_none_or(|a| !a.contains(&d.code)))
        });
        diagnostics
    }

    /// The parse of a module, from an earlier run while its text and head catalog stay the same.
    pub(super) fn parsed(&mut self, path: &Path, file: FileId) -> (Arc<Parse>, Arc<ModuleSyntax>) {
        let text = &self.sources.get(file).text;
        if let Some(found) = self
            .cache
            .as_ref()
            .and_then(|c| c.parsed(path, file, text, &self.head_catalog))
        {
            return found;
        }
        let ((parse, module), elapsed) = timed(|| {
            let parse =
                Arc::new(syntax::parse_with_catalog(text, file, &self.head_catalog).into_module());
            let module = Arc::new(resolve::module_syntax(&parse.tree, text, file));
            (parse, module)
        });
        debug!(micros = micros(elapsed), "frontend parse");
        if let Some(cache) = &mut self.cache {
            let parsed = (parse.clone(), module.clone());
            cache.keep_parsed(path, file, text, Arc::clone(&self.head_catalog), parsed);
        }
        (parse, module)
    }

    /// The directory a module of `root` names itself from.
    pub(super) fn root_dir(&self, root: &Root) -> Option<PathBuf> {
        match (root, self.project) {
            (Root::Source, Some(p)) => Some(p.source_root()),
            (Root::Test, Some(p)) => Some(p.test_root()),
            (Root::Proof, Some(p)) => Some(p.proof_root()),
            (Root::Package(name), _) => self
                .package_sources()
                .into_iter()
                .find(|(n, _)| n == name)
                .map(|(_, dir)| dir),
            _ => None,
        }
    }

    /// Loads and registers a module file once; `Ok(None)` if it is already loaded.
    pub(super) fn load(&mut self, path: &Path) -> io::Result<Option<usize>> {
        if self.modules.iter().any(|m| m.path == path) {
            return Ok(None);
        }
        let bytes = self.host.read(path)?;
        // a map kept across runs gives an unchanged module its id again, which
        // the module cache needs to reuse it
        let (file, utf8) = self.sources.intern_bytes(self.host.display(path), bytes);
        self.diagnostics.extend(utf8);
        let loader = self.loader_of(path);
        let mut root = self.root_of(path);
        // a test companion is named after the module whose file it stands beside
        let companion = (COMPANIONS && root == Root::Source)
            .then(|| companion_module(path))
            .flatten();
        let root_dir = self.root_dir(&root);
        let at = companion.as_deref().unwrap_or(path);
        let expected = (root_dir.as_ref()).map(|dir| expected_name(at, dir, loader.is_some()));
        let named = expected.as_ref().and_then(|e| e.as_deref());
        let (parse, syntax) = self.syntax_of(path, file, loader.is_some(), named);
        let header = syntax.header.as_ref();
        let name = match (header, &expected) {
            (Some(h), _) => h.name.clone(),
            (None, Some(Some(name))) => name.clone(),
            _ => String::new(),
        };
        if let Some(expected) = &expected {
            self.check_header(path, file, root_dir.as_deref(), expected.as_deref(), header);
        }
        if let (Root::Other(dir), Some(h)) = (&mut root, header) {
            // `x/App/Users.fl` declaring `App.Users` imports siblings from `x/`
            let tail = module_path(&h.name);
            *dir = path
                .to_str()
                .and_then(|p| p.strip_suffix(tail.to_str()?))
                .map(PathBuf::from);
        }
        let mut name = self.module_id(&root, &name);
        let mut syntax = self.with_ids(&root, syntax);
        if syntax.header.as_ref().is_some_and(|h| h.name != name) {
            let header = Arc::make_mut(&mut syntax).header.as_mut();
            header.expect("a header").name.clone_from(&name);
        }
        if companion.is_some() && !name.is_empty() {
            name.push_str(COMPANION);
        }
        let header = syntax.header.as_ref();
        let index = self.modules.len();
        #[cfg(feature = "native-project")]
        if companion.is_none() && matches!(root, Root::Source | Root::Test | Root::Proof) {
            self.duplicate_of_package(&name, header.map_or(Span::new(file, 0, 0), |h| h.span));
        }
        if !name.is_empty() {
            match self.by_name.get(&name) {
                Some(&first) => {
                    let first = &self.modules[first];
                    let mut diagnostic = Diagnostic::error(
                        codes::R002,
                        format!(
                            "module `{name}` is also declared by `{}`",
                            self.host.display(&first.path)
                        ),
                        header.map_or(Span::new(file, 0, 0), |h| h.span),
                    );
                    if let Some(h) = &first.syntax.header {
                        diagnostic = diagnostic.with_related(h.span, "first declared here");
                    }
                    self.diagnostics.push(diagnostic);
                }
                None => {
                    self.by_name.insert(name.clone(), index);
                }
            }
        }
        let mut syntax = companion_syntax(syntax, &name, file);
        if name != STD_PRELUDE && self.imports_std_prelude(&root) {
            syntax = with_std_prelude(&syntax, file);
        }
        self.modules.push(Loaded {
            path: path.to_path_buf(),
            file,
            root,
            parse,
            syntax,
            name,
            expansion: None,
            editing: Vec::new(),
            loader,
            virtual_of: None,
            member_of: None,
            scope_of: None,
        });
        Ok(Some(index))
    }

    /// Whether the modules of `root` import `Std.Prelude`: those of the
    /// project as its manifest says, and a file outside its roots that the
    /// run names with them; those of a source package as its own; those of a
    /// run without a project, or whose host selects `std`, when that `std`
    /// has it.
    fn imports_std_prelude(&self, root: &Root) -> bool {
        if let Root::Package(name) = root {
            #[cfg(feature = "native-project")]
            if self.packages.has(name) {
                return self.packages.imports_std_prelude(name);
            }
            let _ = name;
            return self.std_has_prelude();
        }
        // a host with an interactive package picker has no manifest of its
        // own: its selection stands for one, and one without `std` has no
        // prelude of it
        if self.host.package_selection() == Some(PackageSelection::Picker)
            && let Some(selected) = self.host.packages()
        {
            return selected.contains(&STD) && self.std_has_prelude();
        }
        // where no package loads, a host's selection stands for a made-up
        // manifest: one without `std` has no prelude of it
        #[cfg(not(feature = "native-project"))]
        if let Some(selected) = self.host.packages() {
            return selected.contains(&STD) && self.std_has_prelude();
        }
        match root {
            // a run without a project has the host's graph: `std` with its prelude
            Root::Other(_) if self.project.is_none() => self.std_has_prelude(),
            _ => {
                self.std_has_prelude()
                    && self.project.is_some_and(|p| p.config.imports_std_prelude())
            }
        }
    }

    /// Whether the run's `std` has `Std.Prelude`: the package of the run, or
    /// where no package loads, as in the playground, the built-in `std`.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    fn std_has_prelude(&self) -> bool {
        #[cfg(feature = "native-project")]
        {
            if self.packages.has(STD) {
                return self.packages.std_has_prelude();
            }
            if self.host.package_selection() == Some(PackageSelection::Picker) {
                return types::std_prelude().is_some();
            }
            false
        }
        #[cfg(not(feature = "native-project"))]
        {
            types::std_prelude().is_some()
        }
    }

    /// A module of the project named like a module of a package it declares:
    /// module paths are unique in a graph, so it does not shadow that one.
    #[cfg(feature = "native-project")]
    fn duplicate_of_package(&mut self, name: &str, at: Span) {
        let Some(project) = self.project.filter(|_| !name.is_empty()) else {
            return;
        };
        let path = types::written(name);
        let file = module_path(name);
        let declared = (self.packages.libraries())
            .filter(|(package, dir, _)| {
                project
                    .config
                    .dependencies
                    .iter()
                    .any(|d| d.name == *package)
                    && self.module_id(&Root::Package((*package).to_owned()), &path) == name
                    && self.host.read(&dir.join(&file)).is_ok()
            })
            .find_map(|(package, _, _)| {
                (project.config.dependencies.iter()).find(|d| d.name == package)
            });
        let Some(dependency) = declared else {
            return;
        };
        let package = &dependency.name;
        self.diagnostics.push(
            Diagnostic::error(
                codes::R002,
                format!("module `{name}` is also a module of the package `{package}`"),
                at,
            )
            .with_related(
                dependency.span,
                format!("`{package}` is declared here and provides `{name}`"),
            )
            .with_fix(|| {
                (
                    "rename the module: a module path names one module in a project and its packages",
                    Vec::new(),
                )
            }),
        );
    }

    pub(super) fn root_of(&self, path: &Path) -> Root {
        match self.project {
            Some(p) if path.starts_with(p.source_root()) => Root::Source,
            Some(p) if path.starts_with(p.test_root()) => Root::Test,
            Some(p) if path.starts_with(p.proof_root()) => Root::Proof,
            _ => self
                .package_sources()
                .into_iter()
                .find(|(_, dir)| path.starts_with(dir))
                .map_or(Root::Other(None), |(name, _)| Root::Package(name)),
        }
    }

    /// The source directory of each source package the project depends on,
    /// plus any host-supplied virtual source packages.
    pub(super) fn package_sources(&self) -> Vec<(String, PathBuf)> {
        let mut out: Vec<(String, PathBuf)> = Vec::new();
        #[cfg(feature = "native-project")]
        out.extend(
            self.packages
                .sources()
                .map(|(name, dir)| (name.to_owned(), dir.to_path_buf())),
        );
        for (name, dir) in self.host.virtual_package_sources() {
            if !out.iter().any(|(existing, _)| existing == &name) {
                out.push((name, dir));
            }
        }
        out
    }

    /// What is wrong with the header of the module at `path` in `root_dir`:
    /// another name than `expected`, the one its path gives, or no module
    /// path at all.
    fn check_header(
        &mut self,
        path: &Path,
        file: FileId,
        root_dir: Option<&Path>,
        expected: Option<&str>,
        header: Option<&Header>,
    ) {
        match (expected, header) {
            (Some(expected), Some(h)) if expected != h.name => self.diagnostics.push(
                Diagnostic::error(
                    codes::R001,
                    format!("`{}` must declare `module {expected}`, not `{}`", self.host.display(path), h.name),
                    h.span,
                )
                .with_fix(|| (
                    format!(
                        "rename the module, or move the file to `{}`",
                        root_dir.map_or(module_path(&h.name), |d| PathBuf::from(self.host.display(&d.join(module_path(&h.name))))).display()
                    ),
                    vec![Edit { span: h.span, replacement: expected.to_owned() }],
                )),
            ),
            (None, _) => self.diagnostics.push(
                Diagnostic::error(
                    codes::R001,
                    format!(
                        "`{}` is not at a module path: each directory and the file name must be a capitalized name",
                        self.host.display(path)
                    ),
                    header.map_or(Span::new(file, 0, 0), |h| h.span),
                )
                .with_fix(|| ("rename the file after its module, e.g. `src/App/Users.fl` for `App.Users`", Vec::new())),
            ),
            _ => {}
        }
    }
}

/// The syntax of a module with `import Std.Prelude exposing (..)` among the
/// imports it does not write.
pub(super) fn with_std_prelude(syntax: &ModuleSyntax, file: FileId) -> Arc<ModuleSyntax> {
    let mut syntax = syntax.clone();
    syntax.import_implicitly(STD_PRELUDE, file);
    Arc::new(syntax)
}

/// The syntax of a module named `name`, its own; of a test companion, with
/// an import of everything its module declares, private names included,
/// and an export of its `tests`, which `flick test` runs, whether blocks
/// declare them or the companion does by hand.
fn companion_syntax(syntax: Arc<ModuleSyntax>, name: &str, file: FileId) -> Arc<ModuleSyntax> {
    let Some(module) = companion_of(name).filter(|_| COMPANIONS) else {
        return syntax;
    };
    let mut syntax = (*syntax).clone();
    let span = (syntax.header.as_ref()).map_or(Span::new(file, 0, 0), |h| h.span);
    syntax.imports.push(Import {
        module: module.to_owned(),
        span,
        alias: Some(types::written(module).into_owned()).filter(|path| path != module),
        exposing: vec![Item {
            kind: ItemKind::All,
            name: String::new(),
            span,
        }],
        plugins: Vec::new(),
    });
    syntax.tests.get_or_insert(Item {
        kind: ItemKind::Value,
        name: TESTS.to_owned(),
        span,
    });
    Arc::new(syntax)
}
