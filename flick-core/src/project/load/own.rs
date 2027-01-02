//! The ids of the modules a source names: see `types::own_id`. A path is
//! the package's own module when it has one, else the official one, and a
//! package's name before the path decides: `import std.Duration`.

use std::borrow::Cow;
use std::path::PathBuf;
use std::sync::Arc;

use super::imports::built_in;
use super::{Loader, Root, module_path};
use crate::diagnostics::Diagnostic;
use crate::resolve::ModuleSyntax;
use crate::types;

/// Shows the modules `diagnostics` name by the paths sources write.
pub(super) fn show_paths(diagnostics: &mut [Diagnostic]) {
    let show = |text: &mut String| {
        if let Cow::Owned(shown) = types::written(text) {
            *text = shown;
        }
    };
    for diagnostic in diagnostics {
        show(&mut diagnostic.message);
        diagnostic
            .related
            .iter_mut()
            .for_each(|r| show(&mut r.message));
        for fix in &mut diagnostic.fixes {
            show(&mut fix.message);
            fix.edits.iter_mut().for_each(|e| show(&mut e.replacement));
        }
    }
}

impl Loader<'_> {
    /// The name of the package whose modules `root` has.
    fn package_name<'a>(&'a self, root: &'a Root) -> Option<&'a str> {
        match root {
            Root::Package(name) => Some(name),
            Root::Source | Root::Test | Root::Proof => (self.project)
                .and_then(|p| p.config.package.as_ref())
                .map(|p| p.name.as_str()),
            Root::Other(_) => None,
        }
    }

    /// The id of the module `path` of the package with the modules `root`.
    pub(super) fn module_id(&self, root: &Root, path: &str) -> String {
        match types::owner_of(path) {
            Some(owner) if self.package_name(root) != Some(owner) => types::own_id(path),
            _ => path.to_owned(),
        }
    }

    /// Whether the module `id` can be a source of the package with the
    /// modules `root`: the built-in ones never are, those of an official
    /// package checked as a project neither.
    pub(super) fn provides(&self, root: &Root, id: &str) -> bool {
        !built_in(id) && self.module_id(root, &types::written(id)) == id
    }

    /// The directories of the source packages that may have the module `id`.
    pub(super) fn sources_of(&self, id: &str) -> Vec<PathBuf> {
        (self.package_sources().into_iter())
            .filter(|(package, _)| self.provides(&Root::Package(package.clone()), id))
            .map(|(_, dir)| dir)
            .collect()
    }

    /// The directories that may have the module `id` for an importer: the
    /// project's own modules come before those of source packages.
    pub(super) fn dirs_of(&self, importer: usize, id: &str) -> Vec<PathBuf> {
        let own = match &self.modules[importer].root {
            Root::Package(_) => Vec::new(),
            root if self.provides(root, id) => self.own_dirs(root),
            _ => Vec::new(),
        };
        own.into_iter().chain(self.sources_of(id)).collect()
    }

    /// The directories of the package's own modules that `root` reaches.
    pub(super) fn own_dirs(&self, root: &Root) -> Vec<PathBuf> {
        match (root, self.project) {
            (Root::Test, Some(p)) => vec![p.source_root(), p.test_root()],
            (Root::Proof, Some(p)) => vec![p.source_root(), p.proof_root()],
            (Root::Other(dir), _) => dir.iter().cloned().collect(),
            _ => self.root_dir(root).into_iter().collect(),
        }
    }

    /// The id of the module a source of `root` names by `path`; `None` when
    /// it is the path, or when the package before the path has no such module.
    pub(super) fn named_id(&self, root: &Root, path: &str) -> Option<String> {
        // an id in generated code
        if types::written(path) != path {
            return Some(path.to_owned());
        }
        if let Some(module) = types::official_module(path) {
            return Some(module.to_owned());
        }
        let Some((package, module)) = types::packaged(path) else {
            return (self.own_module(root, path)).or_else(|| self.of_library(root, path));
        };
        if self.package_name(root) == Some(package) {
            return Some(self.module_id(root, module));
        }
        let library = Root::Package(package.to_owned());
        let id = self.module_id(&library, module);
        self.has_module(&library, module, &id).then_some(id)
    }

    /// The package's own module by an official path, or a member of one.
    fn own_module(&self, root: &Root, path: &str) -> Option<String> {
        let mut prefix = path;
        loop {
            let id = self.module_id(root, prefix);
            let official = id != prefix;
            if (official || prefix != path) && self.has_module(root, prefix, &id) {
                // A separate source such as Ui/Lifecycle.fl keeps its own
                // path even when Ui.fl shadows an official module. Only
                // members declared inside Ui inherit its rewritten id.
                if official && prefix != path && self.has_module(root, path, path) {
                    return None;
                }
                return official.then(|| format!("{id}{}", &path[prefix.len()..]));
            }
            // an official module is never a member of the package's own
            if official && prefix == path {
                return None;
            }
            prefix = prefix.rsplit_once('.')?.0;
        }
    }

    /// The module of a library by an official path whose package the source
    /// does not see.
    fn of_library(&self, root: &Root, path: &str) -> Option<String> {
        if types::owner_of(path).is_none() || self.reaches_official(root, path) {
            return None;
        }
        (self.package_sources().into_iter()).find_map(|(package, _)| {
            let library = Root::Package(package);
            let id = self.module_id(&library, path);
            (id != path && self.has_module(&library, path, &id)).then_some(id)
        })
    }

    fn has_module(&self, root: &Root, path: &str, id: &str) -> bool {
        self.by_name.contains_key(id)
            || self.own_dirs(root).iter().any(|dir| {
                self.has_file(dir.join(module_path(path)))
                    || (self.loaded_paths(dir, path).into_iter()).any(|p| self.has_file(p))
            })
    }

    /// Whether the host reads a file at `path`, asked once in a run: many
    /// modules import the same ones.
    fn has_file(&self, path: PathBuf) -> bool {
        let mut files = self.files.borrow_mut();
        *(files.entry(path)).or_insert_with_key(|path| self.host.read(path).is_ok())
    }

    /// Whether a source of `root` sees the official module `path`.
    fn reaches_official(&self, root: &Root, path: &str) -> bool {
        let owner = types::owner_of(path);
        if types::builtin_sources().iter().any(|(m, _)| *m == path) {
            return types::sees_module(Some(&self.packages_of(root)), path);
        }
        (self.package_sources().iter()).any(|(package, _)| Some(&**package) == owner)
    }

    /// `syntax` of a source of `root` with the ids of the modules it imports.
    /// An official module whose path its own takes keeps a qualifier for the
    /// code plugins generate.
    pub(super) fn with_ids(&self, root: &Root, syntax: Arc<ModuleSyntax>) -> Arc<ModuleSyntax> {
        let mut syntax = syntax.with_ids(&|path| self.named_id(root, path));
        let hidden: Vec<String> = (syntax.imports.iter())
            .map(|i| (i.qualifier(), &i.module))
            .filter(|(path, id)| types::own_id(path) == **id && self.reaches_official(root, path))
            .map(|(path, _)| path.to_owned())
            .collect();
        for path in hidden {
            Arc::make_mut(&mut syntax).import_official(&path);
        }
        syntax
    }
}
