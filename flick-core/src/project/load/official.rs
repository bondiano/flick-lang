//! Which official packages the modules of a run see: a module sees the
//! built-in modules of those its package's manifest declares, with the ones
//! they use.

use std::sync::Arc;

use super::{Loader, Root};
use crate::implicit_packages::with_uses;
use crate::types;

impl Loader<'_> {
    /// The official packages whose built-in modules the modules of `root`
    /// see: the host's selection; else those their manifest declares, with
    /// the ones those use, a package seeing itself. A package whose manifest
    /// the run does not read, one its backend reports, sees what the project
    /// sees. `None`, every one: a module without a manifest.
    pub(super) fn packages_of(&self, root: &Root) -> Option<Vec<&'static str>> {
        if let Some(selected) = self.host.packages() {
            return Some(selected.to_vec());
        }
        #[cfg(feature = "native-project")]
        if let Root::Package(name) = root
            && let Some(declared) = self.packages.declared_by(name)
        {
            let declared = declared.iter().map(String::as_str);
            return Some(with_uses([name.as_str()].into_iter().chain(declared)));
        }
        #[cfg(not(feature = "native-project"))]
        let _ = root;
        let project = self.project?;
        let own = (project.config.package.as_ref()).map(|p| p.name.as_str());
        let declared = project.config.dependencies.iter().map(|d| d.name.as_str());
        Some(with_uses(own.into_iter().chain(declared)))
    }

    /// Whether module `importer` sees the built-in module `module`: a core
    /// one always, one of an official package when it sees that package.
    pub(super) fn sees(&self, importer: usize, module: &str) -> bool {
        types::implicit_package_of(module).is_none()
            || types::sees_module(
                self.packages_of(&self.modules[importer].root).as_deref(),
                module,
            )
    }

    /// Records in the syntax of module `i` the official packages it sees,
    /// which its checker reads.
    pub(super) fn select_packages(&mut self, i: usize) {
        if self.modules[i].syntax.packages.is_none()
            && let Some(packages) = self.packages_of(&self.modules[i].root)
        {
            Arc::make_mut(&mut self.modules[i].syntax).packages = Some(packages);
        }
    }
}
