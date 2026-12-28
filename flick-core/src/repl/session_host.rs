//! Overlay [`Host`] serving synthetic `Repl.*` files from memory first and
//! delegating project files, dependencies, and plugins to an optional external host.

use std::collections::BTreeMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::ROOT;
#[cfg(any(feature = "native-project", not(target_arch = "wasm32")))]
use crate::diagnostics::Diagnostic;
use crate::plugin::Expander;
use crate::plugin::reach::Outside;
#[cfg(not(target_arch = "wasm32"))]
use crate::project::Compilation;
#[cfg(feature = "native-project")]
use crate::project::Foreign;
#[cfg(not(target_arch = "wasm32"))]
use crate::project::ResolvedEnvironment;
#[cfg(not(target_arch = "wasm32"))]
use crate::project::config::BackendEnvironment;
#[cfg(feature = "native-project")]
use crate::project::target::Wanted;
use crate::project::{BackendTags, Host, PackageSelection, Project, normalize};
#[cfg(not(target_arch = "wasm32"))]
use crate::source::SourceMap;

/// Overlay [`Host`] serving synthetic `Repl.*` files from memory first and
/// delegating project files, dependencies, and plugins to an optional external host.
pub(super) struct SessionHost<'a> {
    pub(super) files: &'a BTreeMap<PathBuf, String>,
    pub(super) pinned: Option<&'a BTreeMap<PathBuf, String>>,
    /// An unsaved editor buffer read in place of its file, pinned or not.
    pub(super) buffer: Option<(&'a Path, &'a str)>,
    pub(super) source_root: PathBuf,
    pub(super) external: Option<&'a (dyn Host + Send + Sync)>,
    /// The official packages every module sees, as the session selects.
    pub(super) packages: Option<&'a [&'static str]>,
    pub(super) package_selection: Option<PackageSelection>,
}

impl Host for SessionHost<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if let Some(text) = self.files.get(path) {
            return Ok(text.as_bytes().to_vec());
        }
        if let Some((buffer, text)) = self.buffer
            && normalize(path) == buffer
        {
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

    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        self.external.map_or_else(Vec::new, Host::plugin_candidates)
    }

    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        self.external
            .map_or_else(Vec::new, Host::virtual_package_sources)
    }

    fn virtual_package_trusted(&self, package: &str) -> bool {
        self.external
            .is_some_and(|ext| ext.virtual_package_trusted(package))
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

    fn packages(&self) -> Option<&[&'static str]> {
        self.packages
    }

    fn package_selection(&self) -> Option<PackageSelection> {
        self.package_selection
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
        sources: &mut SourceMap,
        environment: &ResolvedEnvironment,
        stages_by_class: bool,
    ) -> Vec<Diagnostic> {
        self.external.map_or_else(Vec::new, |ext| {
            ext.check_target(project, compilation, sources, environment, stages_by_class)
        })
    }
}
