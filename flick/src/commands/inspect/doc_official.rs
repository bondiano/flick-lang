//! Official non-implicit source package documentation loading for `flick doc --std`.
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_core::diagnostics::Severity;
use flick_core::iface::Interface;
use flick_core::implicit_packages::{
    IMPLICIT_PACKAGES, OFFICIAL_SOURCE_PACKAGES, is_official_package,
};
use flick_core::plugin::Expander;
use flick_core::project::{self, Project};
use flick_core::source::SourceMap;

use crate::command::Outcome;
use crate::sources::{self, FsHost};
use crate::stdlib;

pub(super) fn load_official_source_docs(
    host: &FsHost,
    project: Option<&Project>,
    explicit: Option<&str>,
    interfaces: &mut Vec<Interface>,
    sources: &mut Vec<(String, String)>,
    libraries: &mut Vec<(String, PathBuf)>,
) -> Option<Outcome> {
    let project = project?;
    for &pkg in OFFICIAL_SOURCE_PACKAGES {
        let declared = project.config.dependencies.iter().any(|d| d.name == pkg)
            || project
                .config
                .package
                .as_ref()
                .is_some_and(|p| p.name == pkg);
        if !declared {
            continue;
        }
        let Ok(pkg_dir) = stdlib::package_dir(pkg, explicit) else {
            continue;
        };
        let mut pkg_sources = SourceMap::default();
        let pkg_project = match project::discover(host, &mut pkg_sources, &pkg_dir, Some(&pkg_dir))
        {
            Ok(Some(project)) => project,
            Ok(None) => continue,
            Err(diag) => {
                return Some(Outcome {
                    sources: pkg_sources,
                    diagnostics: vec![diag],
                });
            }
        };
        let src_root = pkg_project.source_root();
        libraries.push((pkg.to_owned(), src_root.clone()));
        let mut files = Vec::new();
        sources::source_files(&src_root.to_string_lossy(), &mut files);
        let roots: Vec<PathBuf> = files
            .iter()
            .map(|f| project::normalize(Path::new(f)))
            .collect();
        let doc_host = OfficialDocHost(host, explicit);
        let (diagnostics, compilation) =
            project::compile(&doc_host, &mut pkg_sources, Some(&pkg_project), &roots);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return Some(Outcome {
                sources: pkg_sources,
                diagnostics,
            });
        }
        for compiled in compilation.modules {
            if compiled.package.is_none() && !interfaces.iter().any(|i| i.module == compiled.name) {
                let text = pkg_sources.get(compiled.file).text.clone();
                sources.push((compiled.name.clone(), text));
                interfaces.push(Arc::unwrap_or_clone(compiled.interface));
            }
        }
    }
    None
}

struct OfficialDocHost<'a>(&'a FsHost, Option<&'a str>);

impl project::Host for OfficialDocHost<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.0.read(path)
    }

    fn display(&self, path: &Path) -> String {
        self.0.display(path)
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn std_override(&self) -> Option<PathBuf> {
        self.0.std_override()
    }

    fn official_package_override(
        &self,
        name: &str,
        source: &project::config::Source,
    ) -> Option<(PathBuf, bool)> {
        if is_official_package(name)
            && let Ok(dir) = stdlib::package_dir(name, self.1)
        {
            return Some((dir, true));
        }
        self.0.official_package_override(name, source)
    }

    fn plugin(&self, package: &str, dir: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        self.0.plugin(package, dir)
    }
}
