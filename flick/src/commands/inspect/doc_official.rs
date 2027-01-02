//! Official and declared source-package documentation loading for
//! `flick doc --std`, including ordinary `std` modules outside `modules.txt`
//! (`Monoids`, `Std.Prelude`), official source packages (`ui`, `machine`),
//! and local path packages declared in the `--project` manifest (`device`,
//! `plugin-sdk`).

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_core::diagnostics::Severity;
use flick_core::iface::Interface;
use flick_core::implicit_packages::{
    IMPLICIT_PACKAGES, OFFICIAL_SOURCE_PACKAGES, STD, is_implicit_package, is_official_package,
};
use flick_core::plugin::Expander;
use flick_core::project::config::Source;
use flick_core::project::{self, Host as _, Project};
use flick_core::source::SourceMap;
use flick_core::types::{STD_PRELUDE, std_prelude};

use crate::command::Outcome;
use crate::sources::{self, FsHost};
use crate::stdlib;

pub(super) struct LoadedOfficialDocs {
    pub(super) module_packages: BTreeMap<String, String>,
    pub(super) libraries: Vec<(String, PathBuf)>,
}

pub(super) fn load_official_source_docs(
    host: &FsHost,
    project: Option<&Project>,
    explicit: Option<&str>,
    interfaces: &mut Vec<Interface>,
    sources: &mut Vec<(String, String)>,
) -> Result<LoadedOfficialDocs, Outcome> {
    let mut module_packages = BTreeMap::new();
    let mut libraries = Vec::new();

    load_ordinary_std_modules(
        host,
        explicit,
        interfaces,
        sources,
        &mut module_packages,
        &mut libraries,
    )?;

    let Some(project) = project else {
        return Ok(LoadedOfficialDocs {
            module_packages,
            libraries,
        });
    };

    let mut pending_packages: Vec<(String, PathBuf)> = Vec::new();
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
        if let Ok(pkg_dir) = stdlib::package_dir(pkg, explicit) {
            pending_packages.push((pkg.to_owned(), pkg_dir));
        }
    }

    for dep in &project.config.dependencies {
        if is_implicit_package(&dep.name)
            || pending_packages.iter().any(|(name, _)| name == &dep.name)
        {
            continue;
        }
        if let Source::Path(rel) = &dep.source {
            let dir = project::normalize(&project.root.join(rel));
            if dir.exists() {
                pending_packages.push((dep.name.clone(), dir));
            }
        }
    }

    for (pkg_name, pkg_dir) in pending_packages {
        compile_package_docs(
            host,
            explicit,
            &pkg_name,
            &pkg_dir,
            interfaces,
            sources,
            &mut module_packages,
            &mut libraries,
            None,
        )?;
    }

    Ok(LoadedOfficialDocs {
        module_packages,
        libraries,
    })
}

/// Loads `std` modules that intentionally live outside `packages/std/src/modules.txt`,
/// such as `Std.Prelude` and `Monoids`.
fn load_ordinary_std_modules(
    host: &FsHost,
    explicit: Option<&str>,
    interfaces: &mut Vec<Interface>,
    sources: &mut Vec<(String, String)>,
    module_packages: &mut BTreeMap<String, String>,
    libraries: &mut Vec<(String, PathBuf)>,
) -> Result<(), Outcome> {
    let Ok(std_dir) = stdlib::package_dir(STD, explicit) else {
        return Ok(());
    };
    let std_src = std_dir.join("src");
    if !std_src.exists() {
        return Ok(());
    }

    // `Std.Prelude` is checked directly by `flick_core::types::std_prelude()`.
    if let Some(prelude_iface) = std_prelude()
        && !interfaces.iter().any(|i| i.module == STD_PRELUDE)
    {
        let prelude_path = std_src.join(project::module_path(STD_PRELUDE));
        if let Ok(bytes) = host.read(&prelude_path)
            && let Ok(text) = String::from_utf8(bytes)
        {
            sources.push((STD_PRELUDE.to_owned(), text));
            interfaces.push(prelude_iface.clone());
            module_packages.insert(STD_PRELUDE.to_owned(), STD.to_owned());
        }
    }

    // Any remaining `.fl` file in `packages/std/src/` not yet in `interfaces`
    // (notably `Monoids.fl`) is compiled as an ordinary source module of `std`.
    let mut all_files = Vec::new();
    sources::source_files(&std_src.to_string_lossy(), &mut all_files);
    let extra_roots: Vec<PathBuf> = all_files
        .iter()
        .map(|f| project::normalize(Path::new(f)))
        .filter(|path| {
            let Ok(rel) = path.strip_prefix(&std_src) else {
                return false;
            };
            let Some(name) = module_name_from_rel_path(rel) else {
                return false;
            };
            !interfaces.iter().any(|i| i.module == name)
        })
        .collect();

    if !extra_roots.is_empty() {
        compile_package_docs(
            host,
            explicit,
            STD,
            &std_dir,
            interfaces,
            sources,
            module_packages,
            libraries,
            Some(&extra_roots),
        )?;
    }

    Ok(())
}

fn module_name_from_rel_path(rel: &Path) -> Option<String> {
    let without_ext = rel.with_extension("");
    let parts: Vec<String> = without_ext
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("."))
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_package_docs(
    host: &FsHost,
    explicit: Option<&str>,
    pkg_name: &str,
    pkg_dir: &Path,
    interfaces: &mut Vec<Interface>,
    sources: &mut Vec<(String, String)>,
    module_packages: &mut BTreeMap<String, String>,
    libraries: &mut Vec<(String, PathBuf)>,
    explicit_roots: Option<&[PathBuf]>,
) -> Result<(), Outcome> {
    let mut pkg_sources = SourceMap::default();
    let pkg_project = match project::discover(host, &mut pkg_sources, pkg_dir, Some(pkg_dir)) {
        Ok(Some(project)) => project,
        Ok(None) => return Ok(()),
        Err(diag) => {
            return Err(Outcome {
                sources: pkg_sources,
                diagnostics: vec![diag],
            });
        }
    };
    let src_root = pkg_project.source_root();
    if !libraries.iter().any(|(name, _)| name == pkg_name) {
        libraries.push((pkg_name.to_owned(), src_root.clone()));
    }
    let roots: Vec<PathBuf> = if let Some(roots) = explicit_roots {
        roots.to_vec()
    } else {
        let mut files = Vec::new();
        sources::source_files(&src_root.to_string_lossy(), &mut files);
        files
            .iter()
            .map(|f| project::normalize(Path::new(f)))
            .collect()
    };
    let doc_host = OfficialDocHost(host, explicit);
    let (diagnostics, compilation) =
        project::compile(&doc_host, &mut pkg_sources, Some(&pkg_project), &roots);
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(Outcome {
            sources: pkg_sources,
            diagnostics,
        });
    }
    for compiled in compilation.modules {
        if compiled.package.is_none() && !interfaces.iter().any(|i| i.module == compiled.name) {
            let text = pkg_sources.get(compiled.file).text.clone();
            sources.push((compiled.name.clone(), text));
            module_packages.insert(compiled.name.clone(), pkg_name.to_owned());
            interfaces.push(compiled.interface.into_owned());
        }
    }
    Ok(())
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
