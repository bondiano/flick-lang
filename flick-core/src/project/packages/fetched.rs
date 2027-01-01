//! Resolved lockfile and package-store lookup for library dependencies.

use std::path::{Path, PathBuf};

use super::super::config::{Dependency, Source};
use super::super::lock::{LOCK_FILE, Lock, Locked};
use super::super::{Host, store};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::implicit_packages::{STD, is_implicit_package, is_official_package};
use crate::source::SourceMap;
use crate::types;

/// What `flick.lock` pins and where the package store keeps it.
pub(super) struct Fetched {
    pub(super) lock: Lock,
    pub(super) store: Option<PathBuf>,
    /// The directory that stands for a declared `std`, whatever its source.
    pub(super) std: Option<PathBuf>,
}

impl Fetched {
    /// The lock of the project at `root`, read when a dependency is fetched.
    pub(super) fn load(
        host: &dyn Host,
        sources: &mut SourceMap,
        root: &Path,
        dependencies: &[Dependency],
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Fetched {
        let mut lock = Lock::default();
        let path = root.join(LOCK_FILE);
        if !dependencies.is_empty()
            && let Ok(bytes) = host.read(&path)
        {
            let (id, utf8) = sources.add_bytes(host.display(&path), bytes);
            match utf8.map_or_else(|| Lock::parse(&sources.get(id).text, id), Err) {
                Ok(read) => lock = read,
                Err(diagnostic) => diagnostics.push(diagnostic),
            }
        }
        Fetched {
            lock,
            store: store::store_dir(),
            std: host.std_override(),
        }
    }

    /// Whether `at` is in the directory that `entry` was fetched into, which
    /// never changes.
    pub(super) fn holds(&self, entry: &Locked, at: &Path) -> bool {
        let store = self.store.as_deref();
        store.is_some_and(|store| at.starts_with(super::super::normalize(&entry.dir(store))))
    }

    pub(super) fn dir(
        &self,
        host: &dyn Host,
        dir: &Path,
        dependency: &Dependency,
    ) -> Result<(PathBuf, bool), Diagnostic> {
        // the built-in modules of `std` come from there too, and both halves
        // of one package must agree
        if dependency.name == STD
            && let Some(std) = &self.std
        {
            return Ok((super::super::normalize(std), false));
        }
        if let Some((at, trusted)) =
            host.official_package_override(&dependency.name, &dependency.source)
        {
            return Ok((super::super::normalize(&at), trusted));
        }
        if is_official_package(&dependency.name)
            && !is_implicit_package(&dependency.name)
            && matches!(dependency.source, Source::Git { .. })
            && types::is_built_in_package(STD)
            && let Some(std) = &self.std
            && let Some(parent) = super::super::normalize(std).parent()
        {
            let sibling = super::super::normalize(&parent.join(&dependency.name));
            if host.read(&sibling.join(super::super::CONFIG_FILE)).is_ok() {
                return Ok((sibling, true));
            }
        }
        library_dir(dir, dependency, &self.lock, self.store.as_deref())
            .map(|at| (at, false))
            .map_err(|diagnostic| diagnostic.with_span(dependency.span))
    }
}

/// The directory of the library `dependency` of the manifest in `dir`: a path
/// relative to it, or the fetched package `lock` pins in `store`. A fetched
/// source the lock or the store does not hold is `P034` without a place, for
/// the caller to put at the dependency.
pub fn library_dir(
    dir: &Path,
    dependency: &Dependency,
    lock: &Lock,
    store: Option<&Path>,
) -> Result<PathBuf, Diagnostic> {
    if let Source::Path(path) = &dependency.source {
        return Ok(super::super::normalize(&dir.join(path)));
    }
    let missing = |what: &str| {
        Diagnostic::new(
            codes::P034,
            Severity::Error,
            format!(
                "dependency `{}` is not {what}: run `flick install`",
                dependency.name
            ),
        )
    };
    let locked = (lock)
        .find(&dependency.name, &dependency.source)
        .ok_or_else(|| missing("in `flick.lock`"))?;
    let store = store.ok_or_else(|| missing("fetched"))?;
    let fetched = locked.dir(store);
    let at = match dependency.source.subdir() {
        Some(subdir) => fetched.join(subdir),
        None => fetched,
    };
    if !at.join(super::super::CONFIG_FILE).is_file() {
        return Err(missing("fetched"));
    }
    Ok(at)
}
