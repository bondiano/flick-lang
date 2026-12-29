//! Directory and store lookup for official packages.

use std::path::{Path, PathBuf};
use std::{env, fs, slice};

use flick_core::DEFAULT_STD_VERSION;
use flick_core::implicit_packages::{
    IMPLICIT_PACKAGES, STD, is_implicit_package, is_official_package, official_packages,
};
use flick_core::project::config::{Dependency, Source, official_source};
use flick_core::project::lock::Lock;
use flick_core::project::trust::{is_checkout_package, is_official_release};
use flick_core::project::{self, store};
use flick_core::source::SourceMap;

use super::{READ_FROM, dependency, providers};
use crate::fetch;
use crate::progress::{Mode, Progress};
use crate::sources::FsHost;

/// The directory `std` was read from in this run, when it is known.
pub fn std_dir() -> Option<PathBuf> {
    overridden_dir(IMPLICIT_PACKAGES[0]).or_else(|| READ_FROM.get().cloned())
}

/// Whether `FLICK_STD_PATH` stands for the implicit packages of every project.
pub fn overridden() -> bool {
    env::var_os("FLICK_STD_PATH").is_some_and(|d| !d.is_empty())
}

/// Whether `FLICK_STD_PATH` stands for the dependency `dependency`, an
/// official package from a source other than a path: `flick install`
/// fetches nothing for it.
pub fn stands_for(dependency: &Dependency) -> bool {
    overridden() && is_official_package(&dependency.name) && dependency.path().is_none()
}

/// Whether this checkout or `FLICK_STD_PATH` provides `dependency` locally.
pub fn checkout_provides(dir: &Path, dependency: &Dependency) -> bool {
    let Some(name) = official_packages().find(|p| *p == dependency.name) else {
        return false;
    };
    overridden_dir(name).is_some()
        || (dependency.source == official_source(name, DEFAULT_STD_VERSION)
            && local_package(dir, name).is_some())
}

/// Resolves an official non-implicit source package (such as `ui`) from
/// `FLICK_STD_PATH`, the local compiler checkout, or the verified seeded
/// official store without requiring `flick.lock`.
pub fn official_source_dir(cwd: &Path, name: &str, source: &Source) -> Option<(PathBuf, bool)> {
    if !is_official_package(name) || is_implicit_package(name) || matches!(source, Source::Path(_))
    {
        return None;
    }
    if let Some(dir) = overridden_dir(name)
        && dir.join(project::CONFIG_FILE).is_file()
    {
        return Some((dir, true));
    }
    if *source == official_source(name, DEFAULT_STD_VERSION)
        && let Some(dir) = local_package(cwd, name)
    {
        return Some((dir, true));
    }
    if let Some(store) = store::store_dir()
        && let Ok(Some(seeded)) = fetch::seed::resolve_official(name, source, &store)
    {
        return Some((seeded.package_dir, true));
    }
    None
}

/// The directory `FLICK_STD_PATH` gives the official package `name`.
pub(super) fn overridden_dir(name: &str) -> Option<PathBuf> {
    if !is_official_package(name) {
        return None;
    }
    let first = PathBuf::from(env::var_os("FLICK_STD_PATH").filter(|d| !d.is_empty())?);
    if name == STD {
        return Some(first);
    }
    Some(first.parent().unwrap_or(&first).join(name))
}

/// The directory of the package `name`: `std` (which is always available for
/// first-party explanations), or a package declared by the project the working
/// directory or `explicit` names.
pub fn package_dir(name: &str, explicit: Option<&str>) -> Result<PathBuf, String> {
    if let Some(dir) = overridden_dir(name) {
        return Ok(dir);
    }
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let project = project::discover(&host, &mut sources, &host.cwd, explicit.map(Path::new))
        .ok()
        .flatten();
    let no_dependency = || format!("the project has no dependency `{name}`");
    let released_std = || local_package(&host.cwd, STD).map_or_else(outside_project_std, Ok);
    match project {
        Some(project) if is_implicit_package(name) => (providers(Some(&project), &host.cwd)?)
            .into_iter()
            .find(|p| p.name == name)
            .map_or_else(
                || {
                    if name == STD {
                        released_std()
                    } else {
                        Err(no_dependency())
                    }
                },
                |p| Ok(p.dir),
            ),
        Some(project) => {
            let dependency = (project.config.dependencies.iter())
                .find(|d| d.name == name)
                .ok_or_else(no_dependency)?;
            match &dependency.source {
                Source::Path(path) => Ok(project::normalize(&project.root.join(path))),
                _ => official_source_dir(&host.cwd, name, &dependency.source)
                    .map(|(at, _)| at)
                    .or_else(|| stored(&fetch::lock_of(&project.root).ok()?, dependency))
                    .ok_or_else(|| {
                        format!(
                            "`{name}` from `{}` is not installed: run `flick install`",
                            dependency.source.key()
                        )
                    }),
            }
        }
        None if name == STD => released_std(),
        None => Err(format!("`{name}` is no dependency here: no project")),
    }
}

/// Whether checkout std discovery is disabled (`FLICK_NO_CHECKOUT_STD` set to
/// a non-empty value other than `"0"`).
fn no_checkout_std() -> bool {
    env::var_os("FLICK_NO_CHECKOUT_STD").is_some_and(|v| !v.is_empty() && v != "0")
}

/// The implicit package `name` of a source checkout: the one around `dir`, or
/// the one this binary was built from while it is still there, since the
/// release of the same version can lag behind. A release archive was built at
/// a path that does not exist where it runs. Skipped when
/// `FLICK_NO_CHECKOUT_STD` is enabled.
pub(super) fn local_package(dir: &Path, name: &str) -> Option<PathBuf> {
    if no_checkout_std() {
        return None;
    }
    checkout_package(dir, name).or_else(|| {
        let built_from = Path::new(env!("CARGO_MANIFEST_DIR")).parent()?;
        checkout_package(built_from, name)
    })
}

/// A source checkout uses its own implicit packages when a CLI or editor starts
/// without Cargo's `FLICK_STD_PATH` environment. The release package can lag
/// behind the compiler being developed in this checkout.
fn checkout_package(cwd: &Path, name: &str) -> Option<PathBuf> {
    cwd.ancestors().find_map(|root| {
        let package = root.join("packages").join(name);
        is_checkout_package(name, &package).then_some(package)
    })
}

/// The directory of `dependency` that `lock` pins, when the store has it.
pub(super) fn stored(lock: &Lock, dependency: &Dependency) -> Option<PathBuf> {
    let locked = lock
        .find(&dependency.name, &dependency.source)?
        .dir(&store::store_dir()?);
    let dir = (dependency.source.subdir()).map_or(locked.clone(), |s| locked.join(s));
    dir.exists().then_some(dir)
}

/// Like [`stored`], re-verifying the tree hash of official release packages so
/// tampered store contents are rejected before trust is granted.
pub(super) fn stored_verified(
    lock: &Lock,
    dependency: &Dependency,
) -> Result<Option<PathBuf>, String> {
    let Some(locked) = lock.find(&dependency.name, &dependency.source) else {
        return Ok(None);
    };
    let Some(store) = store::store_dir() else {
        return Ok(None);
    };
    let root = locked.dir(&store);
    if fs::symlink_metadata(&root).is_err() {
        return Ok(None);
    }
    if is_official_release(&dependency.name, &dependency.source) {
        fetch::seed::verify_store_tree(&root, &locked.checksum)
            .map_err(|e| format!("`{}`: {e}", dependency.name))?;
    }
    let dir = match dependency.source.subdir() {
        Some(subdir) => root.join(subdir),
        None => root,
    };
    Ok(dir.exists().then_some(dir))
}

/// `std` of [`DEFAULT_STD_VERSION`] outside a project: resolved from the
/// seeded/official package store first, else pinned in the user's cache and
/// fetched the first time.
pub(super) fn outside_project_std() -> Result<PathBuf, String> {
    let wanted = dependency(STD);
    if let Some(store) = store::store_dir()
        && let Some(seeded) = fetch::seed::resolve_official(STD, &wanted.source, &store)
            .map_err(|e| format!("`{STD}`: {e}"))?
    {
        return Ok(seeded.package_dir);
    }
    let root = store::cache_dir()
        .ok_or("no cache directory for the implicit packages: set FLICK_STORE")?
        .join(format!("std-{DEFAULT_STD_VERSION}"));
    fs::create_dir_all(&root).map_err(|e| format!("cannot create `{}`: {e}", root.display()))?;
    let pinned = || -> Result<Option<PathBuf>, String> {
        let Ok(lock) = fetch::lock_of(&root) else {
            return Ok(None);
        };
        stored_verified(&lock, &wanted)
    };
    if let Some(dir) = pinned()? {
        return Ok(dir);
    }
    fetch::install(
        &root,
        slice::from_ref(&wanted),
        &[],
        fetch::Options::default(),
        &Progress::new(Mode::Hidden),
    )?;
    pinned()?.ok_or_else(|| format!("`{STD}` {DEFAULT_STD_VERSION} could not be fetched"))
}
