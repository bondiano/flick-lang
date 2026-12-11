//! The implicit packages of a run. The compiler holds only the core modules;
//! a project builds in the official packages its manifest declares, with
//! those their own manifests declare, each from its source in the graph:
//! the tag of an official release (seeded into the store or fetched by
//! `flick install` and pinned in `flick.lock`) or a path. A compiler built
//! from a checkout takes that checkout's own instead of the default release
//! unless `FLICK_NO_CHECKOUT_STD` disables that fallback. A run without a
//! project builds in `std` alone (the language prelude plus `std`).
//! `FLICK_STD_PATH` names a directory to use for `std` instead, the others
//! beside it, as this repository's own builds do.
//!
//! A package is built in only from a trusted source: an official release
//! (verified by tree hash in the package store), a checkout's own, or
//! `FLICK_STD_PATH`. Any other source of it, a copy or a fork, loads as an
//! ordinary source package, and so do the packages that use it.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};
use std::{env, fs, slice};

use flick_core::DEFAULT_STD_VERSION;
use flick_core::implicit_packages::{IMPLICIT_PACKAGES, STD, is_implicit_package, with_uses};
use flick_core::project::config::{Dependency, Source, official_source};
use flick_core::project::lock::Lock;
use flick_core::project::trust::{is_checkout_package, is_official_release, is_trusted};
use flick_core::project::{self, Project, store, workspace};
use flick_core::source::{FileId, SourceMap, Span};
use flick_core::types::{self, ImplicitPackage};
use flick_core::world::{self, PerWorld, World};

use crate::fetch;
use crate::progress::{Mode, Progress};
use crate::sources::FsHost;

fn dependency(name: &str) -> Dependency {
    Dependency {
        name: name.to_owned(),
        source: official_source(name, DEFAULT_STD_VERSION),
        span: Span::new(FileId::default(), 0, 0),
    }
}

/// Sets the implicit packages for this run, from the project the working
/// directory or `--project` names, or from the store outside a project.
/// The members of a workspace around the working directory run in this
/// world too, so it builds in what each of them does.
pub fn prepare(explicit: Option<&str>) -> Result<(), String> {
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let project = project::discover(&host, &mut sources, &host.cwd, explicit.map(Path::new))
        .ok()
        .flatten();
    let mut providers = providers(project.as_ref(), &host.cwd)?;
    if project.is_some()
        && explicit.is_none()
        && let Ok(Some(found)) = workspace::find(&host, &mut sources, &host.cwd)
    {
        merge_member_providers(&host, &mut sources, &mut providers, &found.members)?;
    }
    install_providers(&providers)
}

/// Sets the implicit packages for a command running over workspace `members`,
/// taking the union of the official packages each member declares.
pub fn prepare_members(members: &[String]) -> Result<(), String> {
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let dirs: Vec<PathBuf> = members
        .iter()
        .map(|member| project::normalize(&host.cwd.join(member)))
        .collect();
    let mut providers = Vec::new();
    merge_member_providers(&host, &mut sources, &mut providers, &dirs)?;
    install_providers(&providers)
}

fn merge_member_providers(
    host: &FsHost,
    sources: &mut SourceMap,
    providers: &mut Vec<Provider>,
    dirs: &[PathBuf],
) -> Result<(), String> {
    for dir in dirs {
        let Ok(Some(member)) = project::discover(host, sources, dir, Some(dir)) else {
            continue;
        };
        for provider in self::providers(Some(&member), dir)? {
            if providers.iter().all(|p| p.name != provider.name) {
                providers.push(provider);
            }
        }
    }
    providers.sort_by_key(|p| IMPLICIT_PACKAGES.iter().position(|q| *q == p.name));
    Ok(())
}

fn install_providers(providers: &[Provider]) -> Result<(), String> {
    let packages = packages_of(providers)?;
    if let Some(std) = providers.iter().find(|p| p.name == STD) {
        let _ = READ_FROM.set_in(World::FIRST, std.dir.clone());
    }
    types::set_implicit_packages(packages);
    Ok(())
}

/// Enters the world of the implicit packages of `project`, or of a run
/// without one in `dir`, as [`prepare`] would choose them for it: an editor
/// serves projects that declare different packages, or releases of them, in
/// one process. `FLICK_STD_PATH` stands for every project's.
pub fn enter_project(project: Option<&Project>, dir: &Path) -> Result<World, String> {
    /// Each package's name, directory and trust.
    type Key = Vec<(&'static str, PathBuf, bool)>;
    static ENTERED: Mutex<Vec<(Key, World)>> = Mutex::new(Vec::new());
    let providers = providers(project, dir)?;
    let key: Vec<_> = (providers.iter())
        .map(|p| (p.name, p.dir.clone(), p.trusted))
        .collect();
    let mut entered = ENTERED.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some((_, world)) = entered.iter().find(|(k, _)| *k == key) {
        world::enter_world(*world);
        return Ok(*world);
    }
    let world = types::enter_packages(packages_of(&providers)?)?;
    // shortcut: two directories whose built-in modules are the same share a
    // world and the first one's `std` directory; key worlds by directory too
    // when their ordinary modules can differ
    if let Some(std) = providers.iter().find(|p| p.name == STD) {
        let _ = READ_FROM.set(std.dir.clone());
    }
    entered.push((key, world));
    Ok(world)
}

/// Where an implicit package of a run comes from, whether that source may
/// declare what the compiler relies on, and the official packages its
/// manifest declares.
struct Provider {
    name: &'static str,
    dir: PathBuf,
    trusted: bool,
    uses: Vec<&'static str>,
}

impl Provider {
    /// The provider of `name` in `dir`, and the `[dependencies]` of its
    /// manifest; one it cannot read is the package's own to report.
    fn read(name: &'static str, dir: PathBuf, trusted: bool) -> (Provider, Vec<Dependency>) {
        let dependencies = fetch::manifest(&dir).map_or_else(Vec::new, |c| c.dependencies);
        let uses = dependencies
            .iter()
            .filter_map(|d| official(&d.name))
            .collect();
        let provider = Provider {
            name,
            dir,
            trusted,
            uses,
        };
        (provider, dependencies)
    }
}

/// The official package `name`, if it is one.
fn official(name: &str) -> Option<&'static str> {
    IMPLICIT_PACKAGES.iter().copied().find(|p| *p == name)
}

/// The providers of the implicit packages of `project`, or `std` alone for a
/// run without one in `cwd`, in dependency order.
fn providers(project: Option<&Project>, cwd: &Path) -> Result<Vec<Provider>, String> {
    let Some(project) = project else {
        let dir = match overridden_dir(STD) {
            Some(dir) => dir,
            None => local_package(cwd, STD).map_or_else(outside_project_std, Ok)?,
        };
        return Ok(vec![Provider::read(STD, dir, true).0]);
    };
    let lock = fetch::lock_of(&project.root).unwrap_or_default();
    let mut found = Vec::new();
    // the project's own official package is the one it builds in, unless
    // `FLICK_STD_PATH` stands for it; the checkout's own is trusted
    if let Some(own) = (project.config.package.as_ref()).and_then(|p| official(&p.name)) {
        let (dir, trusted) = overridden_dir(own).map_or_else(
            || {
                let checkout = local_package(&project.root, own);
                let trusted = checkout.is_some_and(|dir| same_dir(&dir, &project.root));
                (project.root.clone(), trusted)
            },
            |dir| (dir, true),
        );
        found.push(Provider::read(own, dir, trusted).0);
    }
    // the packages the manifests of the graph declare, the project's first:
    // the one it names serves its libraries too, as a build has one of each
    let mut libraries = BTreeSet::new();
    let mut pending = vec![(project.root.clone(), project.config.dependencies.clone())];
    while let Some((dir, dependencies)) = pending.pop() {
        for dependency in dependencies {
            let Some(name) = official(&dependency.name) else {
                let library = match &dependency.source {
                    Source::Path(path) => Some(project::normalize(&dir.join(path))),
                    _ => stored(&lock, &dependency),
                };
                // a library that is not there is the loader's to report
                if let Some(library) = library.filter(|l| libraries.insert(l.clone()))
                    && let Some(config) = fetch::manifest(&library)
                {
                    pending.push((library, config.dependencies));
                }
                continue;
            };
            if found.iter().any(|p: &Provider| p.name == name) {
                continue;
            }
            let (at, trusted) = provider_dir(project, &lock, &dir, &dependency, name)?;
            let (provider, theirs) = Provider::read(name, at, trusted);
            pending.push((provider.dir.clone(), theirs));
            found.push(provider);
        }
    }
    found.sort_by_key(|p| IMPLICIT_PACKAGES.iter().position(|q| *q == p.name));
    Ok(found)
}

/// The directory of the official package `name`, as the manifest in `dir`
/// of the project `project` names it in `dependency`, and whether that
/// source is trusted.
fn provider_dir(
    project: &Project,
    lock: &Lock,
    dir: &Path,
    dependency: &Dependency,
    name: &str,
) -> Result<(PathBuf, bool), String> {
    if let Some(dir) = overridden_dir(name) {
        return Ok((dir, true));
    }
    // the checkout the run develops the compiler in is trusted, and its
    // own release stands for the default `std` release unless disabled
    let checkout = local_package(&project.root, name);
    if dependency.source == official_source(name, DEFAULT_STD_VERSION)
        && let Some(package) = checkout.clone()
    {
        return Ok((package, true));
    }
    let at = match &dependency.source {
        Source::Path(path) => project::normalize(&dir.join(path)),
        _ => {
            if let Some(found) = stored_verified(lock, dependency)? {
                found
            } else if let Some(store) = store::store_dir()
                && let Some(seeded) =
                    fetch::seed::resolve_official(name, &dependency.source, &store)
                        .map_err(|e| format!("`{name}`: {e}"))?
            {
                seeded.package_dir
            } else {
                return Err(format!(
                    "`{name}` from `{}` is not installed: run `flick install`",
                    dependency.source.key()
                ));
            }
        }
    };
    let trusted = is_trusted(name, &dependency.source, &at, checkout.as_deref());
    Ok((at, trusted))
}

fn same_dir(a: &Path, b: &Path) -> bool {
    a == b
        || a.canonicalize()
            .is_ok_and(|a| b.canonicalize().is_ok_and(|b| a == b))
}

/// The implicit packages `providers` give: a trusted one is built in when
/// the packages it uses are, and any other loads as a source package.
fn packages_of(providers: &[Provider]) -> Result<Vec<ImplicitPackage>, String> {
    let trusted = |name: &str| providers.iter().any(|p| p.name == name && p.trusted);
    let uses = |name: &str| {
        (providers.iter())
            .find(|p| p.name == name)
            .map_or(&[][..], |p| p.uses.as_slice())
    };
    (providers.iter())
        .map(|provider| {
            let name = provider.name;
            if !with_uses([name], uses).into_iter().all(trusted) {
                return Ok(ImplicitPackage {
                    name: name.to_owned(),
                    untrusted: true,
                    uses: provider.uses.iter().map(|u| (*u).to_owned()).collect(),
                    ..ImplicitPackage::default()
                });
            }
            types::read_package(name, &provider.dir).map_err(|error| {
                let dir = provider.dir.display();
                if overridden() {
                    format!("`FLICK_STD_PATH` cannot read `{name}` at `{dir}`: {error}")
                } else {
                    format!("cannot read `{name}` at `{dir}`: {error}")
                }
            })
        })
        .collect()
}

/// The directory of `std` in each world that has it, as [`prepare`] or
/// [`enter_project`] chose it.
static READ_FROM: PerWorld<PathBuf> = PerWorld::new();

/// The directory `std` was read from in this run, when it is known.
pub fn std_dir() -> Option<PathBuf> {
    overridden_dir(IMPLICIT_PACKAGES[0]).or_else(|| READ_FROM.get().cloned())
}

fn overridden() -> bool {
    env::var_os("FLICK_STD_PATH").is_some_and(|d| !d.is_empty())
}

/// Whether `FLICK_STD_PATH` stands for the dependency `dependency`, an
/// official package from a source other than a path: `flick install`
/// fetches nothing for it.
pub fn stands_for(dependency: &Dependency) -> bool {
    overridden() && is_implicit_package(&dependency.name) && dependency.path().is_none()
}

/// Whether this checkout or `FLICK_STD_PATH` provides `dependency` locally.
pub fn checkout_provides(dir: &Path, dependency: &Dependency) -> bool {
    let Some(name) = official(&dependency.name) else {
        return false;
    };
    overridden_dir(name).is_some()
        || (dependency.source == official_source(name, DEFAULT_STD_VERSION)
            && local_package(dir, name).is_some())
}

/// The directory `FLICK_STD_PATH` gives the implicit package `name`.
fn overridden_dir(name: &str) -> Option<PathBuf> {
    let index = IMPLICIT_PACKAGES.iter().position(|p| *p == name)?;
    let first = PathBuf::from(env::var_os("FLICK_STD_PATH").filter(|d| !d.is_empty())?);
    if index == 0 {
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
                _ => stored(&fetch::lock_of(&project.root)?, dependency).ok_or_else(|| {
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
fn local_package(dir: &Path, name: &str) -> Option<PathBuf> {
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
fn stored(lock: &Lock, dependency: &Dependency) -> Option<PathBuf> {
    let locked = lock
        .find(&dependency.name, &dependency.source)?
        .dir(&store::store_dir()?);
    let dir = (dependency.source.subdir()).map_or(locked.clone(), |s| locked.join(s));
    dir.exists().then_some(dir)
}

/// Like [`stored`], re-verifying the tree hash of official release packages so
/// tampered store contents are rejected before trust is granted.
fn stored_verified(lock: &Lock, dependency: &Dependency) -> Result<Option<PathBuf>, String> {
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
fn outside_project_std() -> Result<PathBuf, String> {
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
