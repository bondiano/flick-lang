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

use flick_core::DEFAULT_STD_VERSION;
use flick_core::implicit_packages::{IMPLICIT_PACKAGES, STD, is_official_package, with_uses};
use flick_core::project::config::{Dependency, Source, official_source};
use flick_core::project::lock::Lock;
use flick_core::project::trust::is_trusted;
use flick_core::project::{self, Project, store, workspace};
use flick_core::source::{FileId, SourceMap, Span};
use flick_core::types::{self, ImplicitPackage};
use flick_core::world::{self, PerWorld, World};

use crate::fetch;
use crate::sources::FsHost;

mod dirs;

pub use dirs::{checkout_provides, official_source_dir, package_dir, stands_for, std_dir};
use dirs::{
    local_package, outside_project_std, overridden, overridden_dir, stored, stored_verified,
};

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
                let library = if is_official_package(&dependency.name) {
                    provider_dir(project, &lock, &dir, &dependency, &dependency.name)
                        .ok()
                        .map(|(at, _)| at)
                } else {
                    match &dependency.source {
                        Source::Path(path) => Some(project::normalize(&dir.join(path))),
                        _ => stored(&lock, &dependency),
                    }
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
