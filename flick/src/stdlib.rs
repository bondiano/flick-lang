//! The implicit packages of a run. The compiler holds only the core modules;
//! each implicit package comes from the package the project depends on, by its
//! name in `[dependencies]` or, without one, the tag of this compiler's
//! release, which `flick install` fetches and `flick.lock` pins. A compiler
//! built from a checkout takes that checkout's own instead of the tag, also
//! for a dependency that names this compiler's release.
//! `FLICK_STD_PATH` names a directory to use for the first of them instead,
//! the others beside it, as this repository's own builds do.
//!
//! A package is built in only from a trusted source: an official release,
//! a checkout's own, or `FLICK_STD_PATH`. Any other source of it, a copy or a
//! fork, loads as an ordinary source package, and so do the packages that use
//! it.

use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};
use std::{env, fs};

use flick_core::implicit_packages::{IMPLICIT_PACKAGES, is_implicit_package, with_uses};
use flick_core::project::config::{Dependency, Source, official_source};
use flick_core::project::trust::{is_checkout_package, is_trusted};
use flick_core::project::{self, Project, store};
use flick_core::source::{FileId, SourceMap, Span};
use flick_core::types::{self, ImplicitPackage};
use flick_core::world::{self, PerWorld, World};

use crate::fetch;
use crate::progress::{Mode, Progress};
use crate::sources::FsHost;
use crate::toolchain;

fn dependency(name: &str) -> Dependency {
    Dependency {
        name: name.to_owned(),
        source: official_source(name, toolchain::COMPILER),
        span: Span::new(FileId::default(), 0, 0),
    }
}

/// `dependencies` with each implicit package of this release they do not name,
/// when `FLICK_STD_PATH` does not stand for them.
pub fn with_implicit(dependencies: &[Dependency]) -> Vec<Dependency> {
    let mut all = dependencies.to_vec();
    if !overridden() {
        for name in IMPLICIT_PACKAGES {
            if !all.iter().any(|d| d.name == *name) {
                all.push(dependency(name));
            }
        }
    }
    all
}

/// Sets the implicit packages for this run, from the project the working
/// directory or `--project` names, or from the store outside a project.
pub fn prepare(explicit: Option<&str>) -> Result<(), String> {
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let project = project::discover(&host, &mut sources, &host.cwd, explicit.map(Path::new))
        .ok()
        .flatten();
    let providers = providers(project.as_ref(), &host.cwd)?;
    let packages = packages_of(&providers)?;
    if let Some(std) = providers.first() {
        let _ = READ_FROM.set_in(World::FIRST, std.dir.clone());
    }
    types::set_implicit_packages(packages);
    Ok(())
}

/// Enters the world of the implicit packages of `project`, or of a run
/// without one in `dir`, as [`prepare`] would choose them for it: an editor
/// serves projects that declare different releases of `std` in one process.
/// `FLICK_STD_PATH` stands for every project's.
pub fn enter_project(project: Option<&Project>, dir: &Path) -> Result<World, String> {
    /// Each package's name, directory and trust.
    type Key = Vec<(&'static str, PathBuf, bool)>;
    static ENTERED: Mutex<Vec<(Key, World)>> = Mutex::new(Vec::new());
    if overridden() {
        world::enter_world(World::FIRST);
        return Ok(World::FIRST);
    }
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
    if let Some(std) = providers.first() {
        let _ = READ_FROM.set(std.dir.clone());
    }
    entered.push((key, world));
    Ok(world)
}

/// Where an implicit package of a run comes from, and whether that source
/// may declare what the compiler relies on.
struct Provider {
    name: &'static str,
    dir: PathBuf,
    trusted: bool,
}

/// The providers of the implicit packages of `project`, or of a run without
/// one in `cwd`.
fn providers(project: Option<&Project>, cwd: &Path) -> Result<Vec<Provider>, String> {
    IMPLICIT_PACKAGES
        .iter()
        .map(|name| {
            if let Some(dir) = overridden_dir(name) {
                return Ok(Provider {
                    name,
                    dir,
                    trusted: true,
                });
            }
            let (dir, trusted) = match project {
                Some(project) => in_project(project, name)?,
                None => match local_package(cwd, name) {
                    Some(dir) => (dir, true),
                    None => (outside_project(name)?, true),
                },
            };
            Ok(Provider { name, dir, trusted })
        })
        .collect()
}

/// The implicit packages `providers` give: a trusted one is built in when
/// the packages it uses are, and any other loads as a source package.
fn packages_of(providers: &[Provider]) -> Result<Vec<ImplicitPackage>, String> {
    let trusted = |name: &str| providers.iter().any(|p| p.name == name && p.trusted);
    (providers.iter())
        .map(|provider| {
            let name = provider.name;
            if !with_uses([name]).into_iter().all(trusted) {
                return Ok(ImplicitPackage {
                    name: name.to_owned(),
                    untrusted: true,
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

/// The directory of the first implicit package of each world, as
/// [`prepare`] or [`enter_project`] chose it.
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

/// The directory `FLICK_STD_PATH` gives the implicit package `name`.
fn overridden_dir(name: &str) -> Option<PathBuf> {
    let index = IMPLICIT_PACKAGES.iter().position(|p| *p == name)?;
    let first = PathBuf::from(env::var_os("FLICK_STD_PATH").filter(|d| !d.is_empty())?);
    if index == 0 {
        return Some(first);
    }
    Some(first.parent().unwrap_or(&first).join(name))
}

/// The directory of the package `name`, an implicit one or a dependency of
/// the project the working directory or `explicit` names.
pub fn package_dir(name: &str, explicit: Option<&str>) -> Result<PathBuf, String> {
    if let Some(dir) = overridden_dir(name) {
        return Ok(dir);
    }
    let host = FsHost::new();
    let mut sources = SourceMap::default();
    let project = project::discover(&host, &mut sources, &host.cwd, explicit.map(Path::new))
        .ok()
        .flatten();
    match project {
        Some(project) => in_project(&project, name).map(|(dir, _)| dir),
        None if is_implicit_package(name) => {
            local_package(&host.cwd, name).map_or_else(|| outside_project(name), Ok)
        }
        None => Err(format!("`{name}` is no dependency here: no project")),
    }
}

/// The implicit package `name` of a source checkout: the one around `dir`, or
/// the one this binary was built from while it is still there, since the
/// release of the same version can lag behind. A release archive was built at
/// a path that does not exist where it runs.
fn local_package(dir: &Path, name: &str) -> Option<PathBuf> {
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

/// The directory of the package `name` the project depends on, or of the
/// project itself, and whether that source is trusted.
fn in_project(project: &Project, name: &str) -> Result<(PathBuf, bool), String> {
    // the checkout the run develops the compiler in is trusted
    let checkout = local_package(&project.root, name);
    if (project.config.package.as_ref()).is_some_and(|p| p.name == name) {
        let trusted = checkout.as_deref() == Some(project.root.as_path());
        return Ok((project.root.clone(), trusted));
    }
    // a checkout's own release stands for the one of its version
    let this_release = official_source(name, toolchain::COMPILER);
    if is_implicit_package(name)
        && (project.config.dependencies.iter()).all(|d| d.name != name || d.source == this_release)
        && let Some(package) = checkout.clone()
    {
        return Ok((package, true));
    }
    let dependencies = with_implicit(&project.config.dependencies);
    let dependency = (dependencies.iter())
        .find(|d| d.name == name)
        .ok_or_else(|| format!("the project has no dependency `{name}`"))?;
    let dir = match &dependency.source {
        Source::Path(path) => project::normalize(&project.root.join(path)),
        _ => stored(&project.root, dependency).ok_or_else(|| {
            format!(
                "`{name}` from `{}` is not installed: run `flick install`",
                dependency.source.key()
            )
        })?,
    };
    let trusted = is_trusted(name, &dependency.source, &dir, checkout.as_deref());
    Ok((dir, trusted))
}

/// The directory of `dependency` the lock at `root` pins, when the store
/// has it.
fn stored(root: &Path, dependency: &Dependency) -> Option<PathBuf> {
    let locked = fetch::lock_of(root)
        .ok()?
        .find(&dependency.name, &dependency.source)?
        .dir(&store::store_dir()?);
    let dir = (dependency.source.subdir()).map_or(locked.clone(), |s| locked.join(s));
    dir.exists().then_some(dir)
}

/// The implicit package `name` of this release outside a project: pinned in
/// the user's cache, and fetched the first time.
fn outside_project(name: &str) -> Result<PathBuf, String> {
    let root = store::cache_dir()
        .ok_or("no cache directory for the implicit packages: set FLICK_STORE")?
        .join(format!("std-{}", toolchain::COMPILER));
    fs::create_dir_all(&root).map_err(|e| format!("cannot create `{}`: {e}", root.display()))?;
    let all: Vec<Dependency> = IMPLICIT_PACKAGES.iter().map(|p| dependency(p)).collect();
    let wanted = dependency(name);
    if stored(&root, &wanted).is_none() {
        fetch::install(
            &root,
            &all,
            &[],
            fetch::Options::default(),
            &Progress::new(Mode::Hidden),
        )?;
    }
    stored(&root, &wanted).ok_or_else(|| format!("`{name}` could not be fetched"))
}
