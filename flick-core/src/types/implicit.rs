//! The implicit packages of each world: those the host hands over, else
//! those of `FLICK_STD_PATH` or the binary.

use std::hash::{DefaultHasher, Hash, Hasher};
#[cfg(feature = "native-project")]
use std::path::Path;
use std::sync::{Mutex, MutexGuard, PoisonError};
#[cfg(feature = "native-project")]
use std::{env, fs, io};

use super::lang::{self, Lang, ROLES_ABI};
#[cfg(feature = "native-project")]
use crate::implicit_packages::IMPLICIT_PACKAGES;
#[cfg(feature = "native-project")]
use crate::manifest::{package_abi_in, roles_in, target_dependencies_in};
use crate::world::{MAX, PerWorld, World, current_world, enter_world};

/// The files of a package, as `(name, text)`.
pub(super) type Files = &'static [(&'static str, &'static str)];

/// What the compiler reads of an implicit package: its modules, in the order
/// of its `src/modules.txt`, the tables of `src/go/` that bind its foreign
/// declarations on the go target, and the `[target.<name>.dependencies]` of
/// its manifest as `(target, name, version)`, and its `[package] abi`, as
/// `(abi, requirement)`, with the `[package] when` it holds under. An
/// `untrusted` one comes from a source that may not declare what the
/// compiler relies on: no world builds it in, and it loads as an ordinary
/// source package instead. The
/// `prelude` is the text of its `Std.Prelude`, which a file checked on its
/// own imports. `roles` is the version of the roles it declares, as its
/// manifest names it.
#[derive(Debug, Default, Hash)]
pub struct ImplicitPackage {
    pub name: String,
    pub modules: Vec<(String, String)>,
    pub go_bindings: Vec<(String, String)>,
    pub target_dependencies: Vec<(String, String, String)>,
    pub abi: Vec<(String, String)>,
    pub when: Option<String>,
    pub untrusted: bool,
    pub prelude: Option<String>,
    pub roles: Option<u32>,
}

/// An implicit package built into a world.
pub(super) struct Implicit {
    pub name: &'static str,
    pub modules: Files,
    pub go_bindings: Files,
    pub target_dependencies: &'static [(&'static str, &'static str, &'static str)],
    pub abi: Files,
    pub when: Option<&'static str>,
    pub prelude: Option<&'static str>,
    pub roles: Option<u32>,
}

/// The implicit packages of a world: those built in, and the names of the
/// untrusted ones.
struct Packages {
    built_in: Vec<Implicit>,
    untrusted: Vec<&'static str>,
}

static PACKAGES: PerWorld<Packages> = PerWorld::new();

/// The key of each world's packages, by world; the first world's is known
/// once its packages are.
static KEYS: Mutex<Vec<Option<u64>>> = Mutex::new(Vec::new());

/// The keys, with a place for the first world's.
fn keys() -> MutexGuard<'static, Vec<Option<u64>>> {
    let mut keys = KEYS.lock().unwrap_or_else(PoisonError::into_inner);
    if keys.is_empty() {
        keys.push(None);
    }
    keys
}

fn key_of(packages: &[ImplicitPackage]) -> u64 {
    let mut hasher = DefaultHasher::new();
    packages.hash(&mut hasher);
    hasher.finish()
}

fn leak(files: Vec<(String, String)>) -> Files {
    let leaked: Vec<(&'static str, &'static str)> = files
        .into_iter()
        .map(|(name, text)| (&*name.leak(), &*text.leak()))
        .collect();
    leaked.leak()
}

fn leak_all(packages: Vec<ImplicitPackage>) -> Packages {
    let mut leaked = Packages {
        built_in: Vec::new(),
        untrusted: Vec::new(),
    };
    for package in packages {
        let name: &'static str = package.name.leak();
        if package.untrusted {
            leaked.untrusted.push(name);
            continue;
        }
        leaked.built_in.push(Implicit {
            name,
            modules: leak(package.modules),
            go_bindings: leak(package.go_bindings),
            target_dependencies: (package.target_dependencies.into_iter())
                .map(|(t, n, v)| (&*t.leak(), &*n.leak(), &*v.leak()))
                .collect::<Vec<_>>()
                .leak(),
            abi: leak(package.abi),
            when: package.when.map(|when| &*when.leak()),
            prelude: package.prelude.map(|text| &*text.leak()),
            roles: package.roles,
        });
    }
    leaked
}

/// Uses `packages` as the implicit ones of the first world, in that order;
/// false once they are set.
pub fn set_implicit_packages(packages: Vec<ImplicitPackage>) -> bool {
    let key = key_of(&packages);
    let set = PACKAGES.set_in(World::FIRST, leak_all(packages)).is_ok();
    if set {
        keys()[0] = Some(key);
    }
    set
}

/// Enters the world of `packages`, made for them the first time: a world
/// that has the same packages, the first one among them, serves again.
pub fn enter_packages(packages: Vec<ImplicitPackage>) -> Result<World, String> {
    let key = key_of(&packages);
    let mut keys = keys();
    if let Some(at) = keys.iter().position(|k| *k == Some(key)) {
        drop(keys);
        enter_world(World(at));
        return Ok(World(at));
    }
    if keys.len() == MAX {
        return Err(format!(
            "this process already serves {MAX} sets of implicit packages: restart it"
        ));
    }
    let world = World(keys.len());
    // set before the key is known, so that no thread finds the world empty
    let _ = PACKAGES.set_in(world, leak_all(packages));
    keys.push(Some(key));
    drop(keys);
    enter_world(world);
    Ok(world)
}

/// The digest of this world's implicit packages, their sources, trust and
/// roles, which its built-in modules and role table come from; none for
/// packages built into the binary, which every run of it shares.
pub fn world_digest() -> Option<u64> {
    let _ = packages();
    keys().get(current_world().0).copied().flatten()
}

/// Whether the modules of the implicit packages are known: set, built in or
/// found at `FLICK_STD_PATH`.
pub fn has_implicit_packages() -> bool {
    !implicit().is_empty()
}

/// The first package built into this world whose roles are not of this
/// compiler's version, [`ROLES_ABI`], with the version it names: another
/// one, or none while it declares roles.
pub fn roles_mismatch() -> Option<(&'static str, Option<u32>)> {
    let declares = |package: &str| {
        let owned = |role: &Lang| lang::table().find(*role).and_then(|i| i.package.as_deref());
        Lang::ALL.iter().any(|role| owned(role) == Some(package))
    };
    (implicit().iter())
        .find(|p| {
            p.roles
                .map_or_else(|| declares(p.name), |roles| roles != ROLES_ABI)
        })
        .map(|p| (p.name, p.roles))
}

/// Whether the implicit package `name` comes from an untrusted source in
/// this world, so that it loads as an ordinary source package.
pub fn is_untrusted_package(name: &str) -> bool {
    packages().untrusted.contains(&name)
}

/// The implicit packages built into this world.
pub(super) fn implicit() -> &'static [Implicit] {
    &packages().built_in
}

/// The implicit packages of this world: those set, else those at
/// `FLICK_STD_PATH`, else the ones built in, else none. The variable comes
/// before what is built in: a workspace build unifies the playground's
/// `embedded-std` into every binary.
fn packages() -> &'static Packages {
    PACKAGES.get_or_init(|| {
        #[cfg(feature = "native-project")]
        if let Some(packages) = env::var_os("FLICK_STD_PATH")
            .filter(|dir| !dir.is_empty())
            .and_then(|dir| read_implicit(Path::new(&dir)).ok())
        {
            if current_world() == World::FIRST {
                let key = key_of(&packages);
                keys()[0].get_or_insert(key);
            }
            return leak_all(packages);
        }
        #[cfg(feature = "embedded-std")]
        return Packages {
            built_in: (super::builtin_sources::IMPLICIT.iter())
                .map(|&(name, modules, go_bindings)| Implicit {
                    name,
                    modules,
                    go_bindings,
                    target_dependencies: &[],
                    abi: &[],
                    when: None,
                    // where std is built in whole, its prelude is a built-in module
                    prelude: None,
                    // the sources of the compiler's own checkout
                    roles: Some(ROLES_ABI),
                })
                .collect(),
            untrusted: Vec::new(),
        };
        #[allow(unreachable_code, reason = "a host without a project hands them over")]
        Packages {
            built_in: Vec::new(),
            untrusted: Vec::new(),
        }
    })
}

/// Each implicit package, the first in the directory `first` and the others
/// beside it.
#[cfg(feature = "native-project")]
fn read_implicit(first: &Path) -> io::Result<Vec<ImplicitPackage>> {
    (IMPLICIT_PACKAGES.iter().enumerate())
        .map(|(i, name)| {
            if i == 0 {
                return read_package(name, first);
            }
            let parent = first.parent().unwrap_or(first);
            read_package(name, &parent.join(name))
        })
        .collect()
}

/// The implicit package `name` in `dir`.
#[cfg(feature = "native-project")]
pub fn read_package(name: &str, dir: &Path) -> io::Result<ImplicitPackage> {
    let sources = dir.join("src");
    let order = fs::read_to_string(sources.join("modules.txt"))?;
    let modules = order
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|module| {
            let file = sources.join(format!("{}.fl", module.replace('.', "/")));
            Ok((module.to_owned(), fs::read_to_string(file)?))
        })
        .collect::<io::Result<_>>()?;
    let mut go_bindings = Vec::new();
    if let Ok(entries) = fs::read_dir(sources.join("go")) {
        for entry in entries {
            let path = entry?.path();
            if path.extension().is_some_and(|e| e == "txt") {
                let file = path.file_name().map(|n| n.to_string_lossy().into_owned());
                go_bindings.push((file.unwrap_or_default(), fs::read_to_string(&path)?));
            }
        }
    }
    go_bindings.sort();
    let (abi, when) = package_abi_in(dir);
    Ok(ImplicitPackage {
        name: name.to_owned(),
        modules,
        go_bindings,
        target_dependencies: target_dependencies_in(dir),
        abi,
        when,
        untrusted: false,
        prelude: fs::read_to_string(sources.join("Std/Prelude.fl")).ok(),
        roles: roles_in(dir),
    })
}
