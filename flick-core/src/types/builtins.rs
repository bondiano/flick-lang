//! Built-in modules, written in Flick and checked by this checker: `Prelude`
//! (the built-in types every module sees) and small modules a program may
//! qualify without an import (`Ref.make`, `String.trim`, `Layer.succeed`, …).
//! The core modules are part of the compiler; the others come from the
//! implicit packages the host hands over with [`set_implicit_packages`]
//! before any module is checked.

use std::collections::HashMap;
#[cfg(feature = "native-project")]
use std::env;
#[cfg(feature = "native-project")]
use std::path::Path;
use std::ptr;
use std::sync::OnceLock;
#[cfg(feature = "native-project")]
use std::{fs, io};

use tracing::debug;

use super::Typing;
use super::builtin_sources::{CORE, CORE_GO};
use super::env::Builtins;
use crate::clock::{micros, timed};
use crate::diagnostics::{Code, Diagnostic, codes};
use crate::iface::Interface;
#[cfg(feature = "native-project")]
use crate::implicit_packages::IMPLICIT_PACKAGES;
#[cfg(feature = "native-project")]
use crate::manifest::target_dependencies_in;
use crate::resolve::Module;

/// The files of a package, as `(name, text)`.
type Files = &'static [(&'static str, &'static str)];

/// What the compiler reads of an implicit package: its modules, in the order
/// of its `src/modules.txt`, the tables of `src/go/` that bind its foreign
/// declarations on the go target, and the `[target.<name>.dependencies]` of
/// its manifest as `(target, name, version)`.
#[derive(Debug, Default)]
pub struct ImplicitPackage {
    pub name: String,
    pub modules: Vec<(String, String)>,
    pub go_bindings: Vec<(String, String)>,
    pub target_dependencies: Vec<(String, String, String)>,
}

/// An implicit package this run uses.
struct Implicit {
    name: &'static str,
    modules: Files,
    go_bindings: Files,
    target_dependencies: &'static [(&'static str, &'static str, &'static str)],
}

static IMPLICIT: OnceLock<Vec<Implicit>> = OnceLock::new();

fn leak(files: Vec<(String, String)>) -> Files {
    let leaked: Vec<(&'static str, &'static str)> = files
        .into_iter()
        .map(|(name, text)| (&*name.leak(), &*text.leak()))
        .collect();
    leaked.leak()
}

fn leak_all(packages: Vec<ImplicitPackage>) -> Vec<Implicit> {
    packages
        .into_iter()
        .map(|package| Implicit {
            name: package.name.leak(),
            modules: leak(package.modules),
            go_bindings: leak(package.go_bindings),
            target_dependencies: (package.target_dependencies.into_iter())
                .map(|(t, n, v)| (&*t.leak(), &*n.leak(), &*v.leak()))
                .collect::<Vec<_>>()
                .leak(),
        })
        .collect()
}

/// Uses `packages` as the implicit ones, in that order; false once they are
/// set.
pub fn set_implicit_packages(packages: Vec<ImplicitPackage>) -> bool {
    IMPLICIT.set(leak_all(packages)).is_ok()
}

/// Whether the modules of the implicit packages are known: set, built in or
/// found at `FLICK_STD_PATH`.
pub fn has_implicit_packages() -> bool {
    !implicit().is_empty()
}

/// The implicit package `module` belongs to.
pub fn implicit_package_of(module: &str) -> Option<&'static str> {
    static OWNERS: OnceLock<HashMap<&'static str, &'static str>> = OnceLock::new();
    let owners = OWNERS.get_or_init(|| {
        let mut owners = HashMap::new();
        for package in implicit() {
            for (name, _) in package.modules {
                owners.entry(*name).or_insert(package.name);
            }
        }
        owners
    });
    owners.get(module).copied()
}

/// The built-in modules of official packages that the qualified names of
/// `text` name, by their paths.
pub fn official_modules_named(text: &str) -> impl Iterator<Item = &str> {
    (text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')))
        .filter(|path| path.starts_with(|c: char| c.is_ascii_uppercase()))
        .flat_map(|path| path.match_indices('.').map(move |(at, _)| &path[..at]))
        .filter(|module| implicit_package_of(module).is_some())
}

/// Whether a module that sees the official packages `packages`, all of them
/// with `None`, sees the built-in module `module`: a core one always.
pub fn sees_module(packages: Option<&[&str]>, module: &str) -> bool {
    packages.is_none_or(|seen| implicit_package_of(module).is_none_or(|p| seen.contains(&p)))
}

/// The tables that bind the foreign declarations of the core modules and the
/// implicit packages on the go target.
pub fn implicit_go_bindings() -> impl Iterator<Item = &'static (&'static str, &'static str)> {
    CORE_GO
        .iter()
        .chain(implicit().iter().flat_map(|package| package.go_bindings))
}

/// The packages of backends' ecosystems each implicit package names, as
/// `(package, target, name, version)`.
pub fn implicit_target_dependencies()
-> impl Iterator<Item = (&'static str, &'static str, &'static str, &'static str)> {
    implicit().iter().flat_map(|package| {
        (package.target_dependencies.iter()).map(|(t, n, v)| (package.name, *t, *n, *v))
    })
}

/// The implicit packages: those set, else those at `FLICK_STD_PATH`, else the
/// ones built in, else none. The variable comes before what is built in: a
/// workspace build unifies the playground's `embedded-std` into every binary.
fn implicit() -> &'static [Implicit] {
    IMPLICIT.get_or_init(|| {
        #[cfg(feature = "native-project")]
        if let Some(packages) = env::var_os("FLICK_STD_PATH")
            .filter(|dir| !dir.is_empty())
            .and_then(|dir| read_implicit(Path::new(&dir)).ok())
        {
            return leak_all(packages);
        }
        #[cfg(feature = "embedded-std")]
        return (super::builtin_sources::IMPLICIT.iter())
            .map(|&(name, modules, go_bindings)| Implicit {
                name,
                modules,
                go_bindings,
                target_dependencies: &[],
            })
            .collect();
        #[allow(unreachable_code, reason = "a host without a project hands them over")]
        Vec::new()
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
    Ok(ImplicitPackage {
        name: name.to_owned(),
        modules,
        go_bindings,
        target_dependencies: target_dependencies_in(dir),
    })
}

/// Names and sources of the built-in modules, in dependency order: the
/// core modules, then those of each implicit package.
pub fn builtin_sources() -> &'static [(&'static str, &'static str)] {
    static ALL: OnceLock<Vec<(&str, &str)>> = OnceLock::new();
    ALL.get_or_init(|| {
        let implicit = implicit().iter().flat_map(|package| package.modules);
        CORE.iter().chain(implicit).copied().collect()
    })
}

/// The interfaces of the built-in modules in each mode of `stages_by_class`.
/// They live for the process: a full check of each module borrows the ones
/// before it while they are checked.
static BUILTINS: [OnceLock<&'static [Interface]>; 2] = [OnceLock::new(), OnceLock::new()];

/// Interfaces of the built-in modules.
pub fn builtins() -> &'static [Interface] {
    builtins_of(false)
}

/// Interfaces of the built-in modules, checked with `stages_by_class`.
pub fn builtins_of(stages_by_class: bool) -> &'static [Interface] {
    BUILTINS[usize::from(stages_by_class)].get_or_init(|| {
        let (done, elapsed) = timed(|| check_builtins(stages_by_class));
        debug!(
            modules = done.len(),
            ?elapsed,
            micros = micros(elapsed),
            "built-in modules checked"
        );
        done
    })
}

fn check_builtins(stages_by_class: bool) -> &'static [Interface] {
    #[cfg(target_arch = "wasm32")]
    {
        Vec::leak(check_builtins_interface_only(stages_by_class))
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        // on one core the pass without bodies would only add to the full check
        if parallel::cores() == 1 {
            let checked = check_allowing(
                builtin_sources(),
                &ALLOWED,
                stages_by_class,
                true,
                |_, _| {},
            );
            return Vec::leak(checked);
        }
        let (interfaces, reports) = check_builtins_on_cores(stages_by_class);
        for (name, diagnostics) in reports {
            if let Some(first) = diagnostics.first() {
                panic!(
                    "built-in module {name} does not check: {}: {}",
                    first.code, first.message
                );
            }
        }
        interfaces
    }
}

/// The interfaces of the built-in modules, read without their bodies, and
/// what a full check of each module against the ones before it says, on the
/// available cores: a full check finds the same interfaces
/// (`interface_only_builtins_match_full_check`).
#[cfg(not(target_arch = "wasm32"))]
fn check_builtins_on_cores(
    stages_by_class: bool,
) -> (&'static [Interface], Vec<(&'static str, Vec<Diagnostic>)>) {
    let modules = builtin_sources();
    // a std that does not check leaks them once, before its command stops
    let interfaces: &'static [Interface] =
        Vec::leak(check_builtins_interface_only(stages_by_class));
    let checked = check_after(interfaces, stages_by_class, true, &|_, _| ());
    let reports = (checked.into_iter().enumerate())
        .map(|(i, mut checked)| {
            let (name, text) = modules[i];
            explain_later_modules(&mut checked.diagnostics, text, modules, &interfaces[..i]);
            (name, checked.diagnostics)
        })
        .collect();
    (interfaces, reports)
}

/// Checks pre-validated built-in modules for their exported interfaces only,
/// skipping signed value bodies, instance method bodies, proofs, laws and
/// contracts.
pub(crate) fn check_builtins_interface_only(stages_by_class: bool) -> Vec<Interface> {
    let mut report = |name: &str, mut diagnostics: Vec<Diagnostic>| {
        diagnostics.retain(|d| !ALLOWED.contains(&d.code));
        if let Some(first) = diagnostics.first() {
            panic!(
                "built-in module {name} does not check: {}: {}",
                first.code, first.message
            );
        }
    };
    check_reporting_mode(
        builtin_sources(),
        &mut report,
        stages_by_class,
        true,
        true,
        &mut |_, _| {},
    )
}

/// [`builtins_of`], or what the first module of an implicit package that does not
/// check says: a project or `FLICK_STD_PATH` may name a package of another
/// compiler. A core module that does not check is still a bug of this one.
pub fn try_builtins(stages_by_class: bool) -> Result<&'static [Interface], String> {
    let slot = &BUILTINS[usize::from(stages_by_class)];
    if let Some(&done) = slot.get() {
        return Ok(done);
    }
    #[cfg(not(target_arch = "wasm32"))]
    if parallel::cores() > 1 {
        let (interfaces, reports) = check_builtins_on_cores(stages_by_class);
        for (name, diagnostics) in reports {
            if let Some(problem) = unfit(name, &diagnostics) {
                return Err(problem);
            }
        }
        return Ok(*slot.get_or_init(|| interfaces));
    }
    try_builtins_in_turn(slot, stages_by_class)
}

/// What the first diagnostic of an implicit module that does not check
/// means; a core module that does not check is a bug of this compiler.
fn unfit(name: &str, diagnostics: &[Diagnostic]) -> Option<String> {
    let first = diagnostics.first()?;
    let Some(package) = implicit_package_of(name) else {
        panic!(
            "built-in module {name} does not check: {}: {}",
            first.code, first.message
        );
    };
    Some(format!("`{name}` of `{package}`: {}", first.message))
}

/// [`try_builtins`] one module after another, as wasm32 and one core check.
fn try_builtins_in_turn(
    slot: &'static OnceLock<&'static [Interface]>,
    stages_by_class: bool,
) -> Result<&'static [Interface], String> {
    let mut problem = None;
    let mut report = |name: &str, mut diagnostics: Vec<Diagnostic>| {
        diagnostics.retain(|d| !ALLOWED.contains(&d.code));
        if let Some(unfit) = unfit(name, &diagnostics) {
            problem.get_or_insert(unfit);
        }
    };
    let done = check_reporting(
        builtin_sources(),
        &mut report,
        stages_by_class,
        true,
        &mut |_, _| {},
    );
    match problem {
        Some(problem) => Err(problem),
        None => Ok(*slot.get_or_init(|| Vec::leak(done))),
    }
}

/// The warnings the built-in modules may have: `flick check --fix` has to get
/// past them to fix them, and the import a fixed signature no longer uses; a
/// test below says the modules here have none.
const ALLOWED: [Code; 2] = [codes::T059, codes::R012];

/// Checks the built-in modules `modules`, as `(module, text)` in
/// dependency order.
#[cfg(test)]
pub(crate) fn check_sources(modules: &[(&str, &str)]) -> Vec<Interface> {
    // a renamed core module loses the lint exemption of its name, and the
    // core keeps its public functions in the form they have
    let allowed = [&ALLOWED[..], &[codes::T097]].concat();
    check_allowing(modules, &allowed, false, true, |_, _| {})
}

/// [`check_sources`], also giving each module with its typing to `each`.
/// What the modules before it export grows by one module at a time instead
/// of being learned again for each module.
pub fn check_each(
    modules: &[(&str, &str)],
    stages_by_class: bool,
    each: impl FnMut(&Module, &Typing),
) -> Vec<Interface> {
    check_allowing(modules, &ALLOWED, stages_by_class, false, each)
}

/// [`check_each`], with the built-in modules allowed the warnings `allowed`.
fn check_allowing(
    modules: &[(&str, &str)],
    allowed: &[Code],
    stages_by_class: bool,
    skip_ir_types: bool,
    mut each: impl FnMut(&Module, &Typing),
) -> Vec<Interface> {
    let mut report = |name: &str, mut diagnostics: Vec<Diagnostic>| {
        diagnostics.retain(|d| !allowed.contains(&d.code));
        if let Some(first) = diagnostics.first() {
            panic!(
                "built-in module {name} does not check: {}: {}",
                first.code, first.message
            );
        }
    };
    check_reporting(
        modules,
        &mut report,
        stages_by_class,
        skip_ir_types,
        &mut each,
    )
}

/// [`check_each`], giving what each module's check says to `report`.
fn check_reporting(
    modules: &[(&str, &str)],
    report: &mut dyn FnMut(&str, Vec<Diagnostic>),
    stages_by_class: bool,
    skip_ir_types: bool,
    each: &mut dyn FnMut(&Module, &Typing),
) -> Vec<Interface> {
    check_reporting_mode(modules, report, stages_by_class, skip_ir_types, false, each)
}

fn check_reporting_mode(
    modules: &[(&str, &str)],
    report: &mut dyn FnMut(&str, Vec<Diagnostic>),
    stages_by_class: bool,
    skip_ir_types: bool,
    interface_only: bool,
    each: &mut dyn FnMut(&Module, &Typing),
) -> Vec<Interface> {
    let mut done: Vec<Interface> = Vec::new();
    let mut known = Builtins::default();
    let mode = if interface_only {
        super::BuiltinCheckMode::InterfaceOnly
    } else {
        super::BuiltinCheckMode::Full
    };
    for &(name, text) in modules {
        let interface = lazy::check_builtin_step(
            name,
            text,
            modules,
            &done,
            &known,
            stages_by_class,
            skip_ir_types,
            !interface_only,
            mode,
            super::NativeOverrideEnv::builtins(),
            &mut |module, typing, mut diagnostics| {
                if !interface_only {
                    explain_later_modules(&mut diagnostics, text, modules, &done);
                    report(name, diagnostics);
                }
                each(module, typing);
            },
        );
        known.add(&interface);
        done.push(interface);
    }
    done
}

/// A later built-in module is no module here yet, so its name may stand
/// for a type of the same name: says so where an unknown name is one.
fn explain_later_modules(
    diagnostics: &mut [Diagnostic],
    text: &str,
    modules: &[(&str, &str)],
    before: &[Interface],
) {
    for d in diagnostics {
        let later = (d.code == codes::T001)
            .then_some(d.span)
            .flatten()
            .and_then(|s| text.get(s.range()))
            .and_then(|named| named.rsplit_once('.'))
            .map(|(qualifier, _)| qualifier)
            .filter(|q| {
                modules.iter().any(|(n, _)| n == q) && !before.iter().any(|i| i.module == *q)
            });
        if let Some(qualifier) = later {
            d.message = format!(
                "module `{qualifier}` comes after this one among the built-in modules: a built-in module names only the ones before it"
            );
            d.fixes.clear();
        }
    }
}

/// Uses `interfaces`, saved from an earlier [`builtins_of`] of the same
/// sources and mode, instead of checking the built-in modules again; false
/// once they are already in use.
pub fn install_builtins(stages_by_class: bool, interfaces: Vec<Interface>) -> bool {
    let slot = &BUILTINS[usize::from(stages_by_class)];
    slot.get().is_none() && slot.set(Vec::leak(interfaces)).is_ok()
}

/// The mode of the built-in modules [`builtins_of`] holds, if `interfaces` are
/// those, without checking them when they are not checked yet.
pub(super) fn are_builtins(interfaces: &[Interface]) -> Option<bool> {
    [false, true].into_iter().find(|&by_class| {
        BUILTINS[usize::from(by_class)]
            .get()
            .is_some_and(|b| ptr::eq(*b, interfaces))
    })
}

/// What every module knows of the built-in modules in a mode.
pub(super) fn builtin_env(stages_by_class: bool) -> &'static Builtins {
    static ENV: [OnceLock<Builtins>; 2] = [OnceLock::new(), OnceLock::new()];
    ENV[usize::from(stages_by_class)].get_or_init(|| {
        let interfaces = builtins_of(stages_by_class);
        let (env, elapsed) = timed(|| Builtins::borrowing(interfaces));
        debug!(
            ?elapsed,
            micros = micros(elapsed),
            "built-in environment learned"
        );
        env
    })
}

#[path = "builtins_lazy.rs"]
mod lazy;
#[cfg(not(target_arch = "wasm32"))]
#[path = "builtins_parallel.rs"]
mod parallel;

pub use lazy::check_one_for_lowering;
#[cfg(not(target_arch = "wasm32"))]
pub use parallel::{Checked, check_after};

#[cfg(test)]
#[path = "builtins_tests.rs"]
mod builtins_tests;
