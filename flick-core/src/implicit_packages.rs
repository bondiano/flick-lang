//! The packages every program sees without depending on them, in dependency
//! order, each `packages/<name>` with its own `src/modules.txt`. Adding one is
//! adding its name here and its directory: the compiler's build script reads
//! this file too.

/// The implicit packages. The first is the one `FLICK_STD_PATH` names; the
/// others are its siblings there.
pub const IMPLICIT_PACKAGES: &[&str] = &[
    "std",
    "stream",
    "process",
    "ui",
    "http",
    "rpc",
    "observability",
    "cli",
    "js",
];

/// The standard library: the first implicit package, and the one whose
/// prelude its dependents import.
pub const STD: &str = "std";

/// The modules that left the compiler for an official package, with that
/// package: a program that names one without declaring the package is told
/// to declare it.
pub const MOVED: &[(&str, &str)] = &[("Monoids", STD)];

/// The official package a moved module now belongs to.
pub fn moved_to(module: &str) -> Option<&'static str> {
    (MOVED.iter()).find(|(m, _)| *m == module).map(|(_, p)| *p)
}

/// Whether the package `name` is implicit.
pub fn is_implicit_package(name: &str) -> bool {
    IMPLICIT_PACKAGES.contains(&name)
}
