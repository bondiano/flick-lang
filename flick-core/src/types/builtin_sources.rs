//! The sources of the built-in modules, in the order `builtins` checks
//! them.

/// The file `$path` of the sources of the package `$package` in
/// `packages/`, as written or, without `builtin-docs`, without its docs.
#[cfg(feature = "native-project")]
macro_rules! builtin_source {
    ($package:literal, $path:literal) => {
        include_str!(concat!("../../../packages/", $package, "/src/", $path))
    };
}

#[cfg(not(feature = "native-project"))]
macro_rules! builtin_source {
    ($package:literal, $path:literal) => {
        include_str!(concat!(env!("OUT_DIR"), "/", $package, "/", $path))
    };
}

/// The core modules, in dependency order: each module sees the ones before
/// it. The compiler relies on them, so they are part of it.
pub(super) const CORE: &[(&str, &str)] = &[
    ("Prelude", builtin_source!("core", "Prelude.fl")),
    ("Instances", builtin_source!("core", "Instances.fl")),
    ("Flick.Defect", builtin_source!("core", "Flick/Defect.fl")),
    ("Row", builtin_source!("core", "Row.fl")),
    ("Symbol", builtin_source!("core", "Symbol.fl")),
    ("Services", builtin_source!("core", "Services.fl")),
    ("Errors", builtin_source!("core", "Errors.fl")),
    ("Record", builtin_source!("core", "Record.fl")),
    ("Enum", builtin_source!("core", "Enum.fl")),
    ("TypeEq", builtin_source!("core", "TypeEq.fl")),
    ("FuncRef", builtin_source!("core", "FuncRef.fl")),
    ("Numeric", builtin_source!("core", "Numeric.fl")),
    // the case tables the type-level `Symbol.Upper` and `Symbol.Lower` read,
    // which std's `String.Case` reads too
    (
        "String.CaseData",
        builtin_source!("core", "String/CaseData.fl"),
    ),
    ("Flick.Seq", builtin_source!("core", "Flick/Seq.fl")),
    ("Fail", builtin_source!("core", "Fail.fl")),
    ("Local.Array", builtin_source!("core", "Local/Array.fl")),
    ("CallSite", builtin_source!("core", "CallSite.fl")),
    ("Flick.Debug", builtin_source!("core", "Flick/Debug.fl")),
    ("Fiber", builtin_source!("core", "Fiber.fl")),
    ("Exit", builtin_source!("core", "Exit.fl")),
    ("Scope", builtin_source!("core", "Scope.fl")),
    ("Layer", builtin_source!("core", "Layer.fl")),
];

/// The go binding tables of the core modules, as `(file, text)`: only a
/// native build compiles Go.
#[cfg(feature = "native-project")]
pub(super) const CORE_GO: &[(&str, &str)] = &[(
    "core.txt",
    include_str!("../../../packages/core/src/go/core.txt"),
)];

#[cfg(not(feature = "native-project"))]
pub(super) const CORE_GO: &[(&str, &str)] = &[];

/// An implicit package in the binary: its name, its modules in the order of
/// its `modules.txt`, the go binding tables of its `src/go`, and the
/// official packages its manifest declares.
#[cfg(feature = "embedded-std")]
pub(super) type Embedded = (
    &'static str,
    &'static [(&'static str, &'static str)],
    &'static [(&'static str, &'static str)],
    &'static [&'static str],
);

// `IMPLICIT`: each implicit package
#[cfg(feature = "embedded-std")]
include!(concat!(env!("OUT_DIR"), "/implicit_sources.rs"));

// `OFFICIAL_MODULES`: each module an official package of this compiler's
// release builds in, with that package
#[cfg(not(feature = "embedded-std"))]
include!(concat!(env!("OUT_DIR"), "/official_modules.rs"));

/// The modules that the official packages of this compiler's release build
/// in, each with its package.
#[cfg(not(feature = "embedded-std"))]
pub(super) fn official_modules() -> impl Iterator<Item = (&'static str, &'static str)> {
    OFFICIAL_MODULES.iter().copied()
}

/// The same: the binary holds them all.
#[cfg(feature = "embedded-std")]
pub(super) fn official_modules() -> impl Iterator<Item = (&'static str, &'static str)> {
    (IMPLICIT.iter())
        .flat_map(|(package, modules, _, _)| modules.iter().map(move |(m, _)| (*m, *package)))
}

/// The official package of this compiler's release that builds in `module`.
#[cfg(not(feature = "embedded-std"))]
pub(super) fn official_owner(module: &str) -> Option<&'static str> {
    (OFFICIAL_MODULES.iter())
        .find(|(m, _)| *m == module)
        .map(|(_, package)| *package)
}

/// The official package of this compiler's release that builds in `module`:
/// the binary holds them all.
#[cfg(feature = "embedded-std")]
pub(super) fn official_owner(module: &str) -> Option<&'static str> {
    (IMPLICIT.iter())
        .find(|(_, modules, _, _)| modules.iter().any(|(m, _)| *m == module))
        .map(|(package, ..)| *package)
}
