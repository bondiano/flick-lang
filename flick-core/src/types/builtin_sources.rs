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
    ("Ref", builtin_source!("core", "Ref.fl")),
    ("FuncRef", builtin_source!("core", "FuncRef.fl")),
    ("String.Text", builtin_source!("core", "String/Text.fl")),
    (
        "String.CaseData",
        builtin_source!("core", "String/CaseData.fl"),
    ),
    ("String.Case", builtin_source!("core", "String/Case.fl")),
    #[cfg(not(target_arch = "wasm32"))]
    (
        "String.NormalizeData",
        builtin_source!("core", "String/NormalizeData.fl"),
    ),
    #[cfg(not(target_arch = "wasm32"))]
    (
        "String.Normalize",
        builtin_source!("core", "String/Normalize.fl"),
    ),
    ("String", builtin_source!("core", "String.fl")),
    ("Float", builtin_source!("core", "Float.fl")),
    ("Int", builtin_source!("core", "Int.fl")),
    ("Numeric", builtin_source!("core", "Numeric.fl")),
    (
        "NonEmpty.Support",
        builtin_source!("core", "NonEmpty/Support.fl"),
    ),
    ("NonEmpty", builtin_source!("core", "NonEmpty.fl")),
    ("Result", builtin_source!("core", "Result.fl")),
    ("Fail", builtin_source!("core", "Fail.fl")),
    ("List.Core", builtin_source!("core", "List/Core.fl")),
    ("Option", builtin_source!("core", "Option.fl")),
    ("List.Slice", builtin_source!("core", "List/Slice.fl")),
    ("List.Search", builtin_source!("core", "List/Search.fl")),
    (
        "List.Transform",
        builtin_source!("core", "List/Transform.fl"),
    ),
    ("List", builtin_source!("core", "List.fl")),
    ("Seq", builtin_source!("core", "Seq.fl")),
    ("Collections", builtin_source!("core", "Collections.fl")),
    ("Monoids", builtin_source!("core", "Monoids.fl")),
    ("Validation", builtin_source!("core", "Validation.fl")),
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
/// its `modules.txt`, and the go binding tables of its `src/go`.
#[cfg(feature = "embedded-std")]
pub(super) type Embedded = (
    &'static str,
    &'static [(&'static str, &'static str)],
    &'static [(&'static str, &'static str)],
);

// `IMPLICIT`: each implicit package
#[cfg(feature = "embedded-std")]
include!(concat!(env!("OUT_DIR"), "/implicit_sources.rs"));
