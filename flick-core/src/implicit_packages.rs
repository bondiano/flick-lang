//! The official packages, in dependency order, each `packages/<name>` with
//! its own `src/modules.txt`: the run builds in the modules those list, and a
//! module sees a package's when its manifest declares the package. Adding one
//! is adding its name here and its directory: the compiler's build script
//! reads this file too.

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

/// The official packages whose modules each official package's modules
/// import. A manifest that declares one sees these too.
// shortcut: a table of the compiler, until each package declares them in its
// own `[dependencies]` (#1758)
const USES: &[(&str, &[&str])] = &[
    ("stream", &[STD]),
    ("process", &[STD, "stream"]),
    ("ui", &[STD, "stream"]),
    ("http", &[STD, "stream"]),
    ("rpc", &[STD, "stream", "http"]),
    ("observability", &[STD, "http"]),
    ("cli", &[STD, "rpc"]),
];

/// The modules that left the compiler for an official package, with that
/// package: a program that names one without declaring the package is told
/// to declare it.
pub const MOVED: &[(&str, &str)] = &[("Monoids", STD)];

/// The official package a moved module now belongs to.
pub fn moved_to(module: &str) -> Option<&'static str> {
    (MOVED.iter()).find(|(m, _)| *m == module).map(|(_, p)| *p)
}

/// The names that left the language's `Prelude` for `std`, which
/// `Std.Prelude` brings: a program that names one without declaring `std`
/// is told to declare it.
const MOVED_NAMES: [&str; 32] = [
    "Into",
    "into",
    "Foldable",
    "fold",
    "fold_map",
    "Traversable",
    "traverse",
    "Semigroup",
    "combine",
    "Monoid",
    "empty",
    "TimeoutError",
    "FieldCodec",
    "identity",
    "parallel",
    "parallel_all",
    "parallel_results",
    "parallel_exits",
    "race_success",
    "race_first",
    "timeout",
    "timeout_option",
    "bind",
    "bind_eff",
    "field",
    "optional_field",
    "field_effect",
    "option_as_null",
    "option_as_nullish",
    "on_missing",
    "on_missing_effect",
    "ignore_extra_fields",
];

/// The official package a name that left the language's `Prelude` now
/// belongs to.
pub fn name_moved_to(name: &str) -> Option<&'static str> {
    MOVED_NAMES.contains(&name).then_some(STD)
}

/// Whether the package `name` is implicit.
pub fn is_implicit_package(name: &str) -> bool {
    IMPLICIT_PACKAGES.contains(&name)
}

/// The official packages among `declared`, with those they use, in the
/// order of [`IMPLICIT_PACKAGES`]: the ones a manifest declaring `declared`
/// sees the modules of.
pub fn with_uses<'a>(declared: impl IntoIterator<Item = &'a str>) -> Vec<&'static str> {
    let mut pending: Vec<&str> = declared.into_iter().collect();
    let mut seen = Vec::new();
    while let Some(name) = pending.pop() {
        if let Some(&package) = IMPLICIT_PACKAGES.iter().find(|p| **p == name)
            && !seen.contains(&package)
        {
            seen.push(package);
            let uses = USES.iter().find(|(p, _)| *p == package);
            pending.extend(uses.map_or(&[][..], |(_, u)| *u));
        }
    }
    seen.sort_by_key(|p| IMPLICIT_PACKAGES.iter().position(|q| q == p));
    seen
}

#[cfg(test)]
mod tests {
    use super::with_uses;

    #[test]
    fn a_declared_package_brings_those_it_uses_and_nothing_else() {
        assert_eq!(
            with_uses(["cli", "geo"]),
            ["std", "stream", "http", "rpc", "cli"]
        );
        assert_eq!(with_uses(["std", "js"]), ["std", "js"]);
        assert!(with_uses(["geo"]).is_empty());
    }
}
