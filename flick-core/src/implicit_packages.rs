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
    "http",
    "void-http",
    "void-rpc",
    "void-browser",
    "observability",
    "cli",
    "js",
    "vm-host",
];

/// Official first-party packages that ship as ordinary source packages (with
/// their own `flick.toml` and optional Wasm plugin component) rather than
/// being built into the compiler as implicit packages.
pub const OFFICIAL_SOURCE_PACKAGES: &[&str] = &["ui"];

/// The standard library: the first implicit package, and the one whose
/// prelude its dependents import.
pub const STD: &str = "std";

/// The modules that left the compiler for an official package, with that
/// package: a program that names one without declaring the package is told
/// to declare it.
pub const MOVED: &[(&str, &str)] = &[
    ("Monoids", STD),
    ("Ui.Core", "ui"),
    ("Ui.Node", "ui"),
    ("Reactivity.AsyncResult", "ui"),
    ("Reactivity.Atom", "ui"),
    ("Atom", "ui"),
    ("Ui.Safe", "ui"),
    ("Ui", "ui"),
    ("Ui.Tracing", "ui"),
    ("Ui.Event", "ui"),
    ("Ui.Dom", "ui"),
    ("Ui.Server", "ui"),
    ("Form", "ui"),
    ("Action", "ui"),
];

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

/// A migration hint for a retired official name. It does not grant trust or
/// change how a path, Git or archive dependency of that name resolves.
#[cfg(feature = "native-project")]
pub(crate) fn renamed_package(name: &str) -> Option<&'static str> {
    (name == "rpc").then_some("void-rpc")
}

/// Whether the package `name` is implicit.
pub fn is_implicit_package(name: &str) -> bool {
    IMPLICIT_PACKAGES.contains(&name)
}

/// Whether `name` is an official first-party package (either built-in implicit
/// or a standalone official source package such as `ui`).
pub fn is_official_package(name: &str) -> bool {
    is_implicit_package(name) || OFFICIAL_SOURCE_PACKAGES.contains(&name)
}

/// Every official first-party package name (implicit packages first, then
/// standalone official source packages).
pub fn official_packages() -> impl Iterator<Item = &'static str> {
    IMPLICIT_PACKAGES
        .iter()
        .chain(OFFICIAL_SOURCE_PACKAGES.iter())
        .copied()
}

/// The official packages among `declared`, with those they use, in the
/// order of [`IMPLICIT_PACKAGES`]: the ones a manifest declaring `declared`
/// sees the modules of. `uses` names the official packages the manifest of
/// one declares.
pub fn with_uses<'a, U>(
    declared: impl IntoIterator<Item = &'a str>,
    uses: impl Fn(&str) -> U,
) -> Vec<&'static str>
where
    U: IntoIterator,
    U::Item: AsRef<str>,
{
    let official = |name: &str| IMPLICIT_PACKAGES.iter().copied().find(|p| *p == name);
    let mut pending: Vec<&'static str> = declared.into_iter().filter_map(official).collect();
    let mut seen = Vec::new();
    while let Some(package) = pending.pop() {
        if !seen.contains(&package) {
            seen.push(package);
            pending.extend(
                uses(package)
                    .into_iter()
                    .filter_map(|u| official(u.as_ref())),
            );
        }
    }
    seen.sort_by_key(|p| IMPLICIT_PACKAGES.iter().position(|q| q == p));
    seen
}

/// Whether the official package `name` may declare `used`: one before it in
/// [`IMPLICIT_PACKAGES`], so that their graph has no cycle and each is
/// checked after those it uses.
pub fn may_use(name: &str, used: &str) -> bool {
    IMPLICIT_PACKAGES
        .iter()
        .take_while(|p| **p != name)
        .any(|p| *p == used)
}

#[cfg(test)]
mod tests {
    use super::{may_use, with_uses};

    #[test]
    fn a_declared_package_brings_those_it_uses_and_nothing_else() {
        let uses = |package: &str| match package {
            "cli" => vec!["std", "void-rpc"],
            "void-rpc" => vec!["std", "stream", "http", "void-http"],
            "void-http" => vec!["std", "stream", "http"],
            "http" | "stream" => vec!["std"],
            _ => Vec::new(),
        };
        assert_eq!(
            with_uses(["cli", "geo"], uses),
            ["std", "stream", "http", "void-http", "void-rpc", "cli"]
        );
        assert_eq!(with_uses(["std", "js"], uses), ["std", "js"]);
        assert!(with_uses(["geo"], uses).is_empty());
    }

    #[test]
    fn an_official_package_uses_only_those_before_it() {
        assert!(may_use("http", "stream"));
        assert!(!may_use("stream", "http"));
        assert!(!may_use("std", "std"));
        assert!(!may_use("http", "geo"));
    }
}
