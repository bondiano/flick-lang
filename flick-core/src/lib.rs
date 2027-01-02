//! Shared Rust core for the Flick compiler and LSP.
//!
//! Source of truth: the language specification in `docs/src/content/docs/spec/`.

pub use flick_diagnostics::{diagnostics, source};
pub use flick_ffi::ffi;
pub mod syntax;

pub mod api_diff;
pub mod build;
mod canonical;
mod clock;
pub mod codegen;
pub mod consteval;
pub mod doc;
pub mod effects;
pub mod fmt;
#[cfg(feature = "ide")]
pub mod ide;
pub mod iface;
pub mod implicit_packages;
pub mod ir;
mod locals;
pub mod logic;
pub mod manifest;
pub mod markdown;
pub mod numeric;
pub mod opt;
pub mod parallel;
pub mod plugin;
pub mod project;
#[cfg(feature = "ide")]
pub mod projection;
mod query;
pub mod repl;
pub mod resolve;
mod scc;
pub mod sort {
    //! Non-generic sort helpers to reduce `core::slice::sort` monomorphization.

    use std::cmp::Ordering;

    /// Collects `items` into a map or a set. Its own `collect` sorts them
    /// first, which compiles a sort of each entry type into the browser compiler.
    pub fn filled<C: Default + Extend<T>, T>(items: impl IntoIterator<Item = T>) -> C {
        let mut out = C::default();
        out.extend(items);
        out
    }

    pub fn sort_unstable_dyn<T>(slice: &mut [T], cmp: &mut dyn FnMut(&T, &T) -> Ordering) {
        slice.sort_unstable_by(|a, b| cmp(a, b));
    }

    pub fn sort_dyn<T>(slice: &mut [T], cmp: &mut dyn FnMut(&T, &T) -> Ordering) {
        slice.sort_by(|a, b| cmp(a, b));
    }

    pub fn sort_strings(slice: &mut [String]) {
        slice.sort_unstable();
    }

    pub fn sort_strs(slice: &mut [&str]) {
        slice.sort_unstable();
    }

    pub fn sort_str_pairs(slice: &mut [(String, String)]) {
        slice.sort_unstable();
    }
}
#[cfg(all(test, not(target_arch = "wasm32")))]
#[path = "ui_tests_support.rs"]
pub(crate) mod test_ui;
pub mod types;
pub mod world;

#[cfg(test)]
mod builtin_source;
#[cfg(test)]
mod frontend_tests;
#[cfg(test)]
mod layer_tests;
/// Version of the compiler; `.iface` files record it.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Default release version of the official standard library packages when a
/// manifest or standalone run names none; parsed from `packages/std/flick.toml`
/// so `std` can version independently from [`VERSION`].
pub const DEFAULT_STD_VERSION: &str = include!(concat!(env!("OUT_DIR"), "/default_std_version.rs"));

/// Checks one source file on its own: syntax, names and types, seeing only the
/// language prelude and `std`; its non-built-in imports are not loaded, so
/// names from them are taken on trust. A whole program goes through
/// [`project::check`].
pub fn check(sources: &source::SourceMap, file: source::FileId) -> Vec<diagnostics::Diagnostic> {
    check_with_packages(sources, file, &[implicit_packages::STD])
}

/// [`check`], selecting which official packages (with their dependencies) the
/// standalone file sees.
pub fn check_with_packages(
    sources: &source::SourceMap,
    file: source::FileId,
    packages: &[&str],
) -> Vec<diagnostics::Diagnostic> {
    let (parse, syntax, expansion, derived) = read(sources, file, packages);
    project::check_file(sources, file, parse, syntax, expansion, derived, false)
}

/// Like [`check_with_packages`], also requesting optional source migrations.
#[cfg(feature = "ide")]
pub fn check_with_fixes(
    sources: &source::SourceMap,
    file: source::FileId,
    packages: &[&str],
) -> Vec<diagnostics::Diagnostic> {
    let (parse, syntax, expansion, derived) = read(sources, file, packages);
    project::check_file(sources, file, parse, syntax, expansion, derived, true)
}

/// Checks one source file on its own, seeing only the language prelude and
/// `std`, also proving its function contracts in `PureTotalV2`. A whole
/// program goes through [`project::prove`].
#[cfg(feature = "contracts")]
pub fn prove(sources: &source::SourceMap, file: source::FileId) -> Vec<diagnostics::Diagnostic> {
    prove_with_packages(sources, file, &[implicit_packages::STD])
}

/// [`prove`], selecting which official packages (with their dependencies) the
/// standalone file sees.
#[cfg(feature = "contracts")]
pub fn prove_with_packages(
    sources: &source::SourceMap,
    file: source::FileId,
    packages: &[&str],
) -> Vec<diagnostics::Diagnostic> {
    let (parse, syntax, expansion, derived) = read(sources, file, packages);
    project::prove_file(sources, file, parse, syntax, expansion, derived)
}

/// Parses `file` and reads its module syntax, selecting the official packages
/// `packages` (and those they use), with the witnesses its `deriving` and
/// blocks expand under that package set.
fn read(
    sources: &source::SourceMap,
    file: source::FileId,
    packages: &[&str],
) -> (
    syntax::Parse,
    resolve::ModuleSyntax,
    Option<plugin::expansion::Expansion>,
    Vec<diagnostics::Diagnostic>,
) {
    let text = &sources.get(file).text;
    let parse = syntax::parse(text, file).into_module();
    let mut syntax = resolve::module_syntax(&parse.tree, text, file);
    syntax.packages = Some(types::with_uses(packages.iter().copied()));
    let name = syntax.header.as_ref().map_or("", |h| h.name.as_str());
    let (expansion, derived) =
        plugin::derive::builtin_expansion(text, file, &parse.tree, name, &syntax);
    (parse, syntax, expansion, derived)
}
