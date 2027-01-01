//! The official packages a browser host offers its programs, and the one
//! selection a session checks, completes, emits and runs them against.

use flick_core::implicit_packages::STD;
use flick_core::types::with_uses;
use wasm_bindgen::prelude::*;

/// What the playground's picker offers: the official packages whose modules
/// hold for JavaScript in a browser and do not ask for `Host.Process`, the
/// one service of `Host.Live` a page cannot give: it starts no child process.
pub(crate) const PLAYGROUND: &[&str] = &[
    "std",
    "stream",
    "ui",
    "http",
    "rpc",
    "observability",
    "cli",
    "js",
    "machine",
];

/// What the browser REPL's picker offers, whose phrases run on the VM: those
/// of [`PLAYGROUND`] whose modules, runners aside, are not for JavaScript only.
pub(crate) const REPL: &[&str] = &["std", "stream", "http", "rpc", "cli", "machine"];

/// The packages a session sees until it selects others.
pub(crate) fn initial() -> Vec<&'static str> {
    with_uses([STD])
}

/// Direct dependencies of standalone official source packages offered in the
/// browser (matching `packages/<name>/flick.toml`).
fn source_package_uses(package: &str) -> &'static [&'static str] {
    match package {
        "ui" => &["std", "stream"],
        "machine" => &["std"],
        _ => &[],
    }
}

/// The selection `names` makes of the packages in `offered`, with those they
/// use; a name it does not offer, from an old or edited link, is left out.
pub(crate) fn selection(offered: &[&'static str], names: &[String]) -> Vec<&'static str> {
    let mut seeds: Vec<&str> = Vec::new();
    let mut source_selected: Vec<&'static str> = Vec::new();
    for name in names {
        if let Some(&canonical) = offered.iter().find(|&&pkg| pkg == name.as_str()) {
            let deps = source_package_uses(canonical);
            if deps.is_empty() {
                seeds.push(canonical);
            } else {
                seeds.extend_from_slice(deps);
                if !source_selected.contains(&canonical) {
                    source_selected.push(canonical);
                }
            }
        }
    }
    let selected = with_uses(seeds);
    let mut ordered = Vec::with_capacity(selected.len() + source_selected.len());
    for &pkg in offered {
        if selected.contains(&pkg) || source_selected.contains(&pkg) {
            ordered.push(pkg);
        }
    }
    ordered
}

/// The names of `packages`, as a selection goes back to the page.
pub(crate) fn names(packages: &[&str]) -> Vec<String> {
    packages.iter().map(|p| (*p).to_owned()).collect()
}

/// The official packages the picker of the playground (`"js"`) or of the
/// browser REPL (`"vm"`) offers, `std` first.
#[wasm_bindgen]
#[must_use]
pub fn offered_packages(engine: &str) -> Vec<String> {
    names(if engine == "vm" { REPL } else { PLAYGROUND })
}

#[cfg(test)]
#[path = "packages_tests.rs"]
mod tests;
