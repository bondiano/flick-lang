//! The plugins and sources of the packages `ui` and `machine` for corpus
//! parsing, checking, and formatting tests.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::plugin::{Expander, Native, first_party};
use flick_core::project::Host;
use flick_core::resolve;
use flick_core::source::FileId;
use flick_core::syntax::{HeadRule, Parse, parse, parse_with_catalog};
use flick_plugin::{HeadSpec, Plugin as _};
use flick_plugin_machine::MachinePlugin;

use super::root;

/// The official packages that are not built in, each with a plugin.
const SOURCE_PACKAGES: [&str; 2] = ["ui", "machine"];

fn plugin(package: &str) -> Option<Arc<dyn Expander>> {
    match package {
        "ui" => Some(Arc::new(Native::new("ui", flick_plugin_ui::UiPlugin))),
        "machine" => Some(Arc::new(Native::new("machine", MachinePlugin))),
        _ => None,
    }
}

fn heads() -> impl Iterator<Item = (&'static str, HeadSpec)> {
    let ui = flick_plugin_ui::UiPlugin.metadata().heads;
    let machine = MachinePlugin.metadata().heads;
    (ui.into_iter().map(|head| ("ui", head))).chain(machine.into_iter().map(|h| ("machine", h)))
}

pub(super) fn plugin_of(head: &str) -> Option<Arc<dyn Expander>> {
    let (package, _) = heads().find(|(_, spec)| spec.head == head)?;
    plugin(package)
}

/// The syntax of `text` with the heads its imports bring from
/// [`SOURCE_PACKAGES`].
pub(super) fn parse_with_imported_heads(text: &str, file: FileId) -> Parse {
    let initial = parse(text, file);
    let syntax = resolve::module_syntax(&initial.tree, text, file);
    let imported = |head: &str| syntax.heads().iter().any(|h| h == head);
    if !heads().any(|(_, spec)| imported(&spec.head)) {
        return initial;
    }
    let mut catalog = first_party::head_catalog().clone();
    for (_, spec) in heads() {
        if !catalog.is_implicit(&spec.head) && catalog.get(&spec.head).is_none() {
            catalog.push(HeadRule::from_spec(&spec, false));
        }
    }
    parse_with_catalog(text, file, &catalog)
}

/// Whether `text` imports a module of one of [`SOURCE_PACKAGES`].
pub(super) fn uses_source_package(text: &str) -> bool {
    text.lines().any(|line| {
        let trimmed = line.trim_start();
        let Some(rest) = trimmed.strip_prefix("import ") else {
            return false;
        };
        let module = rest.split_whitespace().next().unwrap_or("");
        matches!(
            module,
            "Ui" | "Atom" | "Action" | "Form" | "Reactivity" | "Machine"
        ) || module.starts_with("Ui.")
            || module.starts_with("Reactivity.")
    })
}

pub(super) struct DocHost {
    pub(super) path: PathBuf,
    pub(super) text: String,
}

impl Host for DocHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == self.path {
            Ok(self.text.as_bytes().to_vec())
        } else {
            fs::read(path)
        }
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn plugin(
        &self,
        package: &str,
        _component: Option<&Path>,
    ) -> Result<Arc<dyn Expander>, String> {
        plugin(package).ok_or_else(|| format!("no dependency provides plugin \"{package}\""))
    }

    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        (SOURCE_PACKAGES.iter())
            .map(|package| ((*package).to_owned(), None))
            .collect()
    }

    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        (SOURCE_PACKAGES.iter())
            .map(|package| {
                let dir = root().join("packages").join(package).join("src");
                ((*package).to_owned(), dir)
            })
            .collect()
    }

    fn virtual_package_trusted(&self, package: &str) -> bool {
        SOURCE_PACKAGES.contains(&package)
    }
}
