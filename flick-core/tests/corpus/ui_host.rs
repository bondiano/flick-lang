//! UI plugin and virtual package host for corpus parsing, checking, and formatting tests.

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
use flick_plugin::Plugin as _;

use super::root;

pub(super) fn ui_plugin() -> Arc<dyn Expander> {
    Arc::new(Native::new("ui", flick_plugin_ui::UiPlugin))
}

pub(super) fn ui_plugin_of(head: &str) -> Option<Arc<dyn Expander>> {
    matches!(head, "ui" | "component").then(ui_plugin)
}

pub(super) fn parse_with_ui_if_imported(text: &str, file: FileId) -> Parse {
    let initial = parse(text, file);
    let syntax = resolve::module_syntax(&initial.tree, text, file);
    if syntax.heads().iter().any(|h| h == "ui" || h == "component") {
        let mut catalog = first_party::head_catalog().clone();
        for spec in flick_plugin_ui::UiPlugin.metadata().heads {
            if !catalog.is_implicit(&spec.head) && catalog.get(&spec.head).is_none() {
                catalog.push(HeadRule::from_spec(&spec, false));
            }
        }
        parse_with_catalog(text, file, &catalog)
    } else {
        initial
    }
}

pub(super) fn uses_ui_package(text: &str) -> bool {
    text.lines().any(|line| {
        let trimmed = line.trim_start();
        let Some(rest) = trimmed.strip_prefix("import ") else {
            return false;
        };
        let module = rest.split_whitespace().next().unwrap_or("");
        matches!(module, "Ui" | "Atom" | "Action" | "Form" | "Reactivity")
            || module.starts_with("Ui.")
            || module.starts_with("Reactivity.")
    })
}

pub(super) struct DocUiHost {
    pub(super) path: PathBuf,
    pub(super) text: String,
}

impl Host for DocUiHost {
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
        if package == "ui" {
            Ok(ui_plugin())
        } else {
            Err(format!("no dependency provides plugin \"{package}\""))
        }
    }

    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        vec![("ui".to_owned(), None)]
    }

    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        vec![("ui".to_owned(), root().join("packages/ui/src"))]
    }

    fn virtual_package_trusted(&self, package: &str) -> bool {
        package == "ui"
    }
}
