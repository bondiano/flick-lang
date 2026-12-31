use std::collections::BTreeMap;
#[cfg(not(slim))]
use std::fs;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};
#[cfg(not(slim))]
use std::sync::Arc;

use crate::implicit_packages::IMPLICIT_PACKAGES;
#[cfg(not(slim))]
use crate::plugin::Expander;
use crate::project::Host;
#[cfg(not(slim))]
use crate::project::PackageSelection;
#[cfg(not(slim))]
use crate::test_ui;

pub(super) struct Memory(pub(super) BTreeMap<PathBuf, String>);

impl Host for Memory {
    // its programs name official packages no manifest declares

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    // UI fixtures load the real package as virtual sources without its
    // manifest. As in the playground, the selected std supplies its prelude.
    // Other IDE fixtures exercise the imports of their own project.
    #[cfg(not(slim))]
    fn package_selection(&self) -> Option<PackageSelection> {
        self.0
            .values()
            .any(|text| test_ui::has_ui_blocks(text))
            .then_some(PackageSelection::Picker)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if let Some(t) = self.0.get(path) {
            return Ok(t.clone().into_bytes());
        }
        #[cfg(not(slim))]
        if path.starts_with(test_ui::src_dir()) {
            return fs::read(path);
        }
        Err(ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        path.strip_prefix("/p")
            .unwrap_or(path)
            .display()
            .to_string()
    }

    #[cfg(not(slim))]
    fn plugin(
        &self,
        package: &str,
        _component: Option<&Path>,
    ) -> Result<Arc<dyn Expander>, String> {
        if package == "ui" {
            Ok(test_ui::plugin())
        } else {
            Err(format!("no dependency provides plugin \"{package}\""))
        }
    }

    #[cfg(not(slim))]
    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        vec![("ui".to_owned(), None)]
    }

    #[cfg(not(slim))]
    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        vec![("ui".to_owned(), test_ui::src_dir())]
    }

    #[cfg(not(slim))]
    fn virtual_package_trusted(&self, package: &str) -> bool {
        package == "ui"
    }
}
