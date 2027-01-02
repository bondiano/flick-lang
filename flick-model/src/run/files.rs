//! The host of programs on disk.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{fs, io};

use flick_core::implicit_packages::IMPLICIT_PACKAGES;
use flick_core::plugin::{Expander, Native};
use flick_core::project::Host;
use flick_plugin_machine::MachinePlugin;

/// The packages of the repository, beside the implicit ones, that a program
/// sees without a manifest.
const PACKAGES: [&str; 2] = ["ui", "machine"];

/// Files on disk, with the implicit packages and [`PACKAGES`] for every
/// module.
pub struct Files;

impl Host for Files {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        fs::read(path)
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
        match package {
            "ui" => Ok(Arc::new(Native::new("ui", flick_plugin_ui::UiPlugin))),
            "machine" => Ok(Arc::new(Native::new("machine", MachinePlugin))),
            _ => Err(format!("no dependency provides plugin \"{package}\"")),
        }
    }

    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        PACKAGES.map(|name| (name.to_owned(), None)).into()
    }

    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        let packages = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
        PACKAGES
            .map(|name| (name.to_owned(), packages.join(name).join("src")))
            .into()
    }

    fn virtual_package_trusted(&self, package: &str) -> bool {
        PACKAGES.contains(&package)
    }
}
