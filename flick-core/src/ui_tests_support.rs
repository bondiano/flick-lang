//! Shared test helpers for loading standalone `packages/ui` and `plugins/ui`
//! inside `flick-core` unit tests.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::slice;
use std::sync::{Arc, OnceLock};

use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::Interface;
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::ir;
use crate::plugin::{Expander, Native};
use crate::project::{self, Host, TargetOverride};
use crate::source::SourceMap;

/// Root directory of `packages/ui/src`.
pub(crate) fn src_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/ui/src")
}

/// The native `UiPlugin` expander for unit tests.
pub(crate) fn plugin() -> Arc<dyn Expander> {
    Arc::new(Native::new("ui", flick_plugin_ui::UiPlugin))
}

/// `PluginOf` callback resolving the `ui` head to `UiPlugin`.
pub(crate) fn plugin_of(head: &str) -> Option<Arc<dyn Expander>> {
    (head == "ui").then(plugin)
}

/// Use normal project checking for derived record schemas, services and
/// conditional host modules. The parser alone has no generated companions.
pub(crate) fn interfaces() -> &'static [Interface] {
    static INTERFACES: OnceLock<Vec<Interface>> = OnceLock::new();
    INTERFACES.get_or_init(|| {
        let order = fs::read_to_string(src_dir().join("modules.txt")).expect("ui module order");
        let mut text = String::from("module Probe exposing (probe)\n");
        for name in order
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
        {
            text.push_str("import ");
            text.push_str(name);
            text.push('\n');
        }
        text.push_str("probe : Unit\nlet probe = ()\n");
        compile_ui_project("Probe", &text, &TargetOverride::default())
            .expect("portable package checks")
            .modules
            .into_iter()
            .filter(|m| m.package.as_deref() == Some("ui"))
            .map(|m| Arc::unwrap_or_clone(m.interface))
            .collect()
    })
}

pub(crate) fn has_ui_blocks(text: &str) -> bool {
    text.contains("ui {")
}

/// Checks a single module with virtual `packages/ui` and `UiPlugin` attached,
/// returning all diagnostics (errors and warnings).
pub(crate) fn check_single_module(name: &str, text: &str) -> Vec<Diagnostic> {
    let path = PathBuf::from(format!("/{}.fl", name.replace('.', "/")));
    let host = SingleUiHost {
        path: path.clone(),
        text: text.to_owned(),
    };
    let mut sources = SourceMap::default();
    project::check(&host, &mut sources, None, slice::from_ref(&path))
}

struct SingleUiHost {
    path: PathBuf,
    text: String,
}

impl Host for SingleUiHost {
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
            Ok(plugin())
        } else {
            Err(format!("no dependency provides plugin \"{package}\""))
        }
    }
    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        vec![("ui".to_owned(), None)]
    }
    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        vec![("ui".to_owned(), src_dir())]
    }
    fn virtual_package_trusted(&self, package: &str) -> bool {
        package == "ui"
    }
}

/// Compiles a single module together with virtual `packages/ui` and `UiPlugin`,
/// returning the full [`project::Compilation`] (including any imported `ui` modules).
pub(crate) fn compile_ui_project(
    name: &str,
    text: &str,
    target: &TargetOverride,
) -> Result<project::Compilation, Vec<Diagnostic>> {
    let path = PathBuf::from(format!("/{}.fl", name.replace('.', "/")));
    let host = SingleUiHost {
        path: path.clone(),
        text: text.to_owned(),
    };
    let mut sources = SourceMap::default();
    let (mut diagnostics, compilation, _) = project::compile_for(
        &host,
        &mut sources,
        None,
        slice::from_ref(&path),
        None,
        Some(target),
        None,
    );
    diagnostics.retain(|d| d.severity == Severity::Error);
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok(compilation)
}

/// Compiles a single module with virtual `packages/ui` and `UiPlugin` attached.
pub(crate) fn compile_single_module(
    name: &str,
    text: &str,
) -> Result<(ir::Module, Interface), Vec<Diagnostic>> {
    let path = PathBuf::from(format!("/{}.fl", name.replace('.', "/")));
    let compilation = compile_ui_project(name, text, &TargetOverride::default())?;
    let compiled = compilation
        .modules
        .into_iter()
        .find(|m| m.path == path)
        .expect("compiled target module");
    Ok((
        (*compiled.ir).clone(),
        Arc::unwrap_or_clone(compiled.interface),
    ))
}
