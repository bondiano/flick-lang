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
use crate::resolve::{self, Module};
use crate::source::SourceMap;
use crate::syntax;
use crate::types::{self, ForeignBackendSpec, Watched};

/// Root directory of `packages/ui/src`.
pub(crate) fn src_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/ui/src")
}

/// The native `UiPlugin` expander for unit tests.
pub(crate) fn plugin() -> Arc<dyn Expander> {
    Arc::new(Native::new("ui", flick_plugin_ui::UiPlugin))
}

/// `PluginOf` callback resolving `ui` and `component` heads to `UiPlugin`.
pub(crate) fn plugin_of(head: &str) -> Option<Arc<dyn Expander>> {
    matches!(head, "ui" | "component").then(plugin)
}

/// Checked interfaces of all modules in `packages/ui/src` (in `modules.txt` order).
pub(crate) fn interfaces() -> &'static [Interface] {
    static INTERFACES: OnceLock<Vec<Interface>> = OnceLock::new();
    INTERFACES.get_or_init(|| {
        let dir = src_dir();
        let order =
            fs::read_to_string(dir.join("modules.txt")).expect("packages/ui/src/modules.txt");
        let builtins = types::builtins();
        let prelude = types::std_prelude();
        let mut checked: Vec<Interface> = Vec::new();
        for name in order
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
        {
            let file_path = dir.join(format!("{}.fl", name.replace('.', "/")));
            let text = fs::read_to_string(&file_path)
                .unwrap_or_else(|e| panic!("read {}: {e}", file_path.display()));
            let mut sources = SourceMap::default();
            let file = sources.add(file_path.display().to_string(), &text);
            let parse = syntax::parse(&text, file);
            assert!(
                parse.diagnostics.is_empty(),
                "ui module {name} parse errors: {:?}",
                parse.diagnostics
            );
            let mut mod_syntax = resolve::module_syntax(&parse.tree, &text, file);
            if prelude.is_some() {
                mod_syntax.import_implicitly(types::STD_PRELUDE, file);
            }
            let module = Module {
                name,
                file,
                text: &text,
                tree: &parse.tree,
                syntax: &mod_syntax,
                generated: resolve::NO_GENERATED,
            };
            let lookup = |wanted: &str| {
                checked
                    .iter()
                    .find(|i| i.module == wanted)
                    .or_else(|| builtins.iter().chain(prelude).find(|i| i.module == wanted))
                    .cloned()
            };
            let (mut interface, res_diags) = resolve::resolve(&module, &lookup);
            assert!(
                !res_diags.iter().any(|d| d.severity == Severity::Error),
                "ui module {name} resolve errors: {res_diags:?}"
            );
            let local = |m: &str| m == name || checked.iter().any(|i| i.module == m);
            let options = types::Options {
                local: &local,
                limits: types::Limits::default(),
                no_let_assert: false,
                thresholds: types::Thresholds::default(),
                watched: Watched::none(),
                stages_by_class: false,
                foreign_backend: ForeignBackendSpec::default_js(),
                validate_foreign_metadata: true,
                native_overrides: None,
                plugin_attributes: &[],
            };
            let (type_diags, _) =
                types::check_typed(&module, &lookup, builtins, options, &mut interface);
            assert!(
                !type_diags.iter().any(|d| d.severity == Severity::Error),
                "ui module {name} type errors: {type_diags:?}"
            );
            checked.push(interface);
        }
        checked
    })
}

/// Whether `text` uses `ui {` or `component ` plugin blocks.
pub(crate) fn has_ui_blocks(text: &str) -> bool {
    text.contains("ui {")
        || text
            .lines()
            .any(|l| l.trim_start().starts_with("component "))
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
    Ok(((*compiled.ir).clone(), compiled.interface))
}
