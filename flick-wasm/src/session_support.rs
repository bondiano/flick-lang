//! Internal playground session helpers: cached emit analysis, native
//! component execution, artifact payload assembly, and the virtual `/Main.fl`
//! host.

use std::cell::RefMut;
use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_core::build;
use flick_core::diagnostics::{Diagnostic, Severity};
use flick_core::ide::CompletionKind;
use flick_core::implicit_packages::is_official_package;
use flick_core::plugin::Expander;
use flick_core::project::{self, Analysis, Host, PackageSelection};
use flick_core::sort::filled;
use flick_core::source::SourceMap;
use serde_json::{Value, json};

use crate::Session;

/// Host-registered virtual source packages and Wasm compiler plugins in a
/// browser playground [`Session`].
#[derive(Default)]
pub(crate) struct VirtualPackages {
    /// Virtual files per package, keyed by absolute path (`/packages/<pkg>/src/<Rel>`).
    pub(crate) sources: BTreeMap<String, BTreeMap<PathBuf, Vec<u8>>>,
    /// Compiler plugins registered per package name.
    pub(crate) plugins: BTreeMap<String, Arc<dyn Expander>>,
}

impl VirtualPackages {
    pub(crate) fn register_package(&mut self, package: &str, files: BTreeMap<String, String>) {
        let root = PathBuf::from(format!("/packages/{package}/src"));
        let mapped = filled(
            (files.into_iter()).map(|(rel, content)| (root.join(rel), content.into_bytes())),
        );
        self.sources.insert(package.to_owned(), mapped);
    }

    pub(crate) fn register_plugin(&mut self, package: &str, plugin: Arc<dyn Expander>) {
        self.plugins.insert(package.to_owned(), plugin);
    }
}

/// A cold analysis of the text it is of, with the sources its file ids name.
pub(crate) struct Emitted {
    pub(crate) text: String,
    pub(crate) analysis: Analysis,
    pub(crate) sources: SourceMap,
}

impl Session {
    /// The analysis of the current text with lowered modules populated, reusing
    /// `self.cache` when `self.text` was already checked by `analyse`.
    pub(crate) fn emitted_mut(&self) -> RefMut<'_, Emitted> {
        let stale = self
            .emitted
            .borrow()
            .as_ref()
            .is_none_or(|e| e.text != self.text);
        if stale {
            let mut sources = SourceMap::default();
            let mut cache = self.cache.borrow_mut();
            let analysis = project::analyze_rt_with(
                &Demo::new(&self.text, &self.packages, &self.virtual_pkgs),
                &mut sources,
                None,
                &[path()],
                &mut cache,
            );
            let emitted = Emitted {
                text: self.text.clone(),
                analysis,
                sources,
            };
            *self.emitted.borrow_mut() = Some(Box::new(emitted));
        }
        RefMut::map(self.emitted.borrow_mut(), |slot| {
            slot.as_deref_mut().expect("the analysis was just made")
        })
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn emit_via_component(&self, profile: &str, include_declarations: bool) -> String {
        let prepared_json = self.prepare_emit(profile, include_declarations);
        let prepared_value: Value =
            serde_json::from_str(&prepared_json).expect("prepare_emit returns valid JSON");
        if prepared_value["status"] == "done" {
            return prepared_value["emitted"].to_string();
        }
        let backend = flick_backend_js::Javascript;
        let descriptor = flick_backend::Backend::describe(&backend);
        let reply = {
            let prepared_ref = self.prepared.borrow();
            let prepared = prepared_ref
                .as_ref()
                .expect("prepare_emit stored prepared state");
            let reserved_paths: Vec<String> =
                prepared.shared_dts.iter().map(|a| a.path.clone()).collect();
            let deny_step = |_step: &flick_backend::ToolchainStep| {
                Err("browser host executes no toolchain steps".to_owned())
            };
            let deny_launch = |_launch: &flick_backend::Launch| {
                Err("browser host executes no native launches".to_owned())
            };
            let policy = flick_backend::Policy {
                toolchains: &[],
                environment: &[],
                reserved_paths: &reserved_paths,
                authorize_step: &deny_step,
                authorize_launch: &deny_launch,
                limits: flick_backend::Limits::default(),
            };
            match flick_backend::generate(
                &backend,
                &prepared.request,
                &policy,
                |id| prepared.inputs.get(id).cloned(),
                false,
            ) {
                Ok(generated) => json!({
                    "status": "ok",
                    "descriptor": descriptor,
                    "result": generated.result(),
                }),
                Err(flick_backend::Failure::Rejected(diagnostics)) => json!({
                    "status": "err",
                    "descriptor": descriptor,
                    "diagnostics": diagnostics,
                }),
                Err(why) => json!({
                    "status": "transport_error",
                    "message": why.to_string(),
                }),
            }
        };
        self.finish_emit(profile, include_declarations, &reply.to_string())
    }

    pub(crate) fn empty_output() -> Value {
        json!({ "js": null, "dts": null, "files": null, "entry": null, "tests": null })
    }

    pub(crate) fn output(
        artifacts: Vec<build::Artifact>,
        include_declarations: bool,
        analysis: &Analysis,
    ) -> Value {
        let stem = (analysis.compilation.modules.iter())
            .find(|m| m.path == path())
            .map(|m| m.name.replace('.', "/"));
        let declaration_entry = if include_declarations {
            stem.as_ref().map(|stem| format!("{stem}.d.ts"))
        } else {
            None
        };
        // `extend`, not `collect`: collecting into a map compiles a sort of
        // its own into this module, where the map's `insert` is already there
        let mut declarations = serde_json::Map::new();
        if include_declarations {
            declarations.extend(
                (artifacts.iter())
                    .filter(|a| {
                        a.path.ends_with(".d.ts")
                            && Some(a.path.as_str()) != declaration_entry.as_deref()
                    })
                    .map(|a| (a.path.clone(), Value::String(a.contents.clone()))),
            );
        }
        let contents = |path: &str| {
            (artifacts.iter())
                .find(|a| a.path == path)
                .map_or(Value::Null, |a| Value::String(a.contents.clone()))
        };
        let (js, dts) = stem.map_or((Value::Null, Value::Null), |stem| {
            (
                contents(&format!("{stem}.js")),
                contents(&format!("{stem}.d.ts")),
            )
        });
        let runner = build::runner_path(false);
        let entry = (artifacts.iter())
            .any(|a| a.path == runner)
            .then(|| Value::String(runner.to_owned()));
        let mut files = serde_json::Map::new();
        files.extend(
            (artifacts.into_iter())
                .filter(|a| Path::new(&a.path).extension().is_some_and(|e| e == "js"))
                .map(|a| (a.path, Value::String(a.contents))),
        );
        let mut output = json!({
            "js": js,
            "dts": dts,
            "files": files,
            "entry": entry.unwrap_or(Value::Null),
            "tests": analysis.compilation.modules.iter()
                .find(|m| m.path == path() && m.interface.exports_value("tests"))
                .map(|m| json!({ "module": m.name, "entry": format!("{}.js", m.name.replace('.', "/")) })),
        });
        if include_declarations {
            output["declarations"] = Value::Object(declarations);
            output["declaration_entry"] = declaration_entry.map_or(Value::Null, Value::String);
        }
        output
    }
}

pub(crate) fn has_errors(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(|d| d.severity == Severity::Error)
}

pub(crate) fn kind(kind: CompletionKind) -> &'static str {
    match kind {
        CompletionKind::Local => "local",
        CompletionKind::Value => "value",
        CompletionKind::Constructor => "constructor",
        CompletionKind::Type => "type",
        CompletionKind::Module => "module",
        CompletionKind::Field => "field",
        CompletionKind::Operation => "operation",
        CompletionKind::Keyword => "keyword",
    }
}

/// The one file of the playground, and how diagnostics name it.
pub(crate) fn path() -> PathBuf {
    PathBuf::from("/Main.fl")
}

pub(crate) const DISPLAYED: &str = "Main.fl";

/// A file system holding the playground's module plus any registered virtual
/// source packages and compiler plugins visible under the active selection.
pub(crate) struct Demo<'a> {
    text: &'a str,
    packages: &'a [&'static str],
    virtual_pkgs: Option<&'a VirtualPackages>,
}

impl<'a> Demo<'a> {
    pub(crate) fn new(
        text: &'a str,
        packages: &'a [&'static str],
        virtual_pkgs: &'a VirtualPackages,
    ) -> Self {
        Self {
            text,
            packages,
            virtual_pkgs: Some(virtual_pkgs),
        }
    }

    pub(crate) fn bare(text: &'a str, packages: &'a [&'static str]) -> Self {
        Self {
            text,
            packages,
            virtual_pkgs: None,
        }
    }

    fn package_selected(&self, package: &str) -> bool {
        self.packages.contains(&package) || !is_official_package(package)
    }
}

impl Host for Demo<'_> {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == self::path() {
            return Ok(self.text.as_bytes().to_vec());
        }
        if let Some(vp) = self.virtual_pkgs {
            for (pkg, files) in &vp.sources {
                if self.package_selected(pkg)
                    && let Some(bytes) = files.get(path)
                {
                    return Ok(bytes.clone());
                }
            }
        }
        Err(io::ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        path.strip_prefix("/").unwrap_or(path).display().to_string()
    }

    fn plugin(
        &self,
        package: &str,
        _component: Option<&Path>,
    ) -> Result<Arc<dyn Expander>, String> {
        if let Some(vp) = self.virtual_pkgs
            && self.package_selected(package)
            && let Some(plugin) = vp.plugins.get(package)
        {
            return Ok(Arc::clone(plugin));
        }
        Err(format!("no dependency provides plugin \"{package}\""))
    }

    fn packages(&self) -> Option<&[&'static str]> {
        Some(self.packages)
    }

    fn package_selection(&self) -> Option<PackageSelection> {
        Some(PackageSelection::Picker)
    }

    fn plugin_candidates(&self) -> Vec<(String, Option<PathBuf>)> {
        let Some(vp) = self.virtual_pkgs else {
            return Vec::new();
        };
        vp.plugins
            .keys()
            .filter(|pkg| self.package_selected(pkg))
            .map(|pkg| (pkg.clone(), None))
            .collect()
    }

    fn virtual_package_sources(&self) -> Vec<(String, PathBuf)> {
        let Some(vp) = self.virtual_pkgs else {
            return Vec::new();
        };
        vp.sources
            .keys()
            .filter(|pkg| self.package_selected(pkg))
            .map(|pkg| (pkg.clone(), PathBuf::from(format!("/packages/{pkg}/src"))))
            .collect()
    }

    fn virtual_package_trusted(&self, package: &str) -> bool {
        is_official_package(package)
    }
}
