//! JS interface to the Flick core for the playground on the site: one module,
//! analysed once for each change, its diagnostics, its component build request
//! and result validation, and what an editor asks of it, without Node or a file
//! system. The built-in modules are compiled into the core, so the module may
//! import them. Built for `wasm32-unknown-unknown` via wasm-bindgen.
//!
//! Code generation is decoupled from this module on `wasm32`: `prepare_emit`
//! emits a verified `flick:backend@0.1.0` `BuildRequest` and content-addressed
//! inputs for the pinned official `flick/js` component running in an isolated
//! browser worker, and `finish_emit` validates the returned `BuildResult` and
//! maps diagnostics back to UTF-16 editor positions.
//!
//! The core counts in UTF-8 bytes and an editor in UTF-16 units, so every
//! position crosses this boundary as a UTF-16 offset.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::Arc;

use flick_core::diagnostics::render::json_events;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ide::Ide;
#[cfg(not(target_arch = "wasm32"))]
use flick_core::plugin::Expander;
use flick_core::project::{self, Analysis, ModuleCache};
use flick_core::source::{FileId, SourceMap};
use flick_core::types::EvalBudget;
use serde_json::Value;
use wasm_bindgen::prelude::*;

mod builtins;
mod component;
mod format;
mod ide;
mod packages;
mod plugins;
mod repl;
mod session_support;
mod utf16;
mod vm_build;

pub use builtins::{builtin_interfaces, install_builtin_interfaces};
pub use format::format;

pub use packages::offered_packages;
pub use plugins::{JsCompilerPlugin, PluginHostBridge};
pub use repl::ReplSession;
pub use utf16::{byte_offset, positions, utf16_offset};

use component::{ComponentReply, PrepareReply, PreparedEmit};
use plugins::JsPlugin;
use session_support::{DISPLAYED, Demo, Emitted, VirtualPackages, has_errors, kind, path};

/// Version of the compiler in this build, e.g. `"0.1.0"`.
#[wasm_bindgen]
pub fn compiler_version() -> String {
    flick_core::VERSION.to_owned()
}

/// The module being edited, its last analysis, and the cache the next one
/// reuses: a revision parses and checks only what changed.
#[wasm_bindgen]
pub struct Session {
    text: String,
    sources: SourceMap,
    analysis: Analysis,
    cache: RefCell<ModuleCache>,
    /// The official packages the module sees: one selection for its check,
    /// the editor's queries and its emit.
    packages: Vec<&'static str>,
    /// Virtual source packages and Wasm compiler plugins registered in this session.
    virtual_pkgs: VirtualPackages,
    /// The analysis `emit` builds from: `Session::new`/`Session::analyse`
    /// keeps IR in `cache` so `emitted_mut` reuses it without re-checking.
    emitted: RefCell<Option<Box<Emitted>>>,
    /// The most recent prepared `flick:backend@0.1.0` request awaiting `finish_emit`.
    prepared: RefCell<Option<Box<PreparedEmit>>>,
    /// Contiguous packed `program` + declared inputs blob awaiting `take_prepared_blob`.
    prepared_blob: RefCell<Option<Vec<u8>>>,
    /// The most recent prepared isolated Wasm export request awaiting `finish_wasm_export_with_bytes`.
    prepared_wasm: RefCell<Option<Box<PreparedEmit>>>,
    /// Contiguous packed `program` + typed-memory inputs blob awaiting `take_prepared_wasm_blob`.
    prepared_wasm_blob: RefCell<Option<Vec<u8>>>,
    /// Encoded CBOR `memory::Program` blob awaiting `take_prepared_vm_blob`.
    prepared_vm_blob: Option<Vec<u8>>,
}

impl Default for Session {
    fn default() -> Self {
        Self::new()
    }
}

#[wasm_bindgen]
impl Session {
    #[wasm_bindgen(constructor)]
    #[must_use]
    pub fn new() -> Session {
        let mut sources = SourceMap::default();
        let mut cache = ModuleCache::default();
        cache.keep_ir(true);
        let packages = packages::initial();
        let virtual_pkgs = VirtualPackages::default();
        let analysis = project::analyze_rt_editor_with(
            &Demo::new("", &packages, &virtual_pkgs),
            &mut sources,
            None,
            &[path()],
            &mut cache,
        );
        Session {
            text: String::new(),
            sources,
            analysis,
            cache: RefCell::new(cache),
            packages,
            virtual_pkgs,
            emitted: RefCell::new(None),
            prepared: RefCell::new(None),
            prepared_blob: RefCell::new(None),
            prepared_wasm: RefCell::new(None),
            prepared_wasm_blob: RefCell::new(None),
            prepared_vm_blob: None,
        }
    }

    /// Registers a virtual source package (`files_json` maps paths relative to
    /// `src/`, e.g. `"Ui.fl"`, to Flick source text) for this session.
    pub fn register_package(&mut self, package: &str, files_json: &str) -> Result<(), JsValue> {
        let files: BTreeMap<String, String> = serde_json::from_str(files_json).map_err(|e| {
            JsValue::from_str(&format!("invalid package bundle for `{package}`: {e}"))
        })?;
        self.virtual_pkgs.register_package(package, files);
        self.reanalyse();
        Ok(())
    }

    /// Registers a browser-hosted `flick:plugin@0.7.0` WebAssembly compiler
    /// plugin for `package` in this session.
    pub fn register_plugin(&mut self, package: &str, plugin: JsCompilerPlugin) {
        self.virtual_pkgs
            .register_plugin(package, Arc::new(JsPlugin::register(plugin)));
        self.reanalyse();
    }

    /// Selects the official packages the module sees, of those the
    /// playground offers, with the ones they use; it gives what it selected.
    /// The module is analysed again against them.
    // wasm-bindgen takes a JS array only by value
    #[allow(clippy::needless_pass_by_value)]
    pub fn select_packages(&mut self, names: Vec<String>) -> Vec<String> {
        let selected = packages::selection(packages::PLAYGROUND, &names);
        if selected != self.packages {
            self.packages = selected;
            self.reanalyse();
        }
        packages::names(&self.packages)
    }

    /// Analyses `source`, unless it is the text analysed last, and gives its
    /// diagnostics as a JSON array of the events `flick check --diagnostics
    /// json` writes, positions in UTF-16 (see [`positions`]).
    pub fn update(&mut self, source: &str) -> String {
        self.analyse(source);
        self.diagnostics(&self.sources, &self.analysis.diagnostics)
            .to_string()
    }

    /// Prepares a `flick:backend@0.1.0` `BuildRequest` and packed binary blob
    /// for the pinned official `flick/js` component.
    ///
    /// Returns either `{ "status": "done", "emitted": <Emitted> }` when the
    /// frontend already failed, or `{ "status": "ready", "pin", "request",
    /// "program_range", "input_ranges" }` to dispatch with [`Self::take_prepared_blob`]
    /// to the isolated backend worker.
    pub fn prepare_emit(&self, profile: &str, include_declarations: bool) -> String {
        let mut emitted = self.emitted_mut();
        let Emitted {
            analysis, sources, ..
        } = &mut *emitted;
        match component::prepare(profile, include_declarations, analysis, sources) {
            Ok(prepared) => {
                let mut wire_request = prepared.request.clone();
                let program_len = wire_request.program.len();
                let total_input_len: usize = prepared.inputs.values().map(Vec::len).sum();
                let mut blob = Vec::with_capacity(program_len + total_input_len);
                blob.extend_from_slice(&wire_request.program);
                wire_request.program.clear();
                let mut input_ranges = BTreeMap::new();
                for (id, bytes) in &prepared.inputs {
                    let offset = blob.len();
                    blob.extend_from_slice(bytes);
                    input_ranges.insert(id.clone(), [offset, bytes.len()]);
                }
                let reply = PrepareReply::Ready {
                    pin: prepared.request.backend.clone(),
                    request: Box::new(wire_request),
                    program_range: [0, program_len],
                    input_ranges,
                };
                *self.prepared_blob.borrow_mut() = Some(blob);
                *self.prepared.borrow_mut() = Some(Box::new(prepared));
                serde_json::to_string(&reply).expect("prepare reply serializes")
            }
            Err((diagnostics, dts_diagnostics)) => {
                *self.prepared.borrow_mut() = None;
                *self.prepared_blob.borrow_mut() = None;
                let mut out = Self::empty_output();
                out["diagnostics"] = self.diagnostics(sources, &diagnostics);
                out["dts_diagnostics"] = self.diagnostics(sources, &dts_diagnostics);
                serde_json::to_string(&PrepareReply::Done { emitted: out })
                    .expect("prepare error reply serializes")
            }
        }
    }

    /// Returns and clears the packed binary `program` + declared inputs blob
    /// from the most recent `"ready"` [`Self::prepare_emit`] call.
    pub fn take_prepared_blob(&self) -> Vec<u8> {
        self.prepared_blob.borrow_mut().take().unwrap_or_default()
    }

    /// Prepares a `flick:backend@0.1.0` `BuildRequest` and packed binary blob
    /// for the pinned official `flick/native` (`wasm32`) backend carrying a
    /// validated `#2526` `TypedMemoryProgram` projection (`#2538`).
    pub fn prepare_wasm_export(&self, profile: &str) -> String {
        let mut emitted = self.emitted_mut();
        let Emitted {
            analysis, sources, ..
        } = &mut *emitted;
        let (reply_json, state) =
            component::prepare_wasm_export_json(profile, analysis, sources, |s, d| {
                self.diagnostics(s, d)
            });
        let (prepared, blob) = match state {
            Some((p, b)) => (Some(Box::new(p)), Some(b)),
            None => (None, None),
        };
        *self.prepared_wasm.borrow_mut() = prepared;
        *self.prepared_wasm_blob.borrow_mut() = blob;
        reply_json
    }

    /// Returns and clears the packed binary blob from the most recent `"ready"`
    /// [`Self::prepare_wasm_export`] call.
    pub fn take_prepared_wasm_blob(&self) -> Vec<u8> {
        self.prepared_wasm_blob
            .borrow_mut()
            .take()
            .unwrap_or_default()
    }

    /// Lowers the current module for whole-program Flick VM execution (`#2541`).
    pub fn build_vm(&mut self, profile: &str, mode: &str) -> String {
        self.prepared_vm_blob = None;
        let (reply_json, blob) = {
            let emitted = self.emitted_mut();
            vm_build::build_vm_json(
                profile,
                mode,
                &emitted.analysis,
                &emitted.sources,
                |s, d| self.diagnostics(s, d),
            )
        };
        self.prepared_vm_blob = blob;
        reply_json
    }

    /// Returns and clears the CBOR `memory::Program` blob from [`Self::build_vm`].
    pub fn take_prepared_vm_blob(&mut self) -> Vec<u8> {
        self.prepared_vm_blob.take().unwrap_or_default()
    }

    /// Validates a narrow binary/IR `flick:backend@0.1.0` reply returned by the
    /// isolated browser Wasm export worker (`#2538`).
    pub fn finish_wasm_export_with_bytes(
        &self,
        profile: &str,
        result_json: &str,
        artifact_blob: &[u8],
    ) -> String {
        let prepared = self.prepared_wasm.borrow_mut().take();
        *self.prepared_wasm_blob.borrow_mut() = None;
        let emitted = self.emitted_mut();
        component::finish_wasm_export_json(
            prepared.as_deref(),
            profile,
            result_json,
            artifact_blob,
            |d| self.diagnostics(&emitted.sources, d),
        )
    }

    /// Validates the `flick:backend@0.1.0` `BuildResult` (or error diagnostics)
    /// returned by the isolated backend worker, slicing artifact bytes from
    /// `artifact_blob` when `artifact_ranges` is present, and builds the
    /// playground `Emitted` JSON payload with UTF-16 editor positions.
    pub fn finish_emit_with_bytes(
        &self,
        profile: &str,
        include_declarations: bool,
        result_json: &str,
        artifact_blob: &[u8],
    ) -> String {
        let prepared = self.prepared.borrow_mut().take();
        *self.prepared_blob.borrow_mut() = None;
        let emitted = self.emitted_mut();
        let sources = &emitted.sources;
        let analysis = &emitted.analysis;
        let Some(prepared) = prepared else {
            let mut out = Self::empty_output();
            let diag = Diagnostic::new(
                codes::P013,
                Severity::Error,
                "finish_emit called without a matching prepare_emit",
            );
            out["diagnostics"] = self.diagnostics(sources, &[diag]);
            out["dts_diagnostics"] = Value::Array(Vec::new());
            return out.to_string();
        };
        if prepared.profile != profile || prepared.include_declarations != include_declarations {
            let mut out = Self::empty_output();
            let diag = Diagnostic::new(
                codes::P013,
                Severity::Error,
                "finish_emit profile or declaration options differ from prepare_emit",
            );
            out["diagnostics"] = self.diagnostics(sources, &[diag]);
            out["dts_diagnostics"] = Value::Array(Vec::new());
            return out.to_string();
        }
        let reply = match ComponentReply::from_json_str(result_json) {
            Ok(reply) => reply,
            Err(error) => ComponentReply::TransportError {
                message: format!("invalid backend worker reply JSON: {error}"),
            },
        };
        let (artifacts, diagnostics) = component::finish(&prepared, reply, artifact_blob);
        let mut out = if has_errors(&diagnostics) {
            Self::empty_output()
        } else {
            Self::output(artifacts, include_declarations, analysis)
        };
        out["diagnostics"] = self.diagnostics(sources, &diagnostics);
        out["dts_diagnostics"] = self.diagnostics(sources, &prepared.dts_diagnostics);
        out.to_string()
    }

    /// Validates the `flick:backend@0.1.0` `BuildResult` (or error diagnostics)
    /// returned by the isolated backend worker and builds the playground
    /// `Emitted` JSON payload with UTF-16 editor positions.
    pub fn finish_emit(
        &self,
        profile: &str,
        include_declarations: bool,
        result_json: &str,
    ) -> String {
        self.finish_emit_with_bytes(profile, include_declarations, result_json, &[])
    }

    /// `{ "js", "dts", "files", "entry", "diagnostics", "dts_diagnostics" }`
    /// for the last analysed module as `flick build --profile <profile>
    /// --declarations` writes it. On native targets, drives the exact same
    /// `prepare_emit` -> `flick/js` component contract -> `finish_emit` path.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn emit(&self, profile: &str) -> String {
        self.emit_via_component(profile, false)
    }

    /// The normal emit plus declaration files for resolving re-exported signatures.
    #[cfg(not(target_arch = "wasm32"))]
    pub fn emit_declarations(&self, profile: &str) -> String {
        self.emit_via_component(profile, true)
    }

    /// `{ "text", "from", "to" }`: what hovering at the UTF-16 offset `at`
    /// shows, as Markdown, and the range it is about; `null` for nothing.
    pub fn hover(&self, at: u32) -> String {
        self.hover_with_budget(at, EvalBudget::INTERACTIVE.steps)
    }

    /// [`Session::hover`] with an explicit interactive reduction step budget.
    pub fn hover_with_budget(&self, at: u32, max_steps: u32) -> String {
        let Some(file) = self.file() else {
            return "null".to_owned();
        };
        let ide = Ide {
            analysis: &self.analysis,
            sources: &self.sources,
        };
        let budget = EvalBudget {
            steps: max_steps,
            ..EvalBudget::INTERACTIVE
        };
        ide.hover_with_options(file, byte_offset(&self.text, at), budget, None)
            .ok()
            .flatten()
            .map_or_else(
                || "null".to_owned(),
                |(text, (start, end))| ide::hover_json(&self.text, &text, start, end),
            )
    }

    /// A JSON array of `{ "label", "kind", "detail" }`: what may stand at the
    /// UTF-16 offset `at`; `dotted` when a `.` was just typed.
    pub fn complete(&self, at: u32, dotted: bool) -> String {
        let Some(file) = self.file() else {
            return "[]".to_owned();
        };
        let ide = Ide {
            analysis: &self.analysis,
            sources: &self.sources,
        };
        let items: Vec<ide::CompletionObj> = ide
            .complete(file, byte_offset(&self.text, at), dotted)
            .into_iter()
            .map(|c| ide::CompletionObj {
                label: c.label,
                kind: kind(c.kind),
                detail: c.detail,
            })
            .collect();
        serde_json::to_string(&items).unwrap_or_default()
    }
}

impl Session {
    /// Analyses `source`, unless it is the text analysed last.
    fn analyse(&mut self, source: &str) {
        if source != self.text {
            source.clone_into(&mut self.text);
            self.reanalyse();
        }
    }

    /// Analyses the text again, as after an edit or a new selection.
    fn reanalyse(&mut self) {
        self.sources = SourceMap::default();
        self.emitted = RefCell::new(None);
        self.prepared = RefCell::new(None);
        self.prepared_blob = RefCell::new(None);
        self.prepared_wasm = RefCell::new(None);
        self.prepared_wasm_blob = RefCell::new(None);
        self.prepared_vm_blob = None;
        let host = Demo::new(&self.text, &self.packages, &self.virtual_pkgs);
        let mut cache = self.cache.borrow_mut();
        self.analysis =
            project::analyze_rt_editor_with(&host, &mut self.sources, None, &[path()], &mut cache);
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub fn register_native_plugin(&mut self, package: &str, plugin: Arc<dyn Expander>) {
        self.virtual_pkgs.register_plugin(package, plugin);
        self.reanalyse();
    }

    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn register_test_ui(&mut self) {
        populate_test_ui(&mut self.virtual_pkgs);
        self.reanalyse();
    }

    fn file(&self) -> Option<FileId> {
        self.analysis
            .modules
            .iter()
            .find(|m| m.path == path())
            .map(|m| m.file)
    }

    fn diagnostics(&self, sources: &SourceMap, diagnostics: &[Diagnostic]) -> Value {
        let mut events =
            serde_json::to_value(json_events(sources, diagnostics).collect::<Vec<_>>())
                .expect("diagnostic events serialize");
        positions(&self.text, &mut events);
        events
    }
}

/// What a diagnostic code means and what to do about it, as Markdown; empty
/// for a code the compiler does not have.
#[cfg(not(target_arch = "wasm32"))]
#[wasm_bindgen]
pub fn explain(code: &str) -> String {
    codes::lookup(code).map_or_else(String::new, |info| info.explain.to_owned())
}

#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) use tests::populate_test_ui;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod emit_tests;

#[cfg(test)]
mod emit_binary_tests;

#[cfg(all(test, not(target_arch = "wasm32")))]
mod opt_parity_tests;

#[cfg(test)]
mod selection_tests;
