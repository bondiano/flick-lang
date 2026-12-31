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
//!
//! Without the feature `compiler` the module only reads the text, which with
//! `machines` is all that the statechart view needs.
// what the compiler alone uses is left without a caller there
#![cfg_attr(not(feature = "compiler"), allow(dead_code, unused_imports))]

use std::cell::RefCell;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Arc;

use flick_core::diagnostics::Diagnostic;
#[cfg(not(target_arch = "wasm32"))]
use flick_core::diagnostics::codes;
use flick_core::diagnostics::render::json_events;
#[cfg(not(target_arch = "wasm32"))]
use flick_core::plugin::Expander;
use flick_core::project::{self, Analysis, ModuleCache};
use flick_core::source::{FileId, SourceMap};
use serde_json::Value;
use wasm_bindgen::prelude::*;

mod builtins;
#[cfg(feature = "compiler")]
mod compiler;
mod component;
#[cfg(feature = "compiler")]
mod format;
#[cfg(feature = "compiler")]
mod ide;
#[cfg(any(feature = "machines", not(target_arch = "wasm32")))]
mod machines;
mod packages;
mod plugins;
#[cfg(feature = "compiler")]
mod repl;
mod session_support;
mod utf16;
#[cfg(feature = "compiler")]
mod vm_build;

pub use builtins::{builtin_interfaces, install_builtin_interfaces};
#[cfg(feature = "compiler")]
pub use format::format;

pub use packages::offered_packages;
pub use plugins::{JsCompilerPlugin, PluginHostBridge};
#[cfg(feature = "compiler")]
pub use repl::ReplSession;
pub use utf16::{byte_offset, positions, utf16_offset};

use component::PreparedEmit;
use session_support::{DISPLAYED, Demo, Emitted, VirtualPackages, path};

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
        self.virtual_pkgs
            .register_package_json(package, files_json)?;
        self.reanalyse();
        Ok(())
    }

    /// Registers a browser-hosted `flick:plugin@0.7.0` WebAssembly compiler
    /// plugin for `package` in this session.
    pub fn register_plugin(&mut self, package: &str, plugin: JsCompilerPlugin) {
        self.virtual_pkgs.register_js_plugin(package, plugin);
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
