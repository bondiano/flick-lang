//! Browser compiler-plugin bridge: wraps a JS-hosted `flick:plugin@0.7.0`
//! WebAssembly component (`PluginComponent`) as a safe `Expander` for
//! `flick-core` with synchronous re-entrant `Compiler` callbacks.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::mem;
use std::rc::Rc;

use flick_core::plugin::source::BlockSource;
use flick_core::plugin::{Expander, Failure};
use flick_plugin::{
    Arena, Artifact, Block, CallSite, Compiler as _, Completion, DeriveTarget, Diagnostic, Fact,
    Highlight, Hover, ModuleFacts, Namespace, Piece, PluginMetadata, ProjectionFact, Published,
    Request, Structure,
};
use serde::de::DeserializeOwned;
use wasm_bindgen::prelude::*;

#[wasm_bindgen]
extern "C" {
    /// Synchronous JS adapter implementing `flick:plugin@0.7.0` hooks.
    pub type JsCompilerPlugin;

    #[wasm_bindgen(method, getter)]
    fn id(this: &JsCompilerPlugin) -> String;

    #[wasm_bindgen(method, catch)]
    fn metadata(this: &JsCompilerPlugin) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn collect(
        this: &JsCompilerPlugin,
        blocks_json: &str,
        host: PluginHostBridge,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn publish(this: &JsCompilerPlugin, state_json: &str) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn load(this: &JsCompilerPlugin, path: &str, bytes: &[u8]) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn transform(this: &JsCompilerPlugin, program: &[u8]) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn emit(this: &JsCompilerPlugin, artifacts_json: &str) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn expand(
        this: &JsCompilerPlugin,
        block_json: &str,
        state_json: &str,
        host: PluginHostBridge,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn complete(
        this: &JsCompilerPlugin,
        block_json: &str,
        state_json: &str,
        offset: u32,
        member: bool,
        host: PluginHostBridge,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn hover(
        this: &JsCompilerPlugin,
        block_json: &str,
        state_json: &str,
        offset: u32,
        facts_json: &str,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn highlight(
        this: &JsCompilerPlugin,
        block_json: &str,
        state_json: &str,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn format(
        this: &JsCompilerPlugin,
        block_json: &str,
        state_json: &str,
        host: PluginHostBridge,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn derive(
        this: &JsCompilerPlugin,
        target_json: &str,
        class_name: &str,
        args_json: Option<String>,
        module_json: &str,
        state_json: &str,
        host: PluginHostBridge,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn check(
        this: &JsCompilerPlugin,
        block_json: &str,
        state_json: &str,
        facts_json: &str,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn check_structure(
        this: &JsCompilerPlugin,
        block_json: &str,
        facts_json: &str,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn check_calls(
        this: &JsCompilerPlugin,
        calls_json: &str,
        state_json: &str,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn project_facts(this: &JsCompilerPlugin, facts_json: &str) -> Result<String, JsValue>;
}

/// Re-entrant compiler callbacks passed to JS during a single plugin hook call.
#[wasm_bindgen]
pub struct PluginHostBridge {
    source: Rc<RefCell<Option<BlockSource>>>,
}

impl PluginHostBridge {
    fn with_source<T>(&self, f: impl FnOnce(&mut BlockSource) -> T) -> T {
        let mut guard = self.source.borrow_mut();
        let src = guard
            .as_mut()
            .expect("plugin compiler host invoked outside active call");
        f(src)
    }
}

#[wasm_bindgen]
impl PluginHostBridge {
    pub fn parse_hole(&self, kind: &str, start: u32, end: u32) -> String {
        let res = self.with_source(|src| match kind {
            "Expr" => src.parse_expr(start, end),
            "Ty" => src.parse_type(start, end),
            "Pat" => src.parse_pat(start, end),
            "Decl" => src.parse_decl(start, end),
            "Body" => src.parse_body(start, end),
            "Lines" => src.parse_lines(start, end),
            _ => Err(Diagnostic::error(
                format!("unknown hole kind `{kind}`"),
                flick_plugin::Span { start, end },
            )),
        });
        serde_json::to_string(&res).unwrap_or_default()
    }

    pub fn read_file(&self, path: &str) -> String {
        let res = self.with_source(|src| src.read_file(path));
        serde_json::to_string(&res).unwrap_or_default()
    }

    pub fn env(&self, name: &str) -> String {
        let res = self.with_source(|src| src.env(name));
        serde_json::to_string(&res).unwrap_or_default()
    }

    pub fn fetch(&self, request_json: &str) -> String {
        let res = match serde_json::from_str::<Request>(request_json) {
            Ok(req) => self.with_source(|src| src.fetch(&req)),
            Err(e) => Err(flick_plugin::ReachError::Failed(e.to_string())),
        };
        serde_json::to_string(&res).unwrap_or_default()
    }

    pub fn literal_of(&self, name: &str) -> String {
        let res = self.with_source(|src| src.literal_of(name));
        serde_json::to_string(&res).unwrap_or_default()
    }

    pub fn published(&self, name: &str) -> String {
        let res = self.with_source(|src| src.published(name));
        serde_json::to_string(&res).unwrap_or_default()
    }

    pub fn published_names(&self) -> String {
        let res = self.with_source(flick_plugin::Compiler::published_names);
        serde_json::to_string(&res).unwrap_or_default()
    }

    #[allow(clippy::needless_pass_by_value)]
    pub fn in_scope(&self, namespace: &str, fits: Option<String>) -> String {
        let ns = if namespace == "Type" {
            Namespace::Type
        } else {
            Namespace::Value
        };
        let res = self.with_source(|src| src.in_scope(ns, fits.as_deref()));
        serde_json::to_string(&res).unwrap_or_default()
    }
}

/// Restores the moved `BlockSource` even if JS throws an exception.
struct RestoreSource<'a> {
    slot: Rc<RefCell<Option<BlockSource>>>,
    target: &'a mut BlockSource,
}

impl Drop for RestoreSource<'_> {
    fn drop(&mut self) {
        if let Some(src) = self.slot.borrow_mut().take() {
            *self.target = src;
        }
    }
}

fn with_bridge<T>(source: &mut BlockSource, f: impl FnOnce(PluginHostBridge) -> T) -> T {
    let slot = Rc::new(RefCell::new(Some(mem::take(source))));
    let _restore = RestoreSource {
        slot: Rc::clone(&slot),
        target: source,
    };
    f(PluginHostBridge { source: slot })
}

thread_local! {
    static JS_PLUGINS: RefCell<Vec<Option<JsCompilerPlugin>>> = const { RefCell::new(Vec::new()) };
}

/// Safe `Send + Sync` handle referencing a `JsCompilerPlugin` stored in the
/// worker thread's local slab (single-threaded on `wasm32`).
pub(crate) struct JsPlugin {
    id: String,
    slot: usize,
}

impl JsPlugin {
    pub(crate) fn register(plugin: JsCompilerPlugin) -> Self {
        let id = plugin.id();
        let slot = JS_PLUGINS.with(|slab| {
            let mut slab = slab.borrow_mut();
            if let Some(pos) = slab.iter().position(Option::is_none) {
                slab[pos] = Some(plugin);
                pos
            } else {
                let pos = slab.len();
                slab.push(Some(plugin));
                pos
            }
        });
        Self { id, slot }
    }

    fn call<T>(
        &self,
        f: impl FnOnce(&JsCompilerPlugin) -> Result<T, JsValue>,
    ) -> Result<T, String> {
        JS_PLUGINS.with(|slab| {
            let slab = slab.borrow();
            let plugin = slab
                .get(self.slot)
                .and_then(Option::as_ref)
                .ok_or_else(|| format!("plugin `{}` is no longer registered", self.id))?;
            f(plugin).map_err(|err| {
                err.as_string()
                    .unwrap_or_else(|| format!("plugin `{}` threw a JS error", self.id))
            })
        })
    }
}

impl Drop for JsPlugin {
    fn drop(&mut self) {
        JS_PLUGINS.with(|slab| {
            if let Some(entry) = slab.borrow_mut().get_mut(self.slot) {
                *entry = None;
            }
        });
    }
}

fn parse_json<T: DeserializeOwned>(raw: &str) -> Result<T, String> {
    serde_json::from_str(raw).map_err(|e| format!("invalid plugin response JSON: {e}"))
}

fn parse_failure<T: DeserializeOwned>(raw: &str) -> Result<T, Failure> {
    let res: Result<T, Vec<Diagnostic>> = serde_json::from_str(raw)
        .map_err(|e| Failure::Broken(format!("invalid plugin JSON: {e}")))?;
    res.map_err(Failure::Refused)
}

impl Expander for JsPlugin {
    fn id(&self) -> &str {
        &self.id
    }

    fn metadata(&self) -> Result<PluginMetadata, String> {
        let raw = self.call(JsCompilerPlugin::metadata)?;
        parse_json(&raw)
    }

    fn collect(&self, blocks: &[Block], source: &mut BlockSource) -> Result<Vec<u8>, String> {
        let blocks_json = serde_json::to_string(blocks).map_err(|e| e.to_string())?;
        let raw = with_bridge(source, |host| self.call(|p| p.collect(&blocks_json, host)))?;
        parse_json(&raw)
    }

    fn publish(&self, state: &[u8]) -> Result<Vec<Published>, String> {
        let state_json = serde_json::to_string(state).map_err(|e| e.to_string())?;
        let raw = self.call(|p| p.publish(&state_json))?;
        parse_json(&raw)
    }

    fn load(&self, path: &str, bytes: &[u8]) -> Result<Arena, Failure> {
        let raw = self
            .call(|p| p.load(path, bytes))
            .map_err(Failure::Broken)?;
        parse_failure(&raw)
    }

    fn transform(&self, program: &[u8]) -> Result<Vec<u8>, Failure> {
        let raw = self
            .call(|p| p.transform(program))
            .map_err(Failure::Broken)?;
        parse_failure(&raw)
    }

    fn emit(&self, artifacts: &[Artifact]) -> Result<Vec<Artifact>, Failure> {
        let json = serde_json::to_string(artifacts).map_err(|e| Failure::Broken(e.to_string()))?;
        let raw = self.call(|p| p.emit(&json)).map_err(Failure::Broken)?;
        parse_failure(&raw)
    }

    fn expand(
        &self,
        block: &Block,
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<Arena, Failure> {
        let block_json =
            serde_json::to_string(block).map_err(|e| Failure::Broken(e.to_string()))?;
        let state_json =
            serde_json::to_string(state).map_err(|e| Failure::Broken(e.to_string()))?;
        let raw = with_bridge(source, |host| {
            self.call(|p| p.expand(&block_json, &state_json, host))
        })
        .map_err(Failure::Broken)?;
        parse_failure(&raw)
    }

    fn complete(
        &self,
        block: &Block,
        state: &[u8],
        offset: u32,
        member: bool,
        source: &mut BlockSource,
    ) -> Result<Vec<Completion>, String> {
        let block_json = serde_json::to_string(block).map_err(|e| e.to_string())?;
        let state_json = serde_json::to_string(state).map_err(|e| e.to_string())?;
        let raw = with_bridge(source, |host| {
            self.call(|p| p.complete(&block_json, &state_json, offset, member, host))
        })?;
        parse_json(&raw)
    }

    fn hover(
        &self,
        block: &Block,
        state: &[u8],
        offset: u32,
        facts: &[Fact],
    ) -> Result<Option<Hover>, String> {
        let block_json = serde_json::to_string(block).map_err(|e| e.to_string())?;
        let state_json = serde_json::to_string(state).map_err(|e| e.to_string())?;
        let facts_json = serde_json::to_string(facts).map_err(|e| e.to_string())?;
        let raw = self.call(|p| p.hover(&block_json, &state_json, offset, &facts_json))?;
        parse_json(&raw)
    }

    fn highlight(&self, block: &Block, state: &[u8]) -> Result<Vec<Highlight>, String> {
        let block_json = serde_json::to_string(block).map_err(|e| e.to_string())?;
        let state_json = serde_json::to_string(state).map_err(|e| e.to_string())?;
        let raw = self.call(|p| p.highlight(&block_json, &state_json))?;
        parse_json(&raw)
    }

    fn format(
        &self,
        block: &Block,
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<Option<Vec<Piece>>, String> {
        let block_json = serde_json::to_string(block).map_err(|e| e.to_string())?;
        let state_json = serde_json::to_string(state).map_err(|e| e.to_string())?;
        let raw = with_bridge(source, |host| {
            self.call(|p| p.format(&block_json, &state_json, host))
        })?;
        parse_json(&raw)
    }

    fn derive(
        &self,
        target: &DeriveTarget,
        class: &str,
        args: Option<&Block>,
        module: &[DeriveTarget],
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<Arena, Failure> {
        let target_json =
            serde_json::to_string(target).map_err(|e| Failure::Broken(e.to_string()))?;
        let args_json = args
            .map(serde_json::to_string)
            .transpose()
            .map_err(|e| Failure::Broken(e.to_string()))?;
        let module_json =
            serde_json::to_string(module).map_err(|e| Failure::Broken(e.to_string()))?;
        let state_json =
            serde_json::to_string(state).map_err(|e| Failure::Broken(e.to_string()))?;
        let raw = with_bridge(source, |host| {
            self.call(|p| {
                p.derive(
                    &target_json,
                    class,
                    args_json.clone(),
                    &module_json,
                    &state_json,
                    host,
                )
            })
        })
        .map_err(Failure::Broken)?;
        parse_failure(&raw)
    }

    fn check(
        &self,
        block: &Block,
        state: &[u8],
        facts: &[Fact],
    ) -> Result<Vec<Diagnostic>, String> {
        let block_json = serde_json::to_string(block).map_err(|e| e.to_string())?;
        let state_json = serde_json::to_string(state).map_err(|e| e.to_string())?;
        let facts_json = serde_json::to_string(facts).map_err(|e| e.to_string())?;
        let raw = self.call(|p| p.check(&block_json, &state_json, &facts_json))?;
        parse_json(&raw)
    }

    fn check_structure(&self, block: &Block, facts: &Structure) -> Result<Vec<Diagnostic>, String> {
        let block_json = serde_json::to_string(block).map_err(|e| e.to_string())?;
        let facts_json = serde_json::to_string(facts).map_err(|e| e.to_string())?;
        let raw = self.call(|p| p.check_structure(&block_json, &facts_json))?;
        parse_json(&raw)
    }

    fn check_calls(&self, calls: &[CallSite], state: &[u8]) -> Result<Vec<Diagnostic>, String> {
        let calls_json = serde_json::to_string(calls).map_err(|e| e.to_string())?;
        let state_json = serde_json::to_string(state).map_err(|e| e.to_string())?;
        let raw = self.call(|p| p.check_calls(&calls_json, &state_json))?;
        parse_json(&raw)
    }

    fn project_facts(&self, facts: &ModuleFacts) -> Result<Vec<ProjectionFact>, String> {
        let facts_json = serde_json::to_string(facts).map_err(|e| e.to_string())?;
        let raw = self.call(|p| p.project_facts(&facts_json))?;
        parse_json(&raw)
    }
}
