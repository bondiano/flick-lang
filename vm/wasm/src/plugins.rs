//! VM plugins in the browser build: each plugin is a JS object over a
//! component jco transpiled, as `vm/tools/wasm/plugin_bridge.mjs` makes
//! one, with values as JSON in the form of [`PluginValue`].

use std::sync::Arc;

use flick_vm::engine;
use flick_vm::plugins::{Buffer, Descriptor, PluginHost, PluginValue, Plugins};
use flick_vm::reference::{self, Heap, ProgramOutcome};
use flick_vm::sandbox::verify_image_bytes;
use serde_json::json;
use wasm_bindgen::JsCast;
use wasm_bindgen::prelude::*;

use crate::config::parse_session_config;

#[wasm_bindgen]
extern "C" {
    /// `{ describe(): string, invoke(intrinsic, name, args): string,
    /// runPass(name, bytecode): Uint8Array, adopt(bytes): string,
    /// take(handle): Uint8Array, release(handles) }`; a call throws the
    /// plugin's error. A buffer crosses as JSON, `{"handle": 0, "len": 2}`.
    pub type JsVmPlugin;

    #[wasm_bindgen(method, catch)]
    fn describe(this: &JsVmPlugin) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn invoke(
        this: &JsVmPlugin,
        intrinsic: bool,
        name: &str,
        args: &str,
    ) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch, js_name = runPass)]
    fn run_pass(this: &JsVmPlugin, name: &str, bytecode: &[u8]) -> Result<Vec<u8>, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn adopt(this: &JsVmPlugin, bytes: &[u8]) -> Result<String, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn take(this: &JsVmPlugin, handle: u32) -> Result<Vec<u8>, JsValue>;

    #[wasm_bindgen(method, catch)]
    fn release(this: &JsVmPlugin, handles: &[u32]) -> Result<(), JsValue>;
}

struct JsPlugin(JsVmPlugin);

fn message(error: &JsValue) -> String {
    error.as_string().unwrap_or_else(|| format!("{error:?}"))
}

impl JsPlugin {
    fn invoke(
        &self,
        intrinsic: bool,
        name: &str,
        args: &[PluginValue],
    ) -> Result<PluginValue, String> {
        let args = serde_json::to_string(args).map_err(|e| e.to_string())?;
        let result = self
            .0
            .invoke(intrinsic, name, &args)
            .map_err(|e| message(&e))?;
        serde_json::from_str(&result).map_err(|e| e.to_string())
    }
}

impl PluginHost for JsPlugin {
    fn describe(&self) -> Result<Descriptor, String> {
        let text = self.0.describe().map_err(|e| message(&e))?;
        serde_json::from_str(&text).map_err(|e| e.to_string())
    }

    fn invoke_intrinsic(&self, name: &str, args: &[PluginValue]) -> Result<PluginValue, String> {
        self.invoke(true, name, args)
    }

    fn invoke_host_function(
        &self,
        name: &str,
        args: &[PluginValue],
    ) -> Result<PluginValue, String> {
        self.invoke(false, name, args)
    }

    fn run_pass(&self, name: &str, bytecode: &[u8]) -> Result<Vec<u8>, String> {
        self.0.run_pass(name, bytecode).map_err(|e| message(&e))
    }

    // a browser build has no native regions to take core wasm in
    fn hot_intrinsic_wasm(&self, _name: &str) -> Result<Option<Vec<u8>>, String> {
        Ok(None)
    }

    fn adopt(&self, bytes: &[u8]) -> Result<Buffer, String> {
        let buffer = self.0.adopt(bytes).map_err(|e| message(&e))?;
        serde_json::from_str(&buffer).map_err(|e| e.to_string())
    }

    fn take(&self, handle: u32) -> Result<Vec<u8>, String> {
        self.0.take(handle).map_err(|e| message(&e))
    }

    fn release(&self, handles: &[u32]) -> Result<(), String> {
        self.0.release(handles).map_err(|e| message(&e))
    }
}

/// Runs `main` of the `.fvm` image `image` on Reference or the Engine with `plugins`,
/// under the sandbox of `config_json`, which must grant `plugins`. Returns
/// `{ "ok": true, "stdout": … }` or `{ "ok": false, "message": … }`.
#[wasm_bindgen]
#[allow(clippy::needless_pass_by_value)]
pub fn run_image_with_plugins(
    image: &[u8],
    tier: u8,
    plugins: Box<[JsValue]>,
    config_json: Option<String>,
) -> String {
    run(image, tier, plugins, config_json.as_deref())
        .unwrap_or_else(|message| json!({ "ok": false, "message": message }).to_string())
}

fn run(
    image: &[u8],
    tier: u8,
    hosts: Box<[JsValue]>,
    config: Option<&str>,
) -> Result<String, String> {
    let config = parse_session_config(config)?;
    let image = verify_image_bytes(image).map_err(|e| e.to_string())?;
    let entry = image.entry().ok_or("the image names no entry")?.clone();
    let mut loaded = Plugins::new();
    let mut ids = Vec::new();
    for host in hosts {
        let host = Arc::new(JsPlugin(host.unchecked_into()));
        let descriptor = loaded
            .load(host, config.sandbox.capabilities)
            .map_err(|e| e.to_string())?;
        ids.push(descriptor.id.clone());
    }
    // the browser cannot load the component an image carries, only its host's
    for plugin in image.plugins() {
        let id = plugin.id().map_err(|e| e.to_string())?;
        if !ids.contains(&id) {
            let package = &plugin.package;
            return Err(format!(
                "package `{package}` ships the VM plugin `{id}`, which this host does not supply"
            ));
        }
    }
    let interfaces: Vec<_> = image
        .interfaces()
        .iter()
        .map(|m| m.interface.clone())
        .collect();
    let linked = loaded
        .link(image.program(), &interfaces)
        .map_err(|e| e.to_string())?;
    let (program, root) = (image.program(), image.root_layer());
    let mut heap = Heap::new();
    let report = match tier {
        0 => reference::execute_main_with_plugins(
            &mut heap,
            program,
            &entry,
            root,
            config.host_mode,
            &config.sandbox,
            &linked,
            Vec::new(),
            None,
        ),
        _ => engine::execute_main_with_plugins(
            &mut heap,
            program,
            &entry,
            root,
            config.host_mode,
            &config.sandbox,
            &linked,
            Vec::new(),
            None,
        )
        .map_err(|e| e.to_string())?,
    };
    let stdout = report.stdout;
    let fault = match report.outcome {
        ProgramOutcome::Fault(error) => Some(error.to_string()),
        outcome => {
            let ok = matches!(outcome, ProgramOutcome::Returned(_));
            outcome.release(&mut heap).map_err(|e| e.to_string())?;
            (!ok).then(|| "main failed".to_owned())
        }
    };
    Ok(match fault {
        None => json!({ "ok": true, "stdout": stdout }),
        Some(message) => json!({ "ok": false, "message": message, "stdout": stdout }),
    }
    .to_string())
}
