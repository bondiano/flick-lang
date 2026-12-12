//! Full REPL `.fvm` image save and atomic fresh-session load (`#1031`),
//! forwarding to [`flick_vm::repl_host::ReplHost`].

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use flick_core::iface::Interface;
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

use super::ReplVmSession;

#[wasm_bindgen]
impl ReplVmSession {
    /// Saves the live REPL VM heap, bytecode/IR, closed interfaces, and
    /// `repl_meta_cbor` into self-framing `.fvm` bytes (`Uint8Array`), skipping
    /// any unserializable host handles per `#988`.
    pub fn save_repl_image(
        &mut self,
        interfaces_cbor: &[u8],
        repl_meta_cbor: &[u8],
    ) -> Result<Vec<u8>, JsValue> {
        self.save_repl_image_impl(interfaces_cbor, repl_meta_cbor)
            .map_err(|err| JsValue::from_str(&err))
    }

    /// Returns `{ "moduleCount", "skippedHostResources" }` from the last
    /// [`Self::save_repl_image`] call.
    #[must_use]
    pub fn last_save_summary(&self) -> String {
        let summary = self.host.last_save_summary();
        json!({
            "moduleCount": summary.module_count,
            "skippedHostResources": summary.skipped_host_resources,
        })
        .to_string()
    }

    /// Verifies and atomically loads `.fvm` image bytes into a fresh
    /// `VmSession` (preserving the existing session if verification or linking
    /// fails) and returns `{ "loadedModules", "restoredValues", "replMetaB64" }`.
    pub fn load_repl_image(&mut self, bytes: &[u8]) -> Result<String, JsValue> {
        self.load_repl_image_impl(bytes)
            .map(|v| v.to_string())
            .map_err(|err| JsValue::from_str(&err))
    }
}

impl ReplVmSession {
    pub(crate) fn save_repl_image_impl(
        &mut self,
        interfaces_cbor: &[u8],
        repl_meta_cbor: &[u8],
    ) -> Result<Vec<u8>, String> {
        let interfaces: Vec<Interface> = if interfaces_cbor.is_empty() {
            Vec::new()
        } else {
            let mut rest = interfaces_cbor;
            ciborium::from_reader(&mut rest)
                .map_err(|err| format!("invalid interfaces CBOR: {err}"))?
        };
        let saved = self.host.save_repl_image(interfaces, |_| {
            Ok((!repl_meta_cbor.is_empty()).then(|| repl_meta_cbor.to_vec()))
        })?;
        Ok(saved.bytes)
    }

    pub(crate) fn load_repl_image_impl(&mut self, bytes: &[u8]) -> Result<Value, String> {
        let loaded = self.host.load_repl_image(bytes)?;
        self.active_wire = None;
        #[cfg(target_arch = "wasm32")]
        self.reinstall_host_callbacks();

        let repl_meta_b64 = loaded
            .repl_meta
            .as_deref()
            .map(|slice| BASE64.encode(slice));
        Ok(json!({
            "loadedModules": loaded.report.loaded_modules,
            "restoredValues": loaded.report.restored_values,
            "replMetaB64": repl_meta_b64,
            "droppedBreakpoints": loaded.dropped_breakpoints,
        }))
    }
}
