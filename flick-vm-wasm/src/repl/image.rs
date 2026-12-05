//! Full REPL `.fvm` image save and atomic fresh-session load (`#1031`).
//!
//! Pairs [`super::ReplVmSession`] with `flick_wasm::ReplSession`'s exported
//! phrase interfaces and opaque `repl_meta` CBOR payload so `:image save`,
//! `:image load`, and reload autosave preserve live `Ref` cells, closures, and
//! globals without re-running effects.

use std::io::Cursor;
use std::mem;

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use flick_core::iface::Interface;
use flick_vm::sandbox::verify_image_bytes;
use serde_json::{Value, json};
use wasm_bindgen::prelude::*;

use super::ReplVmSession;

#[derive(Debug, Clone, Default)]
pub(super) struct SaveSummary {
    pub module_count: usize,
    pub skipped_host_resources: Vec<String>,
}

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
        json!({
            "moduleCount": self.last_save.module_count,
            "skippedHostResources": self.last_save.skipped_host_resources,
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
        if !interfaces_cbor.is_empty() {
            let mut cursor = Cursor::new(interfaces_cbor);
            let interfaces: Vec<Interface> = ciborium::from_reader(&mut cursor)
                .map_err(|err| format!("invalid interfaces CBOR: {err}"))?;
            for iface in interfaces {
                self.inner.register_module_interface(iface);
            }
        }

        let (mut image, skipped_globals) = self
            .inner
            .save_image_lossy(None)
            .map_err(|err| err.to_string())?;

        let module_count = image.modules().len();
        let skipped: Vec<String> = skipped_globals
            .into_iter()
            .map(|(g, kind)| format!("{}.{} ({kind})", g.module, g.name))
            .collect();

        if !repl_meta_cbor.is_empty() {
            image = image.with_repl_meta(repl_meta_cbor.to_vec());
        }
        let bytes = image.encode().map_err(|err| err.to_string())?;

        self.last_save = SaveSummary {
            module_count,
            skipped_host_resources: skipped,
        };
        Ok(bytes)
    }

    pub(crate) fn load_repl_image_impl(&mut self, bytes: &[u8]) -> Result<Value, String> {
        let image = verify_image_bytes(bytes).map_err(|err| err.to_string())?;
        let mut fresh = self.fresh_inner();
        let report = fresh.load_image(&image).map_err(|err| err.to_string())?;

        self.active = None;
        let _ = self.inner.shutdown();
        self.inner = fresh;
        // The image starts a new session, whose functions are not the ones
        // the breakpoints named.
        let dropped = mem::take(&mut self.debugger).breakpoint_count();

        let repl_meta_b64 = image.repl_meta().map(|slice| BASE64.encode(slice));
        Ok(json!({
            "loadedModules": report.loaded_modules,
            "restoredValues": report.restored_values,
            "replMetaB64": repl_meta_b64,
            "droppedBreakpoints": dropped,
        }))
    }
}
