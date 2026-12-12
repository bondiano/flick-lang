//! Live wasm32 browser REPL VM host ([`ReplVmSession`]).
//!
//! Thin `wasm-bindgen` + JSON bridge over [`flick_vm::repl_host::ReplHost`],
//! enforcing `#992` browser sandbox defaults, bridging JS host callbacks and
//! browser WebAssembly regions, encoding `WireValue` JSON matching
//! `runtime/src/rt/repl_value.ts`, and exposing `.fvm` image save/load hooks.

mod config;
mod debug;
mod eval;
mod image;

#[cfg(all(test, not(target_arch = "wasm32")))]
use std::sync::Arc;

use flick_vm::repl_host::ReplHost;
use flick_vm::sandbox::Capability;
#[cfg(all(test, not(target_arch = "wasm32")))]
use flick_vm::sandbox::WallClock;
#[cfg(any(target_arch = "wasm32", test))]
use flick_vm::stdlib::HostCallbacks;
#[cfg(all(test, not(target_arch = "wasm32")))]
use serde_json::Value;
use serde_json::json;
use wasm_bindgen::prelude::*;

use crate::config::{
    encode_fetch_response, encode_load_report, encode_region_stats, encode_unload_report,
    parse_fetch_request,
};
#[cfg(target_arch = "wasm32")]
use crate::host::JsHostCallbacks;
use crate::regions::ensure_browser_region_backend;

use config::parse_repl_config;
use eval::ActiveWireMeta;

/// Live browser REPL VM session wrapping [`flick_vm::repl_host::ReplHost`].
#[wasm_bindgen]
pub struct ReplVmSession {
    host: ReplHost,
    active_wire: Option<ActiveWireMeta>,
    #[cfg(target_arch = "wasm32")]
    host_js: Option<JsValue>,
}

#[wasm_bindgen]
impl ReplVmSession {
    /// Creates a new browser REPL VM session with browser sandbox defaults.
    #[wasm_bindgen(constructor)]
    #[allow(clippy::needless_pass_by_value)]
    pub fn new(config_json: Option<String>) -> Result<Self, JsValue> {
        ensure_browser_region_backend();
        let resolved =
            parse_repl_config(config_json.as_deref()).map_err(|err| JsValue::from_str(&err))?;
        Ok(Self {
            host: ReplHost::with_config(resolved),
            active_wire: None,
            #[cfg(target_arch = "wasm32")]
            host_js: None,
        })
    }

    /// Replaces the sandbox limits, capabilities, region toggle, and program args.
    pub fn set_config(&mut self, config_json: &str) -> Result<(), JsValue> {
        let resolved =
            parse_repl_config(Some(config_json)).map_err(|err| JsValue::from_str(&err))?;
        self.host.set_config(resolved);
        Ok(())
    }

    /// Runs the Engine with or without native code, the browser WebAssembly
    /// regions (`ExecutionTier::EngineNative` or `ExecutionTier::Engine`).
    pub fn set_native_enabled(&mut self, enabled: bool) {
        self.host.set_native_enabled(enabled);
    }

    /// Returns whether browser WebAssembly regions are enabled on this REPL session.
    #[must_use]
    pub fn native_enabled(&self) -> bool {
        self.host.native_enabled()
    }

    /// Test hook: forces Wasm guard bailouts in native pure regions.
    pub fn set_force_region_guard_fail(&mut self, enabled: bool) {
        self.host.set_force_region_guard_fail(enabled);
    }

    /// Returns JSON counters, cache size, invalidations, and live handle counts
    /// for browser WebAssembly regions.
    #[must_use]
    pub fn region_stats(&self) -> String {
        encode_region_stats(self.host.session()).to_string()
    }

    /// Enables or disables the gated browser `fetch` (`Capability::Net`) capability.
    pub fn set_fetch_enabled(&mut self, enabled: bool) {
        if enabled {
            self.host.grant_capability(Capability::Net);
        } else {
            self.host.revoke_capability(Capability::Net);
        }
    }

    /// Returns whether `Capability::Net` (`fetch`) is currently granted.
    #[must_use]
    pub fn fetch_enabled(&self) -> bool {
        self.host.has_capability(Capability::Net)
    }

    /// Installs or clears the JS host callbacks (`writeStdout`, `writeStderr`,
    /// `currentTimeMillis`, `currentTimeNanos`, `monotonicTimeNanos`,
    /// `randomNext`, and gated `fetch`).
    #[allow(clippy::needless_pass_by_value)]
    pub fn set_host_callbacks(&mut self, callbacks: JsValue) {
        #[cfg(target_arch = "wasm32")]
        {
            let boxed = JsHostCallbacks::new(callbacks.clone())
                .map(|cb| Box::new(cb) as Box<dyn HostCallbacks>);
            self.host_js = boxed.is_some().then_some(callbacks);
            self.host.set_host_callbacks(boxed);
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            let _ = callbacks;
            self.host.set_host_callbacks(None);
        }
    }

    /// Executes a host-provided fetch through the installed JS `fetch` callback
    /// after enforcing `Capability::Net` (denied by default).
    pub fn host_fetch(&mut self, request_json: &str) -> Result<String, JsValue> {
        let req = parse_fetch_request(request_json).map_err(|err| JsValue::from_str(&err))?;
        let resp = self
            .host
            .host_fetch(&req)
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        Ok(encode_fetch_response(&resp).to_string())
    }

    /// Snapshots the live REPL VM session into self-framing `.fvm` bytes for `#1031`.
    pub fn save_image(&self) -> Result<Vec<u8>, JsValue> {
        self.host
            .save_image_bytes(None)
            .map_err(|err| JsValue::from_str(&err.to_string()))
    }

    /// Verifies, decodes, and loads `.fvm` snapshot bytes into this REPL VM session.
    pub fn load_image(&mut self, bytes: &[u8]) -> Result<String, JsValue> {
        let loaded = self
            .host
            .load_image_into_current(bytes)
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        let payload = encode_load_report(
            &loaded.report,
            loaded
                .entry
                .as_ref()
                .map(|n| (n.module.as_str(), n.name.as_str())),
            loaded
                .root_layer
                .as_ref()
                .map(|n| (n.module.as_str(), n.name.as_str())),
        );
        Ok(payload.to_string())
    }

    /// Unloads a module from the live session (used when rolling back a phrase).
    pub fn unload_module(&mut self, module: &str) -> Result<String, JsValue> {
        let report = self
            .host
            .unload_module(module)
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        Ok(encode_unload_report(&report).to_string())
    }

    /// Resets the VM session to a fresh empty heap while preserving configured
    /// sandbox limits, capabilities, program args, and JS host callbacks.
    pub fn reset(&mut self) {
        self.active_wire = None;
        self.host.reset();
        #[cfg(target_arch = "wasm32")]
        self.reinstall_host_callbacks();
    }

    /// Returns `true` if a cooperative phrase evaluation is suspended.
    #[must_use]
    pub fn has_active_eval(&self) -> bool {
        self.host.has_active_eval()
    }

    /// Returns live accounted heap bytes in this session.
    #[must_use]
    pub fn heap_live_bytes(&self) -> usize {
        self.host.heap_live_bytes()
    }

    /// Returns a JSON array of effect names currently handled by `:handle`.
    #[must_use]
    pub fn handled_effects(&self) -> String {
        json!(self.host.handled_effects()).to_string()
    }

    /// Returns a JSON array of service names currently provided by `:provide`.
    #[must_use]
    pub fn provided_services(&self) -> String {
        json!(self.host.provided_services()).to_string()
    }

    /// Returns buffered stdout for the active cooperative evaluation, if any.
    #[must_use]
    pub fn active_stdout(&self) -> Option<String> {
        self.host.active_stdout().map(str::to_owned)
    }

    /// Returns buffered stderr for the active cooperative evaluation, if any.
    #[must_use]
    pub fn active_stderr(&self) -> Option<String> {
        self.host.active_stderr().map(str::to_owned)
    }

    /// Releases all persistent roots and checks zero leaked heap slots.
    pub fn shutdown(&mut self) -> Result<(), JsValue> {
        self.active_wire = None;
        self.host.shutdown().map_err(|err| JsValue::from_str(&err))
    }
}

#[cfg(target_arch = "wasm32")]
impl ReplVmSession {
    pub(super) fn reinstall_host_callbacks(&mut self) {
        if let Some(host) = self.host_js.as_ref() {
            let boxed =
                JsHostCallbacks::new(host.clone()).map(|cb| Box::new(cb) as Box<dyn HostCallbacks>);
            self.host.set_host_callbacks(boxed);
        }
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
impl ReplVmSession {
    pub(crate) fn set_native_host_callbacks(&mut self, callbacks: Option<Box<dyn HostCallbacks>>) {
        self.host.set_host_callbacks(callbacks);
    }

    pub(crate) fn set_wall_clock(&mut self, clock: Arc<dyn WallClock>) {
        self.host.set_wall_clock(clock);
    }

    pub(crate) fn host_fetch_native(&mut self, request_json: &str) -> Result<Value, String> {
        let req = parse_fetch_request(request_json)?;
        let resp = self.host.host_fetch(&req).map_err(|err| err.to_string())?;
        Ok(encode_fetch_response(&resp))
    }

    pub(crate) fn save_image_native(&self) -> Result<Vec<u8>, String> {
        self.host
            .save_image_bytes(None)
            .map_err(|err| err.to_string())
    }

    pub(crate) fn load_image_native(&mut self, bytes: &[u8]) -> Result<Value, String> {
        let loaded = self
            .host
            .load_image_into_current(bytes)
            .map_err(|err| err.to_string())?;
        Ok(encode_load_report(
            &loaded.report,
            loaded
                .entry
                .as_ref()
                .map(|n| (n.module.as_str(), n.name.as_str())),
            loaded
                .root_layer
                .as_ref()
                .map(|n| (n.module.as_str(), n.name.as_str())),
        ))
    }

    pub(crate) fn shutdown_native(&mut self) -> Result<(), String> {
        self.active_wire = None;
        self.host.shutdown()
    }

    pub(crate) fn new_native(config_json: Option<&str>) -> Result<Self, String> {
        let resolved = parse_repl_config(config_json)?;
        Ok(Self {
            host: ReplHost::with_config(resolved),
            active_wire: None,
        })
    }
}
