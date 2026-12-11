//! Live wasm32 browser REPL VM host ([`ReplVmSession`]).
//!
//! Holds one persistent [`flick_vm::session::VmSession`] across REPL phrases,
//! enforces `#992` browser sandbox defaults (console + browser clock/random on;
//! `fetch` gated behind `Capability::Net`, off by default; `fs`/`process`/`env`/
//! `ffi`/`plugins` denied as typed `CapabilityDenied` errors; fuel, heap, wall-
//! time and stack caps), steps phrases cooperatively for clean interruption,
//! returns `WireValue` JSON matching `runtime/src/rt/repl_value.ts` (with
//! explicit `Show` overrides), and exposes `.fvm` image save/load hooks.

mod config;
mod debug;
mod eval;
mod image;

use image::SaveSummary;

#[cfg(all(test, not(target_arch = "wasm32")))]
use std::sync::Arc;

use flick_vm::reference::HostMode;
#[cfg(all(test, not(target_arch = "wasm32")))]
use flick_vm::sandbox::WallClock;
use flick_vm::sandbox::{Capability, SandboxConfig, verify_image_bytes};
use flick_vm::session::{ExecutionTier, VmSession as InnerSession};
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
use debug::WebDebugger;
use eval::ActiveReplEval;

/// Live browser REPL VM session holding one persistent [`flick_vm::session::VmSession`].
#[wasm_bindgen]
pub struct ReplVmSession {
    inner: InnerSession,
    host_mode: HostMode,
    sandbox: SandboxConfig,
    program_args: Vec<String>,
    native: bool,
    force_region_guard_fail: bool,
    active: Option<ActiveReplEval>,
    debugger: WebDebugger,
    last_save: SaveSummary,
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
        let mut inner = InnerSession::with_sandbox(resolved.host_mode, resolved.sandbox.clone());
        inner.set_program_args(resolved.program_args.clone());
        inner.set_tier(if resolved.native {
            ExecutionTier::EngineNative
        } else {
            ExecutionTier::Engine
        });
        inner.set_force_region_guard_fail(resolved.force_region_guard_fail);
        Ok(Self {
            inner,
            host_mode: resolved.host_mode,
            sandbox: resolved.sandbox,
            program_args: resolved.program_args,
            native: resolved.native,
            force_region_guard_fail: resolved.force_region_guard_fail,
            active: None,
            debugger: WebDebugger::default(),
            last_save: SaveSummary::default(),
            #[cfg(target_arch = "wasm32")]
            host_js: None,
        })
    }

    /// Replaces the sandbox limits, capabilities, region toggle, and program args.
    pub fn set_config(&mut self, config_json: &str) -> Result<(), JsValue> {
        let resolved =
            parse_repl_config(Some(config_json)).map_err(|err| JsValue::from_str(&err))?;
        self.host_mode = resolved.host_mode;
        self.sandbox = resolved.sandbox.clone();
        self.program_args.clone_from(&resolved.program_args);
        self.native = resolved.native;
        self.force_region_guard_fail = resolved.force_region_guard_fail;
        self.inner.set_sandbox(resolved.sandbox);
        self.inner.set_program_args(resolved.program_args);
        self.inner.set_tier(if resolved.native {
            ExecutionTier::EngineNative
        } else {
            ExecutionTier::Engine
        });
        self.inner
            .set_force_region_guard_fail(resolved.force_region_guard_fail);
        Ok(())
    }

    /// Runs the Engine with or without native code, the browser WebAssembly
    /// regions (`ExecutionTier::EngineNative` or `ExecutionTier::Engine`).
    pub fn set_native_enabled(&mut self, enabled: bool) {
        self.native = enabled;
        self.inner.set_tier(if enabled {
            ExecutionTier::EngineNative
        } else {
            ExecutionTier::Engine
        });
    }

    /// Returns whether browser WebAssembly regions are enabled on this REPL session.
    #[must_use]
    pub fn native_enabled(&self) -> bool {
        self.native
    }

    /// Test hook: forces Wasm guard bailouts in native pure regions.
    pub fn set_force_region_guard_fail(&mut self, enabled: bool) {
        self.force_region_guard_fail = enabled;
        self.inner.set_force_region_guard_fail(enabled);
    }

    /// Returns JSON counters, cache size, invalidations, and live handle counts
    /// for browser WebAssembly regions.
    #[must_use]
    pub fn region_stats(&self) -> String {
        encode_region_stats(&self.inner).to_string()
    }

    /// Enables or disables the gated browser `fetch` (`Capability::Net`) capability.
    pub fn set_fetch_enabled(&mut self, enabled: bool) {
        if enabled {
            self.sandbox.capabilities.grant(Capability::Net);
        } else {
            self.sandbox.capabilities.revoke(Capability::Net);
        }
        self.inner.set_capabilities(self.sandbox.capabilities);
    }

    /// Returns whether `Capability::Net` (`fetch`) is currently granted.
    #[must_use]
    pub fn fetch_enabled(&self) -> bool {
        self.sandbox.capabilities.contains(Capability::Net)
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
            self.host_js = if boxed.is_some() {
                Some(callbacks)
            } else {
                None
            };
            self.inner.set_host_callbacks(boxed);
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            let _ = callbacks;
            self.inner.set_host_callbacks(None);
        }
    }

    /// Executes a host-provided fetch through the installed JS `fetch` callback
    /// after enforcing `Capability::Net` (denied by default).
    pub fn host_fetch(&mut self, request_json: &str) -> Result<String, JsValue> {
        let req = parse_fetch_request(request_json).map_err(|err| JsValue::from_str(&err))?;
        let resp = self
            .inner
            .host_fetch(&req)
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        Ok(encode_fetch_response(&resp).to_string())
    }

    /// Snapshots the live REPL VM session into self-framing `.fvm` bytes for `#1031`.
    pub fn save_image(&self) -> Result<Vec<u8>, JsValue> {
        self.inner
            .save_image_bytes(None)
            .map_err(|err| JsValue::from_str(&err.to_string()))
    }

    /// Verifies, decodes, and loads `.fvm` snapshot bytes into this REPL VM session.
    pub fn load_image(&mut self, bytes: &[u8]) -> Result<String, JsValue> {
        let image = verify_image_bytes(bytes).map_err(|err| JsValue::from_str(&err.to_string()))?;
        let entry = image.entry().map(|n| (n.module.clone(), n.name.clone()));
        let root = image
            .root_layer()
            .map(|n| (n.module.clone(), n.name.clone()));
        let report = self
            .inner
            .load_image(&image)
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        let payload = encode_load_report(
            &report,
            entry.as_ref().map(|(m, n)| (m.as_str(), n.as_str())),
            root.as_ref().map(|(m, n)| (m.as_str(), n.as_str())),
        );
        Ok(payload.to_string())
    }

    /// Unloads a module from the live session (used when rolling back a phrase).
    pub fn unload_module(&mut self, module: &str) -> Result<String, JsValue> {
        let report = self
            .inner
            .unload_module(module)
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        Ok(encode_unload_report(&report).to_string())
    }

    /// Resets the VM session to a fresh empty heap while preserving configured
    /// sandbox limits, capabilities, program args, and JS host callbacks.
    pub fn reset(&mut self) {
        self.active = None;
        self.debugger = WebDebugger::default();
        let _ = self.inner.shutdown();
        self.inner = self.fresh_inner();
    }

    /// Returns `true` if a cooperative phrase evaluation is suspended.
    #[must_use]
    pub fn has_active_eval(&self) -> bool {
        self.inner.has_active_eval()
    }

    /// Returns live accounted heap bytes in this session.
    #[must_use]
    pub fn heap_live_bytes(&self) -> usize {
        self.inner.heap_live_bytes()
    }

    /// Returns a JSON array of effect names currently handled by `:handle`.
    #[must_use]
    pub fn handled_effects(&self) -> String {
        json!(self.inner.handled_effects()).to_string()
    }

    /// Returns a JSON array of service names currently provided by `:provide`.
    #[must_use]
    pub fn provided_services(&self) -> String {
        json!(self.inner.provided_services()).to_string()
    }

    /// Returns buffered stdout for the active cooperative evaluation, if any.
    #[must_use]
    pub fn active_stdout(&self) -> Option<String> {
        self.inner.active_stdout().map(str::to_owned)
    }

    /// Returns buffered stderr for the active cooperative evaluation, if any.
    #[must_use]
    pub fn active_stderr(&self) -> Option<String> {
        self.inner.active_stderr().map(str::to_owned)
    }

    /// Releases all persistent roots and checks zero leaked heap slots.
    pub fn shutdown(&mut self) -> Result<(), JsValue> {
        self.active = None;
        self.inner.shutdown().map_err(|err| JsValue::from_str(&err))
    }
    pub(super) fn fresh_inner(&self) -> InnerSession {
        let mut fresh = InnerSession::with_sandbox(self.host_mode, self.sandbox.clone());
        fresh.set_program_args(self.program_args.clone());
        fresh.set_tier(if self.native {
            ExecutionTier::EngineNative
        } else {
            ExecutionTier::Engine
        });
        fresh.set_force_region_guard_fail(self.force_region_guard_fail);
        #[cfg(target_arch = "wasm32")]
        if let Some(host) = self.host_js.as_ref() {
            let boxed =
                JsHostCallbacks::new(host.clone()).map(|cb| Box::new(cb) as Box<dyn HostCallbacks>);
            fresh.set_host_callbacks(boxed);
        }
        fresh
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
impl ReplVmSession {
    pub(crate) fn set_native_host_callbacks(&mut self, callbacks: Option<Box<dyn HostCallbacks>>) {
        self.inner.set_host_callbacks(callbacks);
    }

    pub(crate) fn set_wall_clock(&mut self, clock: Arc<dyn WallClock>) {
        self.sandbox.limits = self.sandbox.limits.clone().with_clock(clock);
        self.inner.set_sandbox(self.sandbox.clone());
    }

    pub(crate) fn host_fetch_native(&mut self, request_json: &str) -> Result<Value, String> {
        let req = parse_fetch_request(request_json)?;
        let resp = self.inner.host_fetch(&req).map_err(|err| err.to_string())?;
        Ok(encode_fetch_response(&resp))
    }

    pub(crate) fn save_image_native(&self) -> Result<Vec<u8>, String> {
        self.inner
            .save_image_bytes(None)
            .map_err(|err| err.to_string())
    }

    pub(crate) fn load_image_native(&mut self, bytes: &[u8]) -> Result<Value, String> {
        let image = verify_image_bytes(bytes).map_err(|err| err.to_string())?;
        let entry = image.entry().map(|n| (n.module.clone(), n.name.clone()));
        let root = image
            .root_layer()
            .map(|n| (n.module.clone(), n.name.clone()));
        let report = self
            .inner
            .load_image(&image)
            .map_err(|err| err.to_string())?;
        Ok(encode_load_report(
            &report,
            entry.as_ref().map(|(m, n)| (m.as_str(), n.as_str())),
            root.as_ref().map(|(m, n)| (m.as_str(), n.as_str())),
        ))
    }

    pub(crate) fn shutdown_native(&mut self) -> Result<(), String> {
        self.active = None;
        self.inner.shutdown()
    }

    pub(crate) fn new_native(config_json: Option<&str>) -> Result<Self, String> {
        let resolved = parse_repl_config(config_json)?;
        let mut inner = InnerSession::with_sandbox(resolved.host_mode, resolved.sandbox.clone());
        inner.set_program_args(resolved.program_args.clone());
        inner.set_tier(if resolved.native {
            ExecutionTier::EngineNative
        } else {
            ExecutionTier::Engine
        });
        inner.set_force_region_guard_fail(resolved.force_region_guard_fail);
        Ok(Self {
            inner,
            host_mode: resolved.host_mode,
            sandbox: resolved.sandbox,
            program_args: resolved.program_args,
            native: resolved.native,
            force_region_guard_fail: resolved.force_region_guard_fail,
            active: None,
            debugger: WebDebugger::default(),
            last_save: SaveSummary::default(),
        })
    }
}
