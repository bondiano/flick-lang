//! `wasm-bindgen` runtime interface to `flick-vm` for browsers and Node.js.
//!
//! Exposes a single-threaded cooperative [`VmSession`] that loads and saves
//! `.fvm` images from byte buffers (`Uint8Array`), enforces `#992` capability
//! and resource limits (with wall-clock deadlines backed by JS
//! `performance.now()` on `wasm32`), bridges console/clock/random/env/fetch
//! callbacks to the JS host, and steps long-running or infinite Flick
//! computations in bounded fuel slices (`start_eval` / `step` / `abandon`).

#![forbid(unsafe_code)]

#[cfg(all(test, not(target_arch = "wasm32")))]
mod cbor_tests;
mod config;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod disasm_tests;
mod host;
#[cfg(all(feature = "vm-plugins", target_arch = "wasm32"))]
mod plugins;
mod regions;
#[cfg(target_arch = "wasm32")]
mod regions_js;
mod repl;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod repl_debug_tests;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod repl_image_tests;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod repl_measure_tests;
#[cfg(all(test, not(target_arch = "wasm32")))]
mod repl_tests;
mod wire;

#[cfg(all(feature = "vm-plugins", target_arch = "wasm32"))]
pub use plugins::run_image_with_plugins;
pub use repl::ReplVmSession;

use flick_core::ir::cbor;
use flick_core::ir::memory::{Name, Program, validate_program};
use flick_vm::engine::{prepare, prepare_rooted};
use flick_vm::image::{compiler_hash, format_hash, memory_ir_hash};
use flick_vm::sandbox::verify_image_bytes;
use flick_vm::session::{
    ExecutionTier, SwapBinding, SwapDefinitionsRequest, VmSession as InnerSession,
};
use serde_json::{from_str, json};
use wasm_bindgen::prelude::*;
use wire::{NameJson, decode_memory_program_b64};

use config::{
    encode_eval_outcome, encode_fetch_response, encode_load_report, encode_region_stats,
    encode_step_outcome, encode_test_results, encode_unload_report, parse_fetch_request,
    parse_session_config,
};
#[cfg(target_arch = "wasm32")]
use flick_vm::stdlib::HostCallbacks;
#[cfg(target_arch = "wasm32")]
use host::JsHostCallbacks;

/// Returns the Flick compiler/runtime version string baked into this VM build.
#[wasm_bindgen]
pub fn vm_version() -> String {
    flick_core::VERSION.to_owned()
}

/// Returns the 64-character hex compiler compatibility hash expected by `.fvm` images.
#[wasm_bindgen]
pub fn image_compiler_hash() -> String {
    format_hash(&compiler_hash())
}

/// Returns the 64-character hex memory-IR schema hash expected by `.fvm` images.
#[wasm_bindgen]
pub fn image_memory_ir_hash() -> String {
    format_hash(&memory_ir_hash())
}

/// Returns the total number of live browser WebAssembly loop and pure-region
/// module handles currently retained across all sessions.
#[wasm_bindgen]
pub fn active_region_handles() -> u32 {
    regions::active_browser_region_handles()
}

/// Prepares a base64 CBOR `memory::Program` on the Engine without executing it and
/// returns `{ "ok": true, "view": DisasmView }` or `{ "ok": false, "message" }`.
#[wasm_bindgen]
#[allow(clippy::needless_pass_by_value)]
pub fn disassemble_bytecode(
    cbor_b64: &str,
    phrase_module: &str,
    entry_json: &str,
    root_json: Option<String>,
) -> String {
    let program = match decode_memory_program_b64(cbor_b64) {
        Ok(program) => program,
        Err(err) => return json!({ "ok": false, "message": err }).to_string(),
    };
    let entry: NameJson = match from_str(entry_json) {
        Ok(parsed) => parsed,
        Err(err) => {
            return json!({
                "ok": false,
                "message": format!("invalid entry JSON: {err}"),
            })
            .to_string();
        }
    };
    let root: Option<NameJson> = match root_json.as_deref() {
        Some(raw) if !raw.trim().is_empty() && raw.trim() != "null" => match from_str(raw) {
            Ok(parsed) => Some(parsed),
            Err(err) => {
                return json!({
                    "ok": false,
                    "message": format!("invalid root JSON: {err}"),
                })
                .to_string();
            }
        },
        _ => None,
    };
    let entry_name = entry.into_name();
    let prepared = if let Some(root_raw) = root {
        let root_name = root_raw.into_name();
        prepare_rooted(&program, &entry_name, &root_name)
    } else {
        prepare(&program, &entry_name)
    };
    match prepared {
        Ok(image) => json!({
            "ok": true,
            "view": image.inspect(phrase_module),
        })
        .to_string(),
        Err(err) => json!({
            "ok": false,
            "message": format!("bytecode preparation error: {err}"),
        })
        .to_string(),
    }
}

/// Single-threaded cooperative Flick VM session exposed to JavaScript hosts.
#[wasm_bindgen]
pub struct VmSession {
    inner: InnerSession,
}

#[wasm_bindgen]
impl VmSession {
    /// Creates a new VM session from an optional JSON configuration object.
    ///
    /// Defaults to the untrusted sandbox preset (zero external capabilities,
    /// conservative fuel/heap/wall-time/stack limits, live host mode).
    #[wasm_bindgen(constructor)]
    #[allow(clippy::needless_pass_by_value)]
    pub fn new(config_json: Option<String>) -> Result<Self, JsValue> {
        regions::ensure_browser_region_backend();
        let resolved =
            parse_session_config(config_json.as_deref()).map_err(|err| JsValue::from_str(&err))?;
        let mut inner = InnerSession::with_sandbox(resolved.host_mode, resolved.sandbox);
        inner.set_program_args(resolved.program_args);
        inner.set_tier(if resolved.native {
            ExecutionTier::EngineNative
        } else {
            ExecutionTier::Engine
        });
        inner.set_force_region_guard_fail(resolved.force_region_guard_fail);
        Ok(Self { inner })
    }

    /// Replaces the session's sandbox limits, capabilities, region toggle, and program args.
    pub fn set_config(&mut self, config_json: &str) -> Result<(), JsValue> {
        let resolved =
            parse_session_config(Some(config_json)).map_err(|err| JsValue::from_str(&err))?;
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
        self.inner.set_tier(if enabled {
            ExecutionTier::EngineNative
        } else {
            ExecutionTier::Engine
        });
    }

    /// Returns whether browser WebAssembly regions are enabled on this session.
    #[must_use]
    pub fn native_enabled(&self) -> bool {
        self.inner.tier() == ExecutionTier::EngineNative
    }

    /// Test hook: forces Wasm guard bailouts in native pure regions so callers
    /// can verify transparent bytecode fallback.
    pub fn set_force_region_guard_fail(&mut self, enabled: bool) {
        self.inner.set_force_region_guard_fail(enabled);
    }

    /// Returns JSON counters, cache size, invalidations, and live handle counts
    /// for browser WebAssembly regions.
    #[must_use]
    pub fn region_stats(&self) -> String {
        encode_region_stats(&self.inner).to_string()
    }

    /// Atomically hot-swaps the named top-level bindings (`[{ module, name }]`)
    /// from an encoded `.fvm` image into this live session, invalidating any
    /// affected cached native region instances.
    pub fn swap_definitions_from_image(
        &mut self,
        bytes: &[u8],
        targets_json: &str,
    ) -> Result<String, JsValue> {
        let image = verify_image_bytes(bytes).map_err(|err| JsValue::from_str(&err.to_string()))?;
        let raw_targets: Vec<NameJson> = from_str(targets_json)
            .map_err(|err| JsValue::from_str(&format!("invalid swap targets JSON: {err}")))?;
        let targets: Vec<SwapBinding> = raw_targets
            .into_iter()
            .map(|n| SwapBinding {
                name: n.into_name(),
                new_scheme: None,
            })
            .collect();
        let req = SwapDefinitionsRequest::new(image.program().clone(), targets).deferred();
        let report = self
            .inner
            .swap_definitions_ir(req)
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        Ok(json!({
            "swapped": report
                .swapped_bindings
                .iter()
                .map(|n| json!({ "module": n.module, "name": n.name }))
                .collect::<Vec<_>>(),
            "invalidated": report
                .invalidated_bindings
                .iter()
                .map(|n| json!({ "module": n.module, "name": n.name }))
                .collect::<Vec<_>>(),
        })
        .to_string())
    }

    /// Installs or clears the JS host callback object (`writeStdout`,
    /// `writeStderr`, `currentTimeMillis`, `currentTimeNanos`,
    /// `monotonicTimeNanos`, `randomNext`, `envVar`, `envVars`, `fetch`).
    #[allow(clippy::needless_pass_by_value)]
    pub fn set_host_callbacks(&mut self, callbacks: JsValue) {
        #[cfg(target_arch = "wasm32")]
        {
            let boxed =
                JsHostCallbacks::new(callbacks).map(|cb| Box::new(cb) as Box<dyn HostCallbacks>);
            self.inner.set_host_callbacks(boxed);
        }
        #[cfg(not(target_arch = "wasm32"))]
        {
            let _ = callbacks;
            self.inner.set_host_callbacks(None);
        }
    }

    /// Verifies, decodes, and links `.fvm` image bytes (`Uint8Array`) into this session.
    ///
    /// Returns a JSON object describing the loaded modules, globals, restored
    /// values, optional entry point, and optional root layer.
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

    /// Decodes a CBOR-encoded `memory::Program` (`Uint8Array`) directly into
    /// this session and sets its optional root service layer global (for
    /// example `Host.live`).
    #[allow(clippy::needless_pass_by_value)]
    pub fn load_program_cbor(
        &mut self,
        cbor: &[u8],
        root_module: Option<String>,
        root_name: Option<String>,
    ) -> Result<(), JsValue> {
        let root = match (root_module, root_name) {
            (Some(module), Some(name)) => Some(Name::new(&module, &name)),
            (None, None) => None,
            _ => {
                return Err(JsValue::from_str(
                    "root_module and root_name must both be provided or both omitted",
                ));
            }
        };
        let mut rest = cbor;
        let program: Program = cbor::read(&mut rest)
            .map_err(|err| JsValue::from_str(&format!("invalid CBOR memory IR: {err}")))?;
        validate_program(&program)
            .map_err(|err| JsValue::from_str(&format!("invalid memory IR: {err}")))?;
        self.inner.load_program(&program);
        self.inner.set_root_layer_name(root);
        Ok(())
    }

    /// Snapshots the live session into self-framing `.fvm` bytes (`Uint8Array`).
    #[allow(clippy::needless_pass_by_value)]
    pub fn save_image(
        &self,
        entry_module: Option<String>,
        entry_name: Option<String>,
    ) -> Result<Vec<u8>, JsValue> {
        let entry = match (entry_module, entry_name) {
            (Some(module), Some(name)) => Some(Name::new(&module, &name)),
            (None, None) => None,
            _ => {
                return Err(JsValue::from_str(
                    "entry_module and entry_name must both be provided or both omitted",
                ));
            }
        };
        self.inner
            .save_image_bytes(entry)
            .map_err(|err| JsValue::from_str(&err.to_string()))
    }

    /// Unloads a module from the live session and returns a JSON report.
    pub fn unload_module(&mut self, module: &str) -> Result<String, JsValue> {
        let report = self
            .inner
            .unload_module(module)
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        Ok(encode_unload_report(&report).to_string())
    }

    /// Returns a JSON array of all module names currently loaded in the session.
    pub fn loaded_modules(&self) -> String {
        let modules: Vec<String> = self.inner.loaded_modules().into_iter().collect();
        json!(modules).to_string()
    }

    /// Returns live accounted heap bytes in this session.
    pub fn heap_live_bytes(&self) -> usize {
        self.inner.heap_live_bytes()
    }

    /// Starts a cooperative evaluation of an already-loaded global (`module`,
    /// `name`). Returns JSON `{ "ok": true }` or `{ "ok": false, "outcome": ... }`.
    pub fn start_eval(&mut self, module: &str, name: &str, main_protocol: bool) -> String {
        let entry = Name::new(module, name);
        match self.inner.start_eval_loaded(&entry, main_protocol) {
            Ok(()) => json!({ "ok": true }).to_string(),
            Err(outcome) => json!({
                "ok": false,
                "outcome": encode_eval_outcome(&outcome),
            })
            .to_string(),
        }
    }

    /// Runs the active cooperative evaluation for up to `fuel` VM steps and
    /// returns a JSON `StepOutcome` (`yielded`, `completed`, `limitExceeded`,
    /// or `faulted`).
    pub fn step(&mut self, fuel: u32) -> String {
        let outcome = self.inner.step(u64::from(fuel));
        encode_step_outcome(&outcome).to_string()
    }

    /// Abandons the active cooperative evaluation, unwinding open scopes and
    /// running LIFO finalizers cleanly without corrupting the session.
    pub fn abandon(&mut self) -> String {
        let outcome = self.inner.abandon();
        encode_eval_outcome(&outcome).to_string()
    }

    /// Returns `true` if a cooperative evaluation is currently suspended.
    pub fn has_active_eval(&self) -> bool {
        self.inner.has_active_eval()
    }

    /// Returns buffered stdout for the active cooperative evaluation, if any.
    pub fn active_stdout(&self) -> Option<String> {
        self.inner.active_stdout().map(str::to_owned)
    }

    /// Returns buffered stderr for the active cooperative evaluation, if any.
    pub fn active_stderr(&self) -> Option<String> {
        self.inner.active_stderr().map(str::to_owned)
    }

    /// Executes a host-provided fetch through the installed JS `fetch` callback
    /// after enforcing `Capability::Net`.
    pub fn host_fetch(&mut self, request_json: &str) -> Result<String, JsValue> {
        let req = parse_fetch_request(request_json).map_err(|err| JsValue::from_str(&err))?;
        let resp = self
            .inner
            .host_fetch(&req)
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        Ok(encode_fetch_response(&resp).to_string())
    }

    /// Runs a loaded `Test` suite global (`module`, `name`) on an isolated
    /// counted heap and returns a JSON array of test case results.
    #[allow(clippy::needless_pass_by_value)]
    pub fn run_loaded_test_suite(
        &self,
        module: &str,
        name: &str,
        seed: i32,
        fuel_per_test: u32,
        skip_groups_json: Option<String>,
        filter: Option<String>,
    ) -> Result<String, JsValue> {
        let skip_groups: Vec<String> = match skip_groups_json.as_deref() {
            Some(raw) if !raw.trim().is_empty() => serde_json::from_str(raw)
                .map_err(|err| JsValue::from_str(&format!("invalid skip_groups JSON: {err}")))?,
            _ => Vec::new(),
        };
        let fuel = if fuel_per_test == 0 {
            u64::MAX
        } else {
            u64::from(fuel_per_test)
        };
        let entry = Name::new(module, name);
        let results = self
            .inner
            .run_loaded_test_suite_filtered(&entry, seed, fuel, &skip_groups, filter.as_deref())
            .map_err(|err| JsValue::from_str(&err.to_string()))?;
        Ok(encode_test_results(&results).to_string())
    }

    /// Releases all persistent session roots and verifies zero leaked heap slots.
    pub fn shutdown(&mut self) -> Result<(), JsValue> {
        self.inner.shutdown().map_err(|err| JsValue::from_str(&err))
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use flick_vm::sandbox::{Capability, CapabilitySet};

    #[test]
    fn default_config_is_untrusted_with_no_capabilities() {
        let resolved = parse_session_config(None).expect("default config parses");
        assert_eq!(resolved.sandbox.capabilities, CapabilitySet::pure());
        assert!(resolved.sandbox.limits.fuel.is_some());
        assert!(resolved.sandbox.limits.heap_bytes.is_some());
        assert!(resolved.sandbox.limits.wall_time_ms.is_some());
        assert!(resolved.sandbox.limits.max_stack_depth.is_some());
    }

    #[test]
    fn custom_config_parses_capabilities_and_limits() {
        let raw = r#"{
            "preset": "untrusted",
            "capabilities": ["clock", "random", "net"],
            "hostMode": "deterministic",
            "fuel": 5000,
            "heapBytes": 1048576,
            "wallTimeMs": 250,
            "maxStackDepth": 128,
            "programArgs": ["alpha", "beta"]
        }"#;
        let resolved = parse_session_config(Some(raw)).expect("custom config parses");
        assert!(resolved.sandbox.capabilities.contains(Capability::Clock));
        assert!(resolved.sandbox.capabilities.contains(Capability::Random));
        assert!(resolved.sandbox.capabilities.contains(Capability::Net));
        assert!(!resolved.sandbox.capabilities.contains(Capability::Fs));
        assert_eq!(resolved.sandbox.limits.fuel, Some(5000));
        assert_eq!(resolved.sandbox.limits.heap_bytes, Some(1_048_576));
        assert_eq!(resolved.sandbox.limits.wall_time_ms, Some(250));
        assert_eq!(resolved.sandbox.limits.max_stack_depth, Some(128));
        assert_eq!(resolved.program_args, vec!["alpha", "beta"]);
    }

    #[test]
    fn unknown_capability_and_preset_are_rejected() {
        assert!(parse_session_config(Some(r#"{"preset":"magic"}"#)).is_err());
        assert!(parse_session_config(Some(r#"{"capabilities":["teleport"]}"#)).is_err());
    }

    #[test]
    fn version_and_hashes_are_well_formed() {
        assert!(!vm_version().is_empty());
        assert_eq!(image_compiler_hash().len(), 64);
        assert_eq!(image_memory_ir_hash().len(), 64);
    }
}
