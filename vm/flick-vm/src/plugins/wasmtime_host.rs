//! Plugins as WebAssembly components in wasmtime. A component is pinned as
//! a backend component is: the sha256 of its bytes, its id and version,
//! and the range of `flick:vm-plugin` it speaks, checked before it runs.
//! It must export `flick:vm-plugin/runtime@0.2.0` and import only permitted
//! `flick:vm-plugin@0.2.0` host interfaces granted by the active sandbox's
//! [`CapabilitySet`]; each call gets a budget of fuel, and the instance a
//! bounded memory, which keeps its state from call to call.

use std::sync::{Arc, Mutex, OnceLock, PoisonError};

use flick_vm_core::plugins_abi::{PluginCallOutcome, PluginPollOutcome};
use flick_vm_core::plugins_host::PluginHostBridge;
use flick_vm_core::sandbox::{Capability, CapabilitySet};
use flick_wasmtime_host::{
    EngineSpec, build_engine, describe_trap, memory_limits, prepare_fuel, verify_sha256_pin,
    version_in_range,
};
use serde::Deserialize;
use wasmtime::component::{Component, Linker};
use wasmtime::{Engine, Store};

use super::wasmtime_imports::{PluginStoreState, check_and_link_imports};
use super::{
    Buffer, Copies, CopyCounter, Descriptor, Function, PluginError, PluginHost, PluginValue,
};

pub(super) mod wit {
    wasmtime::component::bindgen!({
        world: "vm-desktop-plugin",
        path: "../../flick-plugin/wit/vm",
    });
}

use wit::exports::flick::vm_plugin::runtime;
use wit::flick::vm_plugin::types;

/// The version of `flick:vm-plugin` this VM speaks.
pub const INTERFACE_VERSION: &str = "0.2.0";

/// What one call may compute and the memory an instance may take.
const FUEL: u64 = 1_000_000_000;
const MEMORY: usize = 64 << 20;

/// The pin of a component, `vm-plugin.json` beside it.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct ComponentPin {
    pub identity: Identity,
    pub sha256: String,
    pub vm_plugin_api: Range,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct Identity {
    pub id: String,
    pub version: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct Range {
    pub minimum: String,
    pub maximum_exclusive: String,
}

impl ComponentPin {
    /// Reads `vm-plugin.json`.
    ///
    /// # Errors
    /// When the text is no pin.
    pub fn from_json(text: &str) -> Result<Self, String> {
        serde_json::from_str(text).map_err(|e| e.to_string())
    }
}

/// An instance of a pinned component.
pub struct WasmtimePlugin {
    instance: Mutex<(Store<PluginStoreState>, wit::VmDesktopPlugin)>,
    required_capabilities: CapabilitySet,
    copies: CopyCounter,
}

fn engine() -> Result<&'static Engine, String> {
    static ENGINE: OnceLock<Result<Engine, String>> = OnceLock::new();
    ENGINE
        .get_or_init(|| {
            build_engine(&EngineSpec {
                consume_fuel: true,
                component_model: true,
                ..EngineSpec::default()
            })
        })
        .as_ref()
        .map_err(Clone::clone)
}

impl WasmtimePlugin {
    /// Checks `bytes` against `pin`, then compiles and instantiates them with
    /// only [`Capability::Plugins`] granted (allowing pure components and
    /// `host-tasks`, while refusing `host-clock`, `host-window`, `host-input`,
    /// `host-graphics` and `host-document`).
    ///
    /// # Errors
    /// When the digest, interface range, imports, or descriptor differ from
    /// the pin, or the component does not instantiate.
    pub fn load(pin: &ComponentPin, bytes: &[u8]) -> Result<Self, PluginError> {
        Self::load_with_capabilities(
            pin,
            bytes,
            CapabilitySet::default_untrusted().allow(Capability::Plugins),
        )
    }

    /// Checks `bytes` against `pin`, validates every host import against
    /// `capabilities`, and compiles and instantiates the component.
    ///
    /// # Errors
    /// When the digest, interface range, imports, required capabilities, or
    /// descriptor fail validation, or the component does not instantiate.
    pub fn load_with_capabilities(
        pin: &ComponentPin,
        bytes: &[u8],
        capabilities: CapabilitySet,
    ) -> Result<Self, PluginError> {
        let refuse = |reason: String| PluginError::Pin {
            plugin: pin.identity.id.clone(),
            reason,
        };
        verify_sha256_pin(bytes, &pin.sha256).map_err(|e| refuse(e.to_string()))?;
        let range = &pin.vm_plugin_api;
        if !version_in_range(&range.minimum, &range.maximum_exclusive, INTERFACE_VERSION) {
            return Err(refuse(format!(
                "it speaks flick:vm-plugin [{}, {}), this VM {INTERFACE_VERSION}",
                range.minimum, range.maximum_exclusive
            )));
        }
        let engine = engine().map_err(&refuse)?;
        let component = Component::new(engine, bytes).map_err(|e| refuse(e.to_string()))?;
        let (pre, required_capabilities) =
            check_world(&pin.identity.id, engine, &component, capabilities)?;
        let mut store = Store::new(engine, PluginStoreState::new(memory_limits(MEMORY)));
        store.limiter(|state| &mut state.limits);
        prepare_fuel(&mut store, FUEL).map_err(|e| refuse(e.to_string()))?;
        let bindings = pre
            .instantiate(&mut store)
            .map_err(|e| refuse(describe_trap(&e)))?;
        let plugin = Self {
            instance: Mutex::new((store, bindings)),
            required_capabilities,
            copies: CopyCounter::default(),
        };
        let descriptor = plugin.describe().map_err(&refuse)?;
        if descriptor.id != pin.identity.id || descriptor.version != pin.identity.version {
            return Err(refuse(format!(
                "it describes itself as {}@{}",
                descriptor.id, descriptor.version
            )));
        }
        Ok(plugin)
    }

    fn call<R>(
        &self,
        f: impl FnOnce(&runtime::Guest, &mut Store<PluginStoreState>) -> wasmtime::Result<R>,
    ) -> Result<R, String> {
        let mut instance = self.instance.lock().unwrap_or_else(PoisonError::into_inner);
        let (store, bindings) = &mut *instance;
        prepare_fuel(store, FUEL).map_err(|e| e.to_string())?;
        f(bindings.flick_vm_plugin_runtime(), store).map_err(|e| describe_trap(&e))
    }
}

/// Checks, before any of its code runs, that `component` exports
/// `flick:vm-plugin/runtime@0.2.0` and imports only permitted host interfaces
/// granted by `capabilities`.
fn check_world(
    plugin: &str,
    engine: &Engine,
    component: &Component,
    capabilities: CapabilitySet,
) -> Result<(wit::VmDesktopPluginPre<PluginStoreState>, CapabilitySet), PluginError> {
    let world = |reason: String| PluginError::World {
        plugin: plugin.to_owned(),
        reason,
    };
    let runtime = format!("flick:vm-plugin/runtime@{INTERFACE_VERSION}");
    let ty = component.component_type();
    if ty.get_export(engine, &runtime).is_none() {
        let exports: Vec<_> = ty
            .exports(engine)
            .map(|(name, _)| format!("`{name}`"))
            .collect();
        return Err(world(format!(
            "it exports no `{runtime}`, only [{}]",
            exports.join(", ")
        )));
    }
    let mut linker = Linker::new(engine);
    let required = check_and_link_imports(plugin, engine, component, capabilities, &mut linker)?;
    let pre = linker
        .instantiate_pre(component)
        .and_then(wit::VmDesktopPluginPre::new)
        .map_err(|e| world(format!("{e:#}")))?;
    Ok((pre, required))
}

fn function(f: types::Function) -> Function {
    Function {
        name: f.name,
        signature: f.signature,
    }
}

fn to_wit(value: &PluginValue) -> types::Value {
    match value.clone() {
        PluginValue::Unit => types::Value::Unit,
        PluginValue::Bool(v) => types::Value::Bool(v),
        PluginValue::Int(v) => types::Value::Int(v),
        PluginValue::Int8(v) => types::Value::Int8(v),
        PluginValue::Int16(v) => types::Value::Int16(v),
        PluginValue::Int64(v) => types::Value::Int64(v),
        PluginValue::Uint8(v) => types::Value::Uint8(v),
        PluginValue::Uint16(v) => types::Value::Uint16(v),
        PluginValue::Uint32(v) => types::Value::Uint32(v),
        PluginValue::Uint64(v) => types::Value::Uint64(v),
        PluginValue::Float(v) => types::Value::Float(v),
        PluginValue::Float32(v) => types::Value::Float32(v),
        PluginValue::String(v) => types::Value::String(v),
        PluginValue::Bytes(v) => types::Value::Bytes(to_wit_buffer(v)),
        PluginValue::OwnedBytes(v) => types::Value::OwnedBytes(to_wit_buffer(v)),
    }
}

const fn to_wit_buffer(buffer: Buffer) -> types::Buffer {
    types::Buffer {
        handle: buffer.handle,
        len: buffer.len,
    }
}

const fn from_wit_buffer(buffer: types::Buffer) -> Buffer {
    Buffer {
        handle: buffer.handle,
        len: buffer.len,
    }
}

fn from_wit(value: types::Value) -> PluginValue {
    match value {
        types::Value::Unit => PluginValue::Unit,
        types::Value::Bool(v) => PluginValue::Bool(v),
        types::Value::Int(v) => PluginValue::Int(v),
        types::Value::Int8(v) => PluginValue::Int8(v),
        types::Value::Int16(v) => PluginValue::Int16(v),
        types::Value::Int64(v) => PluginValue::Int64(v),
        types::Value::Uint8(v) => PluginValue::Uint8(v),
        types::Value::Uint16(v) => PluginValue::Uint16(v),
        types::Value::Uint32(v) => PluginValue::Uint32(v),
        types::Value::Uint64(v) => PluginValue::Uint64(v),
        types::Value::Float(v) => PluginValue::Float(v),
        types::Value::Float32(v) => PluginValue::Float32(v),
        types::Value::String(v) => PluginValue::String(v),
        types::Value::Bytes(v) => PluginValue::Bytes(from_wit_buffer(v)),
        types::Value::OwnedBytes(v) => PluginValue::OwnedBytes(from_wit_buffer(v)),
    }
}

impl PluginHost for WasmtimePlugin {
    fn describe(&self) -> Result<Descriptor, String> {
        let d = self.call(|r, s| r.call_describe(s))?;
        Ok(Descriptor {
            id: d.id,
            version: d.version,
            intrinsics: d.intrinsics.into_iter().map(function).collect(),
            host_functions: d.host_functions.into_iter().map(function).collect(),
            passes: d.passes,
        })
    }

    fn invoke_intrinsic(&self, name: &str, args: &[PluginValue]) -> Result<PluginValue, String> {
        let wit_args = self.lower(args);
        let result = self.call(|r, s| r.call_invoke_intrinsic(s, name, &wit_args))?;
        Ok(self.lift(result?))
    }

    fn invoke_host_function(
        &self,
        name: &str,
        args: &[PluginValue],
    ) -> Result<PluginValue, String> {
        match self.invoke_host_function_async(name, args)? {
            PluginCallOutcome::Ready(val) => Ok(val),
            PluginCallOutcome::Suspend(task_id) => {
                self.cancel_task(task_id);
                Err(format!(
                    "`{name}` suspended asynchronously on task `{task_id}` in a synchronous call"
                ))
            }
        }
    }

    fn invoke_host_function_async(
        &self,
        name: &str,
        args: &[PluginValue],
    ) -> Result<PluginCallOutcome<PluginValue>, String> {
        let wit_args = self.lower(args);
        let outcome = self.call(|r, s| r.call_invoke_host_function(s, name, &wit_args))??;
        Ok(match outcome {
            types::CallOutcome::Ready(val) => PluginCallOutcome::Ready(self.lift(val)),
            types::CallOutcome::Suspend(task_id) => PluginCallOutcome::Suspend(task_id),
        })
    }

    fn poll_task(&self, task_id: u64) -> Result<PluginPollOutcome<PluginValue>, String> {
        let outcome = self.call(|r, s| r.call_poll_task(s, task_id))??;
        Ok(match outcome {
            types::PollOutcome::Pending(next_id) => PluginPollOutcome::Pending(next_id),
            types::PollOutcome::Ready(val) => PluginPollOutcome::Ready(self.lift(val)),
        })
    }

    fn cancel_task(&self, task_id: u64) {
        let _ = self.call(|r, s| r.call_cancel_task(s, task_id));
    }

    fn required_capabilities(&self) -> CapabilitySet {
        self.required_capabilities
    }

    fn bind_host_bridge(&self, bridge: Option<Arc<dyn PluginHostBridge>>) {
        let mut instance = self.instance.lock().unwrap_or_else(PoisonError::into_inner);
        let state = instance.0.data_mut();
        // A trapped component cannot call its guest-side close export.
        state.documents.shutdown();
        state.bridge = bridge;
    }

    fn run_pass(&self, name: &str, bytecode: &[u8]) -> Result<Vec<u8>, String> {
        self.call(|r, s| r.call_run_pass(s, name, bytecode))?
    }

    fn hot_intrinsic_wasm(&self, name: &str) -> Result<Option<Vec<u8>>, String> {
        self.call(|r, s| r.call_hot_intrinsic_wasm(s, name))
    }

    fn adopt(&self, bytes: &[u8]) -> Result<Buffer, String> {
        self.call(|r, s| r.call_adopt(s, bytes))
            .map(from_wit_buffer)
    }

    fn take(&self, handle: u32) -> Result<Vec<u8>, String> {
        self.call(|r, s| r.call_take(s, handle))?
    }

    fn release(&self, handles: &[u32]) -> Result<(), String> {
        self.call(|r, s| r.call_release(s, handles))
    }

    fn copies(&self) -> Copies {
        self.copies.get()
    }
}

impl WasmtimePlugin {
    /// The arguments of a call as WIT values: each `String` is copied here
    /// and again by the canonical ABI into the component's memory; `Bytes`
    /// are already there.
    fn lower(&self, args: &[PluginValue]) -> Vec<types::Value> {
        for len in args.iter().filter_map(PluginValue::payload_len) {
            self.copies.add(2, len);
        }
        args.iter().map(to_wit).collect()
    }

    /// A result, whose `String` the canonical ABI copied out of the
    /// component's memory.
    fn lift(&self, result: types::Value) -> PluginValue {
        let value = from_wit(result);
        if let Some(len) = value.payload_len() {
            self.copies.add(1, len);
        }
        value
    }
}
