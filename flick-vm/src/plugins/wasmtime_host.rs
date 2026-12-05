//! Plugins as WebAssembly components in wasmtime. A component is pinned as
//! a backend component is: the sha256 of its bytes, its id and version,
//! and the range of `flick:vm-plugin` it speaks, checked before it runs.
//! It imports nothing; each call gets a budget of fuel, and the instance a
//! bounded memory, which keeps its state from call to call.

use std::sync::{Mutex, OnceLock, PoisonError};

use serde::Deserialize;
use sha2::{Digest, Sha256};
use wasmtime::component::{Component, Linker};
use wasmtime::{Config, Engine, Store, StoreLimits, StoreLimitsBuilder};

use super::{Descriptor, Function, PluginError, PluginHost, PluginValue};
use crate::image::format_hash;

mod wit {
    wasmtime::component::bindgen!({
        world: "vm-plugin",
        path: "../flick-plugin/wit/vm",
    });
}

use wit::exports::flick::vm_plugin::runtime;
use wit::flick::vm_plugin::types;

/// The version of `flick:vm-plugin` this VM speaks.
pub const INTERFACE_VERSION: &str = "0.1.0";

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
    instance: Mutex<(Store<StoreLimits>, wit::VmPlugin)>,
}

fn engine() -> Result<&'static Engine, String> {
    static ENGINE: OnceLock<Result<Engine, String>> = OnceLock::new();
    ENGINE
        .get_or_init(|| {
            let mut config = Config::new();
            config.wasm_component_model(true).consume_fuel(true);
            Engine::new(&config).map_err(|e| e.to_string())
        })
        .as_ref()
        .map_err(Clone::clone)
}

fn version(text: &str) -> Option<(u64, u64, u64)> {
    let mut parts = text.split('.').map(str::parse::<u64>);
    let version = (
        parts.next()?.ok()?,
        parts.next()?.ok()?,
        parts.next()?.ok()?,
    );
    parts.next().is_none().then_some(version)
}

impl WasmtimePlugin {
    /// Checks `bytes` against `pin`, then compiles and instantiates them.
    ///
    /// # Errors
    /// When the digest, the interface range or the descriptor differ from
    /// the pin, or the component does not instantiate.
    pub fn load(pin: &ComponentPin, bytes: &[u8]) -> Result<Self, PluginError> {
        let refuse = |reason: String| PluginError::Pin {
            plugin: pin.identity.id.clone(),
            reason,
        };
        let digest = format_hash(&Sha256::digest(bytes).into());
        if digest != pin.sha256 {
            return Err(refuse(format!(
                "its sha256 is {digest}, the pin says {}",
                pin.sha256
            )));
        }
        let speaks = version(INTERFACE_VERSION);
        let range = &pin.vm_plugin_api;
        if !(version(&range.minimum) <= speaks && speaks < version(&range.maximum_exclusive)) {
            return Err(refuse(format!(
                "it speaks flick:vm-plugin [{}, {}), this VM {INTERFACE_VERSION}",
                range.minimum, range.maximum_exclusive
            )));
        }
        let engine = engine().map_err(&refuse)?;
        let component = Component::new(engine, bytes).map_err(|e| refuse(e.to_string()))?;
        let mut linker = Linker::new(engine);
        // a VM plugin gets no host authority: any import traps
        linker
            .define_unknown_imports_as_traps(&component)
            .map_err(|e| refuse(e.to_string()))?;
        let limits = StoreLimitsBuilder::new().memory_size(MEMORY).build();
        let mut store = Store::new(engine, limits);
        store.limiter(|limits| limits);
        store.set_fuel(FUEL).map_err(|e| refuse(e.to_string()))?;
        let bindings = wit::VmPlugin::instantiate(&mut store, &component, &linker)
            .map_err(|e| refuse(e.to_string()))?;
        let plugin = Self {
            instance: Mutex::new((store, bindings)),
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
        f: impl FnOnce(&runtime::Guest, &mut Store<StoreLimits>) -> wasmtime::Result<R>,
    ) -> Result<R, String> {
        let mut instance = self.instance.lock().unwrap_or_else(PoisonError::into_inner);
        let (store, bindings) = &mut *instance;
        store.set_fuel(FUEL).map_err(|e| e.to_string())?;
        f(bindings.flick_vm_plugin_runtime(), store).map_err(|e| format!("{e:#}"))
    }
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
        PluginValue::Bytes(v) => types::Value::Bytes(v),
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
        types::Value::Bytes(v) => PluginValue::Bytes(v),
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
        let args: Vec<_> = args.iter().map(to_wit).collect();
        self.call(|r, s| r.call_invoke_intrinsic(s, name, &args))?
            .map(from_wit)
    }

    fn invoke_host_function(
        &self,
        name: &str,
        args: &[PluginValue],
    ) -> Result<PluginValue, String> {
        let args: Vec<_> = args.iter().map(to_wit).collect();
        self.call(|r, s| r.call_invoke_host_function(s, name, &args))?
            .map(from_wit)
    }

    fn run_pass(&self, name: &str, bytecode: &[u8]) -> Result<Vec<u8>, String> {
        self.call(|r, s| r.call_run_pass(s, name, bytecode))?
    }

    fn hot_intrinsic_wasm(&self, name: &str) -> Result<Option<Vec<u8>>, String> {
        self.call(|r, s| r.call_hot_intrinsic_wasm(s, name))
    }
}
