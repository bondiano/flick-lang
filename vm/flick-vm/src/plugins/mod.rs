//! VM plugins: components of the world `flick:vm-plugin/vm-plugin@0.2.0`
//! (`flick-plugin/wit/vm/vm-plugin.wit`) that add intrinsics, sync/async host
//! functions, capability-gated host imports, and bytecode preparation passes
//! to the VM.
//!
//! A program binds a plugin function with `foreign … from "plugin:<id>"
//! "<name>"`: `foreign pure` binds an intrinsic, a `foreign` of no mode a
//! host function. [`Plugins::link`] checks every such binding against the
//! plugin's declaration and the program's interfaces before anything runs;
//! the tiers then call the plugin through [`Linked`]. Reference runs no pass.
//!
//! `Bytes` cross as buffers in the plugin's memory: the Engine holds views
//! of them and lends or moves them to calls without copying; Reference
//! copies its bytes into a buffer for each call and the result's out.

mod buffers;
#[cfg(not(target_arch = "wasm32"))]
mod document;
mod link;
mod passes;
mod value_abi;
#[cfg(not(target_arch = "wasm32"))]
mod wasmtime_host;
#[cfg(not(target_arch = "wasm32"))]
mod wasmtime_imports;

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};

use buffers::PluginBuffers;

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use crate::engine::native::region::hot::{HotFunction, HotParam};
use crate::sandbox::{Capability, CapabilitySet};

pub use flick_vm_core::plugins_abi::{
    Copies, CopyCounter, HostBound, PluginCallOutcome, PluginError, PluginPollOutcome, PluginValue,
    plugin_of,
};
pub use flick_vm_core::plugins_buffers::Buffer;
pub use flick_vm_core::plugins_host::{
    PluginHostBridge, PluginInputEvent, PluginWindowBridge, PluginWindowSize,
};
pub use link::Linked;
pub(crate) use passes::apply_passes;
pub use passes::{decode_bytecode, encode_bytecode};
pub use value_abi::{VALUE_ABI_NAME, VALUE_ABI_VERSION, value_abi};
#[cfg(not(target_arch = "wasm32"))]
pub use wasmtime_host::{ComponentPin, WasmtimePlugin};

/// A function a plugin declares: its name and the Flick type its binding
/// must have, as the compiler shows it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Function {
    pub name: String,
    pub signature: String,
}

/// What `describe` returns.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Descriptor {
    pub id: String,
    pub version: String,
    pub intrinsics: Vec<Function>,
    pub host_functions: Vec<Function>,
    pub passes: Vec<String>,
}

/// An instance of a plugin: a component in wasmtime, or one jco transpiled.
/// Each method is the export of the same name; an `Err` is the plugin's
/// own error or a trap.
pub trait PluginHost: HostBound {
    fn describe(&self) -> Result<Descriptor, String>;
    fn invoke_intrinsic(&self, name: &str, args: &[PluginValue]) -> Result<PluginValue, String>;
    fn invoke_host_function(&self, name: &str, args: &[PluginValue])
    -> Result<PluginValue, String>;

    /// Invokes a host function that may either complete immediately or suspend
    /// the calling Flick fiber on a wakeable host task.
    fn invoke_host_function_async(
        &self,
        name: &str,
        args: &[PluginValue],
    ) -> Result<PluginCallOutcome<PluginValue>, String> {
        self.invoke_host_function(name, args)
            .map(PluginCallOutcome::Ready)
    }

    /// Polls a previously suspended host task after its wake notification fired.
    fn poll_task(&self, task_id: u64) -> Result<PluginPollOutcome<PluginValue>, String> {
        Err(format!("plugin does not support async task `{task_id}`"))
    }

    /// Cancels a previously suspended host task when its Flick fiber is aborted.
    fn cancel_task(&self, _task_id: u64) {}

    /// Capabilities required by host interfaces imported by this plugin.
    fn required_capabilities(&self) -> CapabilitySet {
        CapabilitySet::pure().allow(Capability::Plugins)
    }

    /// Binds (or clears) the active VM session's [`PluginHostBridge`].
    fn bind_host_bridge(&self, _bridge: Option<Arc<dyn PluginHostBridge>>) {}

    fn run_pass(&self, name: &str, bytecode: &[u8]) -> Result<Vec<u8>, String>;
    fn hot_intrinsic_wasm(&self, name: &str) -> Result<Option<Vec<u8>>, String>;
    /// A new buffer of the plugin holding a copy of `bytes`, which the VM
    /// owns.
    fn adopt(&self, bytes: &[u8]) -> Result<Buffer, String>;
    /// The bytes of a buffer the VM owns, which ends it.
    fn take(&self, handle: u32) -> Result<Vec<u8>, String>;
    /// Ends buffers the VM no longer holds.
    fn release(&self, handles: &[u32]) -> Result<(), String>;

    /// The payload copies this host made for calls: its own conversions
    /// and the component's into and out of its memory. A host that does
    /// not count them reports none.
    fn copies(&self) -> Copies {
        Copies::default()
    }
}

pub(crate) struct Loaded {
    pub(crate) descriptor: Descriptor,
    pub(crate) host: Arc<dyn PluginHost>,
    pub(crate) buffers: Arc<PluginBuffers>,
    /// Validated core wasm of each intrinsic that ships one, by name.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) hot: Vec<(String, Arc<HotFunction>)>,
}

/// The plugins of one VM run, in the order they were loaded, which is the
/// order their passes run in.
#[derive(Default)]
pub struct Plugins {
    pub(crate) loaded: Vec<Loaded>,
    /// Calls that crossed into a component: what a native region saves.
    pub(crate) boundary_calls: AtomicU64,
    /// Payloads the VM copied for those calls, out of its heaps and back.
    pub(crate) copies: CopyCounter,
}

impl fmt::Debug for Plugins {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list()
            .entries(self.loaded.iter().map(|p| &p.descriptor.id))
            .finish()
    }
}

impl Plugins {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Loads the plugin `host` under the sandbox's `capabilities`. A
    /// sandbox without [`Capability::Plugins`] refuses it before any of its
    /// code runs.
    ///
    /// # Errors
    /// When the capability is denied, `describe` fails, the id is taken, or
    /// an intrinsic's core wasm is refused.
    #[cfg_attr(
        target_arch = "wasm32",
        expect(clippy::arc_with_non_send_sync, reason = "wasm32 runs one thread")
    )]
    pub fn load(
        &mut self,
        host: Arc<dyn PluginHost>,
        capabilities: CapabilitySet,
    ) -> Result<&Descriptor, PluginError> {
        if !capabilities.contains(Capability::Plugins) {
            return Err(PluginError::Denied);
        }
        let descriptor = host.describe().map_err(|reason| PluginError::Failed {
            plugin: "?".to_owned(),
            call: "describe".to_owned(),
            reason,
        })?;
        let plugin = descriptor.id.clone();
        for cap in Capability::ALL {
            if host.required_capabilities().contains(cap) && !capabilities.contains(cap) {
                return Err(PluginError::ImportDenied {
                    plugin,
                    import: format!("capability:{cap}"),
                    capability: cap,
                });
            }
        }
        for function in &descriptor.intrinsics {
            value_abi::check_signature(&plugin, &function.name, &function.signature, false)?;
        }
        for function in &descriptor.host_functions {
            value_abi::check_signature(&plugin, &function.name, &function.signature, true)?;
        }
        if self.loaded.iter().any(|p| p.descriptor.id == plugin) {
            return Err(PluginError::Duplicate { plugin });
        }
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        let compiled = load_hot(&descriptor, host.as_ref())?;
        let buffers = Arc::new(PluginBuffers::new(plugin, Arc::clone(&host)));
        self.loaded.push(Loaded {
            descriptor,
            host,
            buffers,
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            hot: compiled,
        });
        Ok(&self.loaded.last().expect("just loaded").descriptor)
    }

    /// How many calls crossed into a component so far.
    #[must_use]
    pub fn boundary_calls(&self) -> u64 {
        self.boundary_calls.load(Ordering::Relaxed)
    }

    /// The payload copies calls into components made so far: the VM's,
    /// those of `Bytes` entering and leaving each plugin's buffers, and each
    /// host's.
    #[must_use]
    pub fn copies(&self) -> Copies {
        (self.loaded.iter()).fold(self.copies.get(), |all, p| {
            all.plus(p.buffers.copies.get()).plus(p.host.copies())
        })
    }

    pub(crate) fn find(&self, plugin: &str) -> Option<&Loaded> {
        self.loaded.iter().find(|p| p.descriptor.id == plugin)
    }

    /// Each hot intrinsic as `(plugin, intrinsic, function)`.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) fn hot(&self) -> Vec<(String, String, Arc<HotFunction>)> {
        self.loaded
            .iter()
            .flat_map(|p| {
                p.hot
                    .iter()
                    .map(|(name, f)| (p.descriptor.id.clone(), name.clone(), Arc::clone(f)))
            })
            .collect()
    }
}

/// The core wasm of each intrinsic over `Int`s and records of them that
/// ships one.
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
fn load_hot(
    descriptor: &Descriptor,
    host: &dyn PluginHost,
) -> Result<Vec<(String, Arc<HotFunction>)>, PluginError> {
    let mut functions = Vec::new();
    for intrinsic in &descriptor.intrinsics {
        let refuse = |reason: String| PluginError::InvalidHotIntrinsic {
            plugin: descriptor.id.clone(),
            intrinsic: intrinsic.name.clone(),
            reason,
        };
        let Some(module) = host.hot_intrinsic_wasm(&intrinsic.name).map_err(refuse)? else {
            continue;
        };
        let types = value_abi::arrow_parts(&intrinsic.signature);
        let (result, params) = types.split_last().expect("a type at least");
        let params = (result.trim() == "Int")
            .then(|| params.iter().map(|ty| hot_param(ty.trim())).collect())
            .flatten()
            .ok_or_else(|| {
                refuse(format!(
                    "a native region calls it on `Int`s and records of them, and it has type `{}`",
                    intrinsic.signature
                ))
            })?;
        let function = HotFunction::validate(module, &intrinsic.name, params).map_err(refuse)?;
        functions.push((intrinsic.name.clone(), Arc::new(function)));
    }
    Ok(functions)
}

/// An argument a native region passes a hot intrinsic: an `Int`, or a
/// record of them, its labels sorted as the record's fields cross.
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
fn hot_param(ty: &str) -> Option<HotParam> {
    if ty == "Int" {
        return Some(HotParam::Int);
    }
    let fields = ty.strip_prefix('{')?.strip_suffix('}')?;
    let mut labels = Vec::new();
    for field in fields.split(';').filter(|f| !f.trim().is_empty()) {
        let (label, ty) = field.split_once(':')?;
        (ty.trim() == "Int").then_some(())?;
        labels.push(label.trim().to_owned());
    }
    labels.sort_unstable();
    Some(HotParam::Record(labels))
}

#[cfg(all(test, feature = "native-regions", not(target_arch = "wasm32")))]
mod tests {
    use super::{HotParam, hot_param};

    #[test]
    fn a_hot_intrinsic_takes_ints_and_records_of_ints() {
        assert_eq!(hot_param("Int"), Some(HotParam::Int));
        let labels = vec!["height".to_owned(), "width".to_owned()];
        let area = hot_param("{ width : Int; height : Int }");
        assert_eq!(area, Some(HotParam::Record(labels)));
        assert_eq!(hot_param("{ name : String }"), None);
        assert_eq!(hot_param("Float"), None);
    }
}
