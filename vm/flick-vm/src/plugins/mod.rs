//! VM plugins: components of the world `flick:vm-plugin/vm-plugin@0.1.0`
//! (`flick-plugin/wit/vm/vm-plugin.wit`) that add intrinsics, host
//! functions and bytecode preparation passes to the VM.
//!
//! A program binds a plugin function with `foreign … from "plugin:<id>"
//! "<name>"`: `foreign pure` binds an intrinsic, a `foreign` of no mode a
//! host function. [`Plugins::link`] checks every such binding against the
//! plugin's declaration and the program's interfaces before anything runs;
//! the tiers then call the plugin through [`Linked`]. Reference runs no pass.

mod link;
mod passes;
mod value_abi;
#[cfg(not(target_arch = "wasm32"))]
mod wasmtime_host;

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::{error, fmt};

use serde::{Deserialize, Serialize};

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use crate::engine::native::region::hot::HotFunction;
use crate::sandbox::{Capability, CapabilitySet};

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

/// A value crossing the boundary, the WIT variant `value`; its JSON form is
/// the one jco gives that variant, `{"tag": "int", "val": 1}`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", content = "val", rename_all = "lowercase")]
pub enum PluginValue {
    Unit,
    Bool(bool),
    Int(i32),
    Int8(i8),
    Int16(i16),
    Int64(i64),
    Uint8(u8),
    Uint16(u16),
    Uint32(u32),
    Uint64(u64),
    Float(f64),
    Float32(f32),
    String(String),
    Bytes(Vec<u8>),
}

/// Lets the browser's host, a JS object, stand for a plugin: wasm32 runs
/// one thread, and a native host is shared between threads.
#[cfg(not(target_arch = "wasm32"))]
pub trait HostBound: Send + Sync {}
#[cfg(not(target_arch = "wasm32"))]
impl<T: Send + Sync> HostBound for T {}
#[cfg(target_arch = "wasm32")]
pub trait HostBound {}
#[cfg(target_arch = "wasm32")]
impl<T> HostBound for T {}

/// An instance of a plugin: a component in wasmtime, or one jco transpiled.
/// Each method is the export of the same name; an `Err` is the plugin's
/// own error or a trap.
pub trait PluginHost: HostBound {
    fn describe(&self) -> Result<Descriptor, String>;
    fn invoke_intrinsic(&self, name: &str, args: &[PluginValue]) -> Result<PluginValue, String>;
    fn invoke_host_function(&self, name: &str, args: &[PluginValue])
    -> Result<PluginValue, String>;
    fn run_pass(&self, name: &str, bytecode: &[u8]) -> Result<Vec<u8>, String>;
    fn hot_intrinsic_wasm(&self, name: &str) -> Result<Option<Vec<u8>>, String>;
}

/// Why a plugin cannot load, link or prepare a program; each names the
/// plugin.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PluginError {
    /// The sandbox does not grant [`Capability::Plugins`].
    Denied,
    Duplicate {
        plugin: String,
    },
    /// A component whose bytes or interface differ from its pin.
    Pin {
        plugin: String,
        reason: String,
    },
    /// A program binds a plugin that is not loaded or a function it does
    /// not declare.
    Unbound {
        plugin: String,
        binding: String,
        reason: String,
    },
    /// A binding's type differs from the declared signature.
    Signature {
        plugin: String,
        binding: String,
        declared: String,
        program: String,
    },
    NondeterministicPass {
        plugin: String,
        pass: String,
    },
    InvalidPass {
        plugin: String,
        pass: String,
        reason: String,
    },
    InvalidHotIntrinsic {
        plugin: String,
        intrinsic: String,
        reason: String,
    },
    /// A call failed or trapped.
    Failed {
        plugin: String,
        call: String,
        reason: String,
    },
}

impl fmt::Display for PluginError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Denied => f.write_str(
                "the sandbox does not grant the capability `plugins`, so no VM plugin loads",
            ),
            Self::Duplicate { plugin } => write!(f, "VM plugin `{plugin}` is loaded twice"),
            Self::Pin { plugin, reason } => {
                write!(f, "VM plugin `{plugin}` does not match its pin: {reason}")
            }
            Self::Unbound {
                plugin,
                binding,
                reason,
            } => write!(f, "VM plugin `{plugin}`: binding `{binding}` {reason}"),
            Self::Signature {
                plugin,
                binding,
                declared,
                program,
            } => write!(
                f,
                "VM plugin `{plugin}`: binding `{binding}` has type `{program}`, \
                 but the plugin declares `{declared}`"
            ),
            Self::NondeterministicPass { plugin, pass } => write!(
                f,
                "VM plugin `{plugin}`: pass `{pass}` returned different bytecode on two runs"
            ),
            Self::InvalidPass {
                plugin,
                pass,
                reason,
            } => write!(
                f,
                "VM plugin `{plugin}`: pass `{pass}` returned invalid bytecode: {reason}"
            ),
            Self::InvalidHotIntrinsic {
                plugin,
                intrinsic,
                reason,
            } => write!(
                f,
                "VM plugin `{plugin}`: the core wasm of intrinsic `{intrinsic}` is refused: {reason}"
            ),
            Self::Failed {
                plugin,
                call,
                reason,
            } => write!(f, "VM plugin `{plugin}`: `{call}` failed: {reason}"),
        }
    }
}

impl error::Error for PluginError {}

pub(crate) struct Loaded {
    pub(crate) descriptor: Descriptor,
    pub(crate) host: Arc<dyn PluginHost>,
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
        for function in descriptor
            .intrinsics
            .iter()
            .chain(&descriptor.host_functions)
        {
            value_abi::check_signature(&plugin, &function.name, &function.signature)?;
        }
        if self.loaded.iter().any(|p| p.descriptor.id == plugin) {
            return Err(PluginError::Duplicate { plugin });
        }
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        let compiled = load_hot(&descriptor, host.as_ref())?;
        self.loaded.push(Loaded {
            descriptor,
            host,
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

/// The core wasm of each intrinsic over `Int`s that ships one.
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
        let types: Vec<&str> = intrinsic.signature.split("->").map(str::trim).collect();
        if types.iter().any(|ty| *ty != "Int") {
            return Err(refuse(format!(
                "a native region calls it on `Int`s, and it has type `{}`",
                intrinsic.signature
            )));
        }
        let function =
            HotFunction::validate(module, &intrinsic.name, types.len() - 1).map_err(refuse)?;
        functions.push((intrinsic.name.clone(), Arc::new(function)));
    }
    Ok(functions)
}

/// The plugin a `foreign` binds, `<id>` of `from "plugin:<id>"`.
#[must_use]
pub fn plugin_of(from: Option<&str>) -> Option<&str> {
    from?.strip_prefix("plugin:").filter(|id| !id.is_empty())
}
