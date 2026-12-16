//! Pure-Rust VM plugin boundary types shared across Reference, the Engine,
//! and the `flick-vm::plugins` component host.

use std::{error, fmt};

use crate::heap::{Error, Heap, Value};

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

/// Why a plugin cannot load, link or prepare a program; each names the
/// plugin.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PluginError {
    /// The sandbox does not grant `Capability::Plugins`.
    Denied,
    Duplicate {
        plugin: String,
    },
    /// A component whose bytes or interface differ from its pin.
    Pin {
        plugin: String,
        reason: String,
    },
    /// A component that does not export the world `flick:vm-plugin` this
    /// VM speaks, or exports it with other types.
    World {
        plugin: String,
        reason: String,
    },
    /// A component that imports what the VM does not grant: any import.
    Import {
        plugin: String,
        import: String,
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
            Self::World { plugin, reason } => {
                write!(
                    f,
                    "VM plugin `{plugin}` is not a `flick:vm-plugin` component: {reason}"
                )
            }
            Self::Import { plugin, import } => write!(
                f,
                "VM plugin `{plugin}` imports `{import}`, which the VM does not grant"
            ),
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

/// Runtime invocation seam implemented by `flick_vm::plugins::Linked` so
/// Reference and the Engine can invoke linked plugins without depending on
/// Wasmtime or the plugin loader.
pub trait PluginInvoker: fmt::Debug + HostBound {
    fn call(
        &self,
        heap: &mut Heap,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[Value],
    ) -> Result<Value, Error>;
}

/// The plugin a `foreign` binds, `<id>` of `from "plugin:<id>"`.
#[must_use]
pub fn plugin_of(from: Option<&str>) -> Option<&str> {
    from?.strip_prefix("plugin:").filter(|id| !id.is_empty())
}
