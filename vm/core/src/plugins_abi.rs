//! Pure-Rust VM plugin boundary types shared across Reference, the Engine,
//! and the `flick-vm::plugins` component host.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::{error, fmt};

use serde::{Deserialize, Serialize};

use crate::heap::{Error, Heap, Value};
use crate::plugins_buffers::{Buffer, BufferHost};
use crate::plugins_host::PluginHostBridge;
use crate::sandbox::Capability;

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
    /// A component that imports what the VM does not grant.
    Import {
        plugin: String,
        import: String,
    },
    /// A component that imports an allowed host interface whose sandbox
    /// capability is not granted.
    ImportDenied {
        plugin: String,
        import: String,
        capability: Capability,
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
            Self::ImportDenied {
                plugin,
                import,
                capability,
            } => write!(
                f,
                "VM plugin `{plugin}` imports `{import}`, which requires denied capability `{capability}`"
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

/// A value crossing the boundary, the WIT variant `value`; its JSON form is
/// the one jco gives that variant, `{"tag": "int", "val": 1}`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", content = "val", rename_all = "kebab-case")]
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
    /// `Bytes` lent for the call, which the caller keeps.
    Bytes(Buffer),
    /// `Bytes` moved to the callee; a result's are always the caller's.
    OwnedBytes(Buffer),
}

impl PluginValue {
    /// The length of a `String` payload, which a call copies; `Bytes`
    /// cross as buffers.
    #[must_use]
    pub const fn payload_len(&self) -> Option<usize> {
        match self {
            Self::String(text) => Some(text.len()),
            _ => None,
        }
    }
}

/// Outcome of invoking a plugin host function: either an immediate value or a
/// cooperative suspension on a wakeable host task (`task_id`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", content = "val", rename_all = "kebab-case")]
pub enum PluginCallOutcome<V = PluginValue> {
    Ready(V),
    Suspend(u64),
}

/// Outcome of polling a suspended plugin task after its wake fired.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "tag", content = "val", rename_all = "kebab-case")]
pub enum PluginPollOutcome<V = PluginValue> {
    Pending(u64),
    Ready(V),
}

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

    /// Calls a plugin function on the cold [`Heap`], returning either an
    /// immediate value or a cooperative task suspension (`Suspend(task_id)`).
    ///
    /// # Errors
    /// When the plugin or function is missing, or the call fails.
    fn call_async(
        &self,
        heap: &mut Heap,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[Value],
    ) -> Result<PluginCallOutcome<Value>, Error> {
        self.call(heap, plugin, name, intrinsic, args)
            .map(PluginCallOutcome::Ready)
    }

    /// Polls a previously suspended plugin task on the cold [`Heap`].
    ///
    /// # Errors
    /// When the plugin fails or reports an error for `task_id`.
    fn poll_task_value(
        &self,
        _heap: &mut Heap,
        plugin: &str,
        name: &str,
        _task_id: u64,
    ) -> Result<PluginPollOutcome<Value>, Error> {
        Err(Error::Plugin(format!(
            "`{plugin}`: `{name}` does not support async polling"
        )))
    }

    /// The buffers of `plugin`, whose function `name` the Engine is about
    /// to call with its `Bytes` as views.
    ///
    /// # Errors
    /// When `plugin` is not loaded or declares no such function.
    fn buffers(
        &self,
        plugin: &str,
        name: &str,
        intrinsic: bool,
    ) -> Result<Arc<dyn BufferHost>, Error>;

    /// Calls a function of `plugin` with `args`, which the Engine made of
    /// its own values; a buffer of the result is the caller's.
    ///
    /// # Errors
    /// When `plugin` declares no such function, or the call fails.
    fn invoke(
        &self,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[PluginValue],
    ) -> Result<PluginValue, Error>;

    /// Calls a function of `plugin` with `args` on the Engine flat-heap path,
    /// returning either an immediate value or a cooperative suspension.
    ///
    /// # Errors
    /// When `plugin` declares no such function, or the call fails.
    fn invoke_async(
        &self,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[PluginValue],
    ) -> Result<PluginCallOutcome<PluginValue>, Error> {
        self.invoke(plugin, name, intrinsic, args)
            .map(PluginCallOutcome::Ready)
    }

    /// Polls a previously suspended plugin task on the Engine flat-heap path.
    ///
    /// # Errors
    /// When the plugin fails or reports an error for `task_id`.
    fn poll_task(
        &self,
        plugin: &str,
        name: &str,
        _task_id: u64,
    ) -> Result<PluginPollOutcome<PluginValue>, Error> {
        Err(Error::Plugin(format!(
            "`{plugin}`: `{name}` does not support async polling"
        )))
    }

    /// Cancels a previously suspended plugin task when its fiber is aborted.
    fn cancel_task(&self, _plugin: &str, _task_id: u64) {}

    /// Binds (or clears) the active VM session's host bridge on all linked
    /// plugins so capability-gated host imports observe live VM state.
    fn bind_host_bridge(&self, _bridge: Option<Arc<dyn PluginHostBridge>>) {}

    /// Counts a payload of `len` bytes copied for a call outside the
    /// invoker, as the Engine copies a `String` out of its flat heap.
    fn copied(&self, len: usize) {
        let _ = len;
    }
}

/// The copies of `Bytes` and `String` payloads that calls into plugins
/// made, and the bytes they copied.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Copies {
    pub count: u64,
    pub bytes: u64,
}

impl Copies {
    #[must_use]
    pub const fn plus(self, other: Self) -> Self {
        Self {
            count: self.count + other.count,
            bytes: self.bytes + other.bytes,
        }
    }
}

/// A running count of [`Copies`].
#[derive(Debug, Default)]
pub struct CopyCounter {
    count: AtomicU64,
    bytes: AtomicU64,
}

impl CopyCounter {
    /// Counts `copies` copies of a payload of `len` bytes.
    pub fn add(&self, copies: u64, len: usize) {
        let len = u64::try_from(len).unwrap_or(u64::MAX);
        self.count.fetch_add(copies, Ordering::Relaxed);
        self.bytes
            .fetch_add(copies.saturating_mul(len), Ordering::Relaxed);
    }

    #[must_use]
    pub fn get(&self) -> Copies {
        Copies {
            count: self.count.load(Ordering::Relaxed),
            bytes: self.bytes.load(Ordering::Relaxed),
        }
    }
}

/// The plugin a `foreign` binds, `<id>` of `from "plugin:<id>"`.
#[must_use]
pub fn plugin_of(from: Option<&str>) -> Option<&str> {
    from?.strip_prefix("plugin:").filter(|id| !id.is_empty())
}
