//! Pure-Rust VM plugin boundary types shared across Reference, the Engine,
//! and the `flick-vm::plugins` component host.

use std::sync::atomic::{AtomicU64, Ordering};
use std::{error, fmt};

use crate::heap::{Data, Error, Heap, Value};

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

    /// Counts a payload of `len` bytes copied for a call outside the
    /// invoker, as the Engine copies one out of its flat heap and back.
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

/// The length of `value` when it is a `Bytes` or `String` payload, which
/// a call copies.
#[must_use]
pub fn payload_len(heap: &Heap, value: &Value) -> Option<usize> {
    let Value::Object(id) = value else {
        return None;
    };
    match &heap.object(id.id).ok()?.data {
        Data::String(text) => Some(text.len()),
        Data::Utf16(units) => Some(units.len() * 2),
        Data::Bytes(bytes) => Some(bytes.len()),
        _ => None,
    }
}

/// The plugin a `foreign` binds, `<id>` of `from "plugin:<id>"`.
#[must_use]
pub fn plugin_of(from: Option<&str>) -> Option<&str> {
    from?.strip_prefix("plugin:").filter(|id| !id.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_payload_is_bytes_or_a_string() {
        let mut heap = Heap::new();
        let payloads = [
            (Data::Bytes(vec![1, 2, 3]), Some(3)),
            // UTF-8 bytes, not characters
            (Data::String("héllo".to_owned()), Some(6)),
            (Data::Utf16(vec![104, 105]), Some(4)),
            (Data::BigInt("12".to_owned()), None),
        ];
        for (data, len) in payloads {
            let value = heap.allocate(data);
            assert_eq!(payload_len(&heap, &value), len);
            heap.drop_value(value).expect("drop it");
        }
        assert_eq!(payload_len(&heap, &Value::Int(7)), None);
        heap.finish().expect("no live objects");
    }
}
