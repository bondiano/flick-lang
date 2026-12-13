//! Pluggable foreign host bridge trait (`ForeignBridge`) and native host
//! runtime bundle (`HostRuntime`) injected by `flick-vm-host` / `flick-vm`.

#[cfg(not(target_arch = "wasm32"))]
use std::fmt;
use std::sync::OnceLock;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Duration;

#[cfg(not(target_arch = "wasm32"))]
use flick_vm_core::Error;
#[cfg(not(target_arch = "wasm32"))]
use serde_json::Value as Json;

#[cfg(not(target_arch = "wasm32"))]
use crate::ffi_abi::FfiLinker;
use crate::host::{HostServices, NativeHostOps};

/// Bidirectional JSON-RPC host bridge seam implemented by `flick_vm_host::HostBridge`.
#[cfg(not(target_arch = "wasm32"))]
pub trait ForeignBridge: fmt::Debug {
    fn drain_fd1_stdout(&mut self, stdout: &mut String, wait_sync: bool);
    fn send(&mut self, msg: &Json) -> Result<(), Error>;
    fn recv(&mut self) -> Result<Json, Error>;
    fn try_recv(&mut self) -> Result<Option<Json>, Error>;
    fn recv_timeout(&mut self, timeout: Duration) -> Result<Option<Json>, Error>;
    fn open_exec(&mut self, exec: usize, tags: &[String], imports: &[String]) -> Result<(), Error>;
    fn release_handles(&mut self, exec: usize, ids: &[u64]) -> Result<(), Error>;
    fn equals_handles(
        &mut self,
        exec: usize,
        a: u64,
        b: u64,
        stdout: &mut String,
    ) -> Result<bool, Error>;
    fn close_exec(&mut self, exec: usize, stdout: &mut String) -> Result<usize, Error>;
}

/// Optional native OS host operations and FFI linker supplied by the embedding
/// facade (`flick-vm`) or `flick-vm-host`.
#[derive(Clone, Copy, Debug, Default)]
pub struct HostRuntime {
    pub host_ops: Option<&'static dyn NativeHostOps>,
    #[cfg(not(target_arch = "wasm32"))]
    pub ffi_linker: Option<&'static dyn FfiLinker>,
}

impl HostRuntime {
    /// Pure runtime with no native OS services or C FFI linker.
    #[must_use]
    pub const fn pure() -> Self {
        Self {
            host_ops: None,
            #[cfg(not(target_arch = "wasm32"))]
            ffi_linker: None,
        }
    }

    /// Creates a [`HostServices`] table backed by this runtime's [`NativeHostOps`], if any.
    #[must_use]
    pub fn new_host_services(self) -> HostServices {
        match self.host_ops {
            Some(ops) => HostServices::with_ops(ops),
            None => HostServices::pure(),
        }
    }
}

static DEFAULT_HOST_RUNTIME: OnceLock<HostRuntime> = OnceLock::new();

/// Registers the process-wide native [`HostRuntime`] supplied by `flick-vm-host`.
///
/// Mirrors `register_region_backend`: write-once, lock-free on subsequent reads,
/// and falls back to [`HostRuntime::pure`] when unregistered (such as on `wasm32`
/// or `--no-default-features`).
pub fn register_default_host_runtime(runtime: HostRuntime) -> bool {
    DEFAULT_HOST_RUNTIME.set(runtime).is_ok()
}

/// Returns the registered [`HostRuntime`], or [`HostRuntime::pure`] if none was registered.
#[must_use]
pub fn default_host_runtime() -> HostRuntime {
    DEFAULT_HOST_RUNTIME
        .get()
        .copied()
        .unwrap_or_else(HostRuntime::pure)
}
