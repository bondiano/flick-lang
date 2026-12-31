//! The Flick virtual machine facade for the explicit ownership IR (`flick-ir/src/memory/`).
//!
//! Re-exports the responsibility-split workspace crates (`flick-vm-core`,
//! `flick-vm-stdlib`, `flick-vm-reference`, `flick-vm-engine`, and native
//! `flick-vm-host`) alongside session, image, attach, embed, plugin, and CLI
//! runner layers while preserving the exact public `flick_vm` API.

#![forbid(unsafe_code)]
#![allow(
    clippy::many_single_char_names,
    reason = "primitive and VM algorithms use concise mathematical names matching the formal specs"
)]

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub mod attach;
pub mod debug;
#[cfg(not(target_arch = "wasm32"))]
pub mod embed;
pub mod engine;
mod engine_profile;
pub mod ffi;
pub mod image;
#[cfg(not(target_arch = "wasm32"))]
pub mod memory_log;
#[cfg(feature = "vm-plugins")]
pub mod plugins;
#[cfg(not(target_arch = "wasm32"))]
pub mod quickbin;
#[cfg(not(target_arch = "wasm32"))]
mod quickbin_stamp;
pub mod record_shapes;
pub mod reference;
pub mod repl_host;
#[cfg(not(target_arch = "wasm32"))]
pub mod runner;
pub mod runtime;
pub mod sandbox;
pub mod session;
pub mod stdlib;

#[cfg(all(feature = "window", not(target_arch = "wasm32")))]
pub use flick_vm_host::host::window::run_with_windows;

/// Installs process-wide native OS host services, C FFI linker, and HTTP
/// worker certification hooks supplied by `flick-vm-host` (idempotent no-op
/// after first registration or on non-native / `wasm32` builds).
#[inline]
pub(crate) fn ensure_host_installed() {
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    flick_vm_host::install();
}

/// Returns `true` when this `flick-vm` build supports in-process native C FFI
/// (`libloading` + `libffi` on Linux, macOS and Windows).
#[must_use]
pub const fn is_ffi_enabled() -> bool {
    cfg!(all(feature = "ffi", not(target_arch = "wasm32")))
}
