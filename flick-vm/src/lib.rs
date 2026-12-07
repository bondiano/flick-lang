//! The Flick virtual machine for the explicit ownership IR (`flick-ir/src/memory/`).
//!
//! - [`stdlib`] is the tier-neutral standard primitive library, Stage 4
//!   cooperative runtime helpers, Stage 5 host modes and `HostBridge`, and the
//!   caller-supplied fuel/allocation accounting hooks shared by all VM tiers.
//! - [`tier0`] is the reference counted heap and executor specified in
//!   `docs/formal/memory.md`, executing `dup`/`drop`/`reuse` directly without
//!   relying on Rust `Rc` or a tracing collector, and delegating all primitive
//!   and host operations to [`stdlib`].

#![allow(
    clippy::many_single_char_names,
    reason = "primitive and VM algorithms use concise mathematical names matching the formal specs"
)]

#[forbid(unsafe_code)]
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
pub mod attach;
#[forbid(unsafe_code)]
pub mod debug;
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
pub mod embed;
pub mod ffi;
#[forbid(unsafe_code)]
pub mod image;
#[forbid(unsafe_code)]
#[cfg(feature = "vm-plugins")]
pub mod plugins;
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
pub mod quickbin;
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
mod quickbin_stamp;
#[forbid(unsafe_code)]
pub mod record_shapes;
#[forbid(unsafe_code)]
#[cfg(not(target_arch = "wasm32"))]
pub mod runner;
#[forbid(unsafe_code)]
pub mod sandbox;
#[forbid(unsafe_code)]
pub mod session;
#[forbid(unsafe_code)]
pub mod stdlib;
#[forbid(unsafe_code)]
pub mod tier0;
#[forbid(unsafe_code)]
pub mod tier1;
#[forbid(unsafe_code)]
pub mod tier2;

/// Returns `true` when this `flick-vm` build supports in-process native C FFI
/// (`dlopen` + `libffi` on Unix targets).
#[forbid(unsafe_code)]
#[must_use]
pub const fn is_ffi_enabled() -> bool {
    cfg!(all(feature = "ffi", unix, not(target_arch = "wasm32")))
}
