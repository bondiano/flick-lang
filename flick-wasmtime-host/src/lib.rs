//! Shared Wasmtime host configuration, store resource limits, epoch
//! cancellation, trap diagnostics, and component pin verification.
//!
//! On `wasm32` targets only the pure-Rust [`pin`] module is compiled; native
//! targets additionally expose Wasmtime engine, store, limiter, cancellation,
//! and trap helpers without pulling `component-model` or `cache` unless
//! explicitly enabled via Cargo features.

#[cfg(not(target_arch = "wasm32"))]
pub mod cancel;
#[cfg(not(target_arch = "wasm32"))]
pub mod engine;
#[cfg(not(target_arch = "wasm32"))]
pub mod limits;
pub mod pin;
#[cfg(not(target_arch = "wasm32"))]
pub mod store;
#[cfg(not(target_arch = "wasm32"))]
pub mod trap;

#[cfg(not(target_arch = "wasm32"))]
pub use cancel::{ActiveCall, Cancellation};
#[cfg(not(target_arch = "wasm32"))]
pub use engine::{EngineSpec, OptLevel, build_engine, build_engine_with};
#[cfg(not(target_arch = "wasm32"))]
pub use limits::{MemoryLimits, memory_limits};
pub use pin::{PinDigestMismatch, sha256_hex, verify_sha256_pin, version_in_range};
#[cfg(all(not(target_arch = "wasm32"), feature = "component-model"))]
pub use store::prepare;
#[cfg(not(target_arch = "wasm32"))]
pub use store::{prepare_epoch, prepare_fuel};
#[cfg(not(target_arch = "wasm32"))]
pub use trap::describe_trap;
#[cfg(not(target_arch = "wasm32"))]
pub use wasmtime;
