//! Native OS host services, Node `HostBridge`, in-process native C FFI, and
//! worker-thread HTTP callback VMs for the Flick VM.
//!
//! Every module in this crate carries `#[forbid(unsafe_code)]` except
//! `ffi::raw`, which is the single audited `unsafe` boundary across all Rust
//! VM crates.

pub mod ffi;
#[forbid(unsafe_code)]
pub mod host;
#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub mod host_bridge;
#[forbid(unsafe_code)]
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_certify;
#[forbid(unsafe_code)]
#[cfg(all(feature = "http", not(target_arch = "wasm32")))]
mod http_worker;
#[forbid(unsafe_code)]
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub mod reference_bridge;

#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub use host_bridge::HostBridge;
#[cfg(all(feature = "ffi", not(target_arch = "wasm32")))]
pub use reference_bridge::{
    execute_main_program_outcome_with_bridge, execute_main_with_bridge_and_inits,
    execute_rooted_main_program_outcome_with_bridge, execute_tests_program_with_bridge,
};

/// Query the host itself because Cargo can unify its features independently
/// of the facade when another consumer depends on both crates.
pub const GRAPHICS_ENABLED: bool = cfg!(all(feature = "graphics", not(target_arch = "wasm32")));
pub const WINDOW_ENABLED: bool = cfg!(all(feature = "window", not(target_arch = "wasm32")));
pub const HTTP_ENABLED: bool = cfg!(all(feature = "http", not(target_arch = "wasm32")));
pub const SQLITE_ENABLED: bool = cfg!(all(feature = "sqlite", not(target_arch = "wasm32")));
pub const BRIDGE_ENABLED: bool = cfg!(all(feature = "ffi", not(target_arch = "wasm32")));

/// Registers the process-wide native OS host services, C FFI linker, and HTTP
/// worker certification hook in `flick-vm-stdlib` and `flick-vm-engine`.
///
/// Idempotent: subsequent calls after the first installation are cheap no-ops.
#[forbid(unsafe_code)]
pub fn install() {
    use flick_vm_stdlib::foreign_bridge::{HostRuntime, register_default_host_runtime};
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    use flick_vm_stdlib::host::NativeHostOps;

    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    let host_ops = Some(&host::NATIVE_HOST_OPS as &'static dyn NativeHostOps);
    #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
    let host_ops = None;

    #[cfg(not(target_arch = "wasm32"))]
    let runtime = HostRuntime {
        host_ops,
        ffi_linker: Some(&ffi::NATIVE_FFI_LINKER),
    };
    #[cfg(target_arch = "wasm32")]
    let runtime = HostRuntime { host_ops };

    let _ = register_default_host_runtime(runtime);

    #[cfg(all(feature = "http", not(target_arch = "wasm32")))]
    {
        let _ = flick_vm_engine::register_http_worker_hook(&http_worker::NATIVE_HTTP_WORKER_HOOK);
    }
}
