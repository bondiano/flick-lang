//! Wasmtime configuration and resource accounting for backend components,
//! backed by [`flick_wasmtime_host`].

use std::path::Path;
use std::{panic, thread};

use flick_wasmtime_host::{EngineSpec, build_engine};
use wasmtime::Engine;

pub use flick_wasmtime_host::{
    Cancellation, MemoryLimits, describe_trap as why, memory_limits, prepare,
};

/// The Wasm stack of a call: release optimization of a long function recurses
/// as deep as its let chain, and 16 MiB fit 10,000 lines.
const MAX_WASM_STACK: usize = 16 << 20;
/// The native stack of a call: the Wasm stack and the host's frames around it.
const CALL_STACK: usize = MAX_WASM_STACK + (4 << 20);

pub fn engine(cache_dir: Option<&Path>) -> Result<Engine, String> {
    build_engine(&EngineSpec {
        nan_canonicalization: true,
        consume_fuel: true,
        epoch_interruption: true,
        component_model: true,
        // a call's fiber needs room above the Wasm stack
        max_wasm_stack: Some(MAX_WASM_STACK),
        async_stack_size: Some(MAX_WASM_STACK + (1 << 20)),
        cache_dir: cache_dir.map(Path::to_path_buf),
        ..EngineSpec::default()
    })
}

/// Runs `call`, which enters a component, on a thread of its own with room
/// for the Wasm stack the engine allows, whatever stack the caller has.
pub(crate) fn on_call_stack<T: Send>(call: impl FnOnce() -> T + Send) -> T {
    thread::scope(|scope| {
        thread::Builder::new()
            .stack_size(CALL_STACK)
            .spawn_scoped(scope, call)
            .expect("a thread for a component call")
            .join()
            .unwrap_or_else(|panic| panic::resume_unwind(panic))
    })
}
