//! Wasmtime configuration and resource accounting for backend components,
//! backed by [`flick_wasmtime_host`].

use std::path::Path;

use flick_wasmtime_host::{EngineSpec, build_engine};
use wasmtime::Engine;

pub use flick_wasmtime_host::{
    Cancellation, MemoryLimits, describe_trap as why, memory_limits, prepare,
};

pub fn engine(cache_dir: Option<&Path>) -> Result<Engine, String> {
    build_engine(&EngineSpec {
        nan_canonicalization: true,
        consume_fuel: true,
        epoch_interruption: true,
        component_model: true,
        // Release optimization of a 2000-line function recurses deeper than
        // Wasmtime's default 512 KiB; a call's fiber needs room above that.
        max_wasm_stack: Some(4 << 20),
        async_stack_size: Some(5 << 20),
        cache_dir: cache_dir.map(Path::to_path_buf),
        ..EngineSpec::default()
    })
}
