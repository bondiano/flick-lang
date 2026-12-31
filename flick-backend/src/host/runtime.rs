//! Wasmtime configuration and resource accounting for backend components,
//! backed by [`flick_wasmtime_host`].

use std::path::Path;

use flick_wasmtime_host::{EngineSpec, build_engine};
use wasmtime::Engine;

use crate::call_stack::MAX_WASM_STACK;
pub use crate::call_stack::on_call_stack;

pub use flick_wasmtime_host::{
    Cancellation, MemoryLimits, describe_trap as why, memory_limits, prepare,
};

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
