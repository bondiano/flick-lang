//! Declarative Wasmtime [`Engine`] construction shared across workspace hosts.

use std::path::PathBuf;

#[cfg(feature = "cache")]
use wasmtime::{Cache, CacheConfig};
use wasmtime::{Config, Engine, OptLevel as WasmtimeOptLevel, Strategy};

/// Cranelift optimization level selected by [`EngineSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptLevel {
    /// Disable Cranelift optimizations.
    None,
    /// Optimize generated machine code for execution speed.
    Speed,
    /// Optimize generated machine code for speed and code size.
    SpeedAndSize,
}

impl From<OptLevel> for WasmtimeOptLevel {
    fn from(level: OptLevel) -> Self {
        match level {
            OptLevel::None => Self::None,
            OptLevel::Speed => Self::Speed,
            OptLevel::SpeedAndSize => Self::SpeedAndSize,
        }
    }
}

/// Declarative configuration for building a Wasmtime [`Engine`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "declarative mirror of Wasmtime Config feature toggles"
)]
pub struct EngineSpec {
    /// Explicit Cranelift optimization level (also selects [`Strategy::Cranelift`]).
    pub opt_level: Option<OptLevel>,
    /// Canonicalize floating-point NaN bit patterns for deterministic execution.
    pub nan_canonicalization: bool,
    /// Enable instruction fuel metering on stores created from this engine.
    pub consume_fuel: bool,
    /// Enable epoch-based interruption for cooperative cancellation.
    pub epoch_interruption: bool,
    /// Enable the WebAssembly Component Model (requires the `component-model` feature).
    pub component_model: bool,
    /// Explicitly enable or disable core Wasm multi-value support (`None` keeps Wasmtime's default).
    pub multi_value: Option<bool>,
    /// Explicitly enable or disable core Wasm tail calls (`None` keeps Wasmtime's default).
    pub tail_call: Option<bool>,
    /// Maximum WebAssembly execution stack size in bytes (`None` keeps Wasmtime's default).
    pub max_wasm_stack: Option<usize>,
    /// Maximum fiber/async stack size in bytes (`None` keeps Wasmtime's default).
    pub async_stack_size: Option<usize>,
    /// Optional disk cache directory for compiled artifacts (requires the `cache` feature).
    pub cache_dir: Option<PathBuf>,
}

/// Builds a Wasmtime [`Engine`] configured according to `spec`.
pub fn build_engine(spec: &EngineSpec) -> Result<Engine, String> {
    build_engine_with(spec, |_| {})
}

/// Like [`build_engine`], after `configure` sets what no spec describes.
pub fn build_engine_with(
    spec: &EngineSpec,
    configure: impl FnOnce(&mut Config),
) -> Result<Engine, String> {
    let mut config = Config::new();
    if let Some(level) = spec.opt_level {
        config.strategy(Strategy::Cranelift);
        config.cranelift_opt_level(level.into());
    }
    config.cranelift_nan_canonicalization(spec.nan_canonicalization);
    config.consume_fuel(spec.consume_fuel);
    config.epoch_interruption(spec.epoch_interruption);

    #[cfg(feature = "component-model")]
    {
        config.wasm_component_model(spec.component_model);
    }
    #[cfg(not(feature = "component-model"))]
    if spec.component_model {
        return Err(
            "wasmtime component-model support is not enabled in flick-wasmtime-host".to_owned(),
        );
    }

    if let Some(multi_value) = spec.multi_value {
        config.wasm_multi_value(multi_value);
    }
    if let Some(tail_call) = spec.tail_call {
        config.wasm_tail_call(tail_call);
    }
    if let Some(max_wasm_stack) = spec.max_wasm_stack {
        config.max_wasm_stack(max_wasm_stack);
    }
    if let Some(async_stack_size) = spec.async_stack_size {
        config.async_stack_size(async_stack_size);
    }

    #[cfg(feature = "cache")]
    {
        let cache = spec.cache_dir.as_deref().and_then(|dir| {
            let mut cache_config = CacheConfig::new();
            cache_config.with_directory(dir);
            Cache::new(cache_config).ok()
        });
        config.cache(cache);
    }
    #[cfg(not(feature = "cache"))]
    if spec.cache_dir.is_some() {
        return Err("wasmtime cache support is not enabled in flick-wasmtime-host".to_owned());
    }

    configure(&mut config);
    Engine::new(&config).map_err(|err| err.to_string())
}
