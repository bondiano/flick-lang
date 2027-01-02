//! Compiles the functions without effects into WebAssembly that runs on the
//! objects of the VM heap, and keeps a live `NativeRegionCache`.

#![allow(
    clippy::cast_possible_wrap,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss
)]

#[cfg(feature = "wasm-region-emit")]
mod body;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod compiled;
#[cfg(feature = "wasm-region-emit")]
mod emit;
#[cfg(feature = "wasm-region-emit")]
mod emit_call_ops;
#[cfg(feature = "wasm-region-emit")]
mod emit_calls;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_arith;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_bits;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_cmp;
mod emit_ops_conv;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_ord;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_switch;
#[cfg(feature = "wasm-region-emit")]
mod facts;
#[cfg(feature = "wasm-region-emit")]
mod facts_helpers;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod heap;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub mod hot;
pub mod invalidation;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod layout;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod select;
#[cfg(feature = "wasm-region-emit")]
mod select_pure;

pub use invalidation::{NativeRegionCache, RegionId};

/// Metadata describing one exported entry function in a [`CompiledRegionModule`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegionEntryMeta {
    /// Engine `Prepared::functions` index.
    pub code: usize,
    /// Expected number of Engine arguments (`params.len()`).
    pub param_count: usize,
    /// Indices into `Prepared::globals` transitively referenced by this entry.
    pub referenced_globals: Vec<usize>,
    /// Whether a call adds items to the list of a generator that the machine runs.
    pub yields: bool,
    /// Direct `Instr::Loop` targets when this entry wraps a compiled integer loop.
    pub integer_loop_candidates: Vec<usize>,
}

#[cfg(feature = "wasm-region-emit")]
pub use compiled::CompiledRegionModule;

#[cfg(not(feature = "wasm-region-emit"))]
use std::sync::Arc;

#[cfg(not(feature = "wasm-region-emit"))]
use crate::opcode::Prepared as EnginePrepared;

#[cfg(not(feature = "wasm-region-emit"))]
#[derive(Debug, Default)]
pub struct CompiledRegionModule;

#[cfg(not(feature = "wasm-region-emit"))]
impl CompiledRegionModule {
    pub fn compile_all(_bytecode: &Arc<EnginePrepared>) -> Result<Self, String> {
        Ok(Self)
    }

    #[must_use]
    pub const fn compile_when_hot(_bytecode: &Arc<EnginePrepared>) -> Self {
        Self
    }

    #[must_use]
    pub const fn is_compiling(&self) -> bool {
        false
    }

    #[must_use]
    pub const fn compiled_count(&self) -> usize {
        0
    }

    #[must_use]
    pub const fn has_entry(&self, _code: usize) -> bool {
        false
    }
}
