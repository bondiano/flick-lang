//! Pre-emission region compilation descriptors, site identities, safepoint
//! metadata, and value-transfer instrumentation (#2539).
//!
//! Strictly `#![forbid(unsafe_code)]` and `wasm32`-clean. Passed to
//! [`super::backend::RegionBackend::compile_loop_plan`] and
//! [`super::backend::RegionBackend::compile_region_plan`] *before* any Wasm
//! bytes are emitted, so alternative code producers (such as LLVM) can consume
//! validated plans directly without traversing the hand-written Wasm emitter.

#![cfg(feature = "wasm-region-emit")]

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};

use flick_vm_core::flat::abi_bridge::{CAP_RC, CAP_SCALAR, CAP_UTF16, RuntimeBoundaryDescriptor};

use super::backend::RegionImage;
use super::region::RegionEntryMeta;

/// Stable site identity paired with its cache generation for invalidation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RegionSiteId {
    /// Engine `Prepared::functions` index.
    pub function_code: usize,
    /// Optional loop bytecode PC for loop-level compilation units.
    pub loop_pc: Option<usize>,
    /// Monotonic generation ID used to discard stale background compilations.
    pub generation: u64,
}

/// Typed value classification across VM <-> compiled region boundaries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RegionValueType {
    Unit,
    Bool,
    Int32,
    Float64,
    HeapPtr,
    AnyTagged,
}

/// Safepoint descriptor mapping a bytecode PC to live registers and owner state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SafepointMapping {
    pub pc: usize,
    pub live_slots: Vec<u16>,
    pub owner_active: bool,
}

/// Lock-free instrumentation of compile, execution, and boundary transfer cost.
#[derive(Debug, Default)]
pub struct TransferMetrics {
    pub compile_count: AtomicU64,
    pub compile_failures: AtomicU64,
    pub compile_nanos: AtomicU64,
    pub exec_calls: AtomicU64,
    pub exec_nanos: AtomicU64,
    pub transfers_in: AtomicU64,
    pub transfers_out: AtomicU64,
    pub bailouts: AtomicU64,
    pub cache_bytes: AtomicU64,
}

/// Point-in-time snapshot of [`TransferMetrics`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct TransferMetricsSnapshot {
    pub compile_count: u64,
    pub compile_failures: u64,
    pub compile_nanos: u64,
    pub exec_calls: u64,
    pub exec_nanos: u64,
    pub transfers_in: u64,
    pub transfers_out: u64,
    pub bailouts: u64,
    pub cache_bytes: u64,
}

impl TransferMetrics {
    #[must_use]
    pub fn snapshot(&self) -> TransferMetricsSnapshot {
        TransferMetricsSnapshot {
            compile_count: self.compile_count.load(Ordering::Relaxed),
            compile_failures: self.compile_failures.load(Ordering::Relaxed),
            compile_nanos: self.compile_nanos.load(Ordering::Relaxed),
            exec_calls: self.exec_calls.load(Ordering::Relaxed),
            exec_nanos: self.exec_nanos.load(Ordering::Relaxed),
            transfers_in: self.transfers_in.load(Ordering::Relaxed),
            transfers_out: self.transfers_out.load(Ordering::Relaxed),
            bailouts: self.bailouts.load(Ordering::Relaxed),
            cache_bytes: self.cache_bytes.load(Ordering::Relaxed),
        }
    }
}

/// Returns the active target's [`RuntimeBoundaryDescriptor`] (`#2531`).
#[must_use]
pub const fn active_boundary_descriptor() -> RuntimeBoundaryDescriptor {
    #[cfg(target_arch = "wasm32")]
    {
        RuntimeBoundaryDescriptor::for_wasm32(CAP_SCALAR | CAP_RC | CAP_UTF16)
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        RuntimeBoundaryDescriptor::for_native64(CAP_SCALAR | CAP_RC | CAP_UTF16)
    }
}

/// Validated integer-loop compilation request handed to [`super::backend::RegionBackend`]
/// before any target bytecode or Wasm module is emitted.
pub struct ValidatedLoopPlan<'a> {
    pub site: RegionSiteId,
    pub abi: RuntimeBoundaryDescriptor,
    pub inputs: Vec<RegionValueType>,
    pub outputs: Vec<RegionValueType>,
    pub iter_cost: u64,
    /// Lazy LLVM IR lowering producer for native LLVM-enabled evaluators.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub emit_llvm_ir: &'a dyn Fn(super::llvm_loop_ir::LlvmLoopTarget) -> String,
    /// Lazy default Wasm byte emitter used by Cranelift and browser backends.
    pub emit_wasm: &'a dyn Fn() -> Result<Vec<u8>, String>,
}

/// Validated pure-region compilation request handed to [`super::backend::RegionBackend`]
/// before any Wasm bytes are emitted.
pub struct ValidatedRegionPlan<'a> {
    pub sites: Vec<RegionSiteId>,
    pub abi: RuntimeBoundaryDescriptor,
    pub entries: &'a [RegionEntryMeta],
    pub globals: &'a [usize],
    pub makers: &'a BTreeSet<usize>,
    pub safepoints: Vec<SafepointMapping>,
    pub generation: u64,
    /// Lazy default Wasm byte emitter used by Cranelift and browser backends.
    pub emit_wasm: &'a dyn Fn() -> Result<RegionImage, String>,
}
