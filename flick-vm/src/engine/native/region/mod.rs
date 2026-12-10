//! Pure-region WebAssembly compiler, standalone Wasm validator, backend-agnostic
//! runtime executor, and live `NativeRegionCache`.

#![allow(
    clippy::cast_possible_wrap,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss
)]

#[cfg(feature = "wasm-region-emit")]
mod arena;
#[cfg(feature = "wasm-region-emit")]
mod arena_compact;
#[cfg(feature = "wasm-region-emit")]
mod arena_compact_array;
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
mod emit_ops_cmp;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_data;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_match;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_seq;
#[cfg(feature = "wasm-region-emit")]
mod facts;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) mod hot;
pub mod invalidation;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod layout;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod runtime;
#[cfg(feature = "wasm-region-emit")]
mod runtime_cmp;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod runtime_intrinsics;
#[cfg(feature = "wasm-region-emit")]
mod runtime_marshal;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod runtime_match;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod runtime_ops;
#[cfg(feature = "wasm-region-emit")]
mod runtime_unmarshal;
#[cfg(feature = "wasm-region-emit")]
mod runtime_unmarshal_ptr;
#[cfg(feature = "wasm-region-emit")]
pub(crate) mod select;
#[cfg(feature = "wasm-region-emit")]
mod select_pure;

use std::collections::BTreeSet;

use flick_core::ir::memory::Name;

pub use invalidation::{NativeRegionCache, RegionId};

/// Entry-point calling convention for a compiled pure region.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegionEntryKind {
    /// Zero-parameter global initializer (`Instr::Global` / `start_global_top`).
    Global,
    /// Direct multi-parameter call (`Instr::Call` / `Instr::TailCall`).
    Call,
    /// Two-parameter closure application (`Instr::Apply` / `Instr::TailApply`).
    Apply,
}

/// Metadata describing one exported entry function in a [`CompiledRegionModule`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegionEntryMeta {
    /// Engine `Prepared::functions` index.
    pub code: usize,
    /// Entry calling convention.
    pub kind: RegionEntryKind,
    /// Expected number of Engine arguments (`params.len()`).
    pub param_count: usize,
    /// Exact transitive global `Name` dependencies for cache invalidation.
    pub deps: BTreeSet<Name>,
    /// Indices into `Prepared::globals` transitively referenced by this entry.
    pub referenced_globals: Vec<usize>,
    /// Direct `Instr::Loop` targets when this entry wraps a compiled integer loop.
    pub integer_loop_candidates: Vec<usize>,
}

#[cfg(feature = "wasm-region-emit")]
pub(crate) use enabled::CompiledRegionModule;

#[cfg(not(feature = "wasm-region-emit"))]
use std::sync::Arc;

#[cfg(not(feature = "wasm-region-emit"))]
use crate::engine::opcode::Prepared as EnginePrepared;

#[cfg(not(feature = "wasm-region-emit"))]
#[derive(Debug, Default)]
pub(crate) struct CompiledRegionModule;

#[cfg(not(feature = "wasm-region-emit"))]
impl CompiledRegionModule {
    #[expect(
        clippy::unnecessary_wraps,
        reason = "matches wasm-region-emit signature when region emission is disabled"
    )]
    pub(crate) fn compile_all(_bytecode: &Arc<EnginePrepared>) -> Result<Self, String> {
        Ok(Self)
    }

    #[must_use]
    #[expect(
        clippy::unused_self,
        reason = "matches wasm-region-emit signature when region emission is disabled"
    )]
    pub(crate) const fn compiled_count(&self) -> usize {
        0
    }

    #[must_use]
    #[expect(
        clippy::unused_self,
        reason = "matches wasm-region-emit signature when region emission is disabled"
    )]
    pub(crate) const fn has_entry(&self, _code: usize) -> bool {
        false
    }

    #[must_use]
    #[expect(
        clippy::unused_self,
        reason = "matches wasm-region-emit signature when region emission is disabled"
    )]
    pub(crate) fn all_deps(&self) -> BTreeSet<Name> {
        BTreeSet::new()
    }
}

#[cfg(feature = "wasm-region-emit")]
mod enabled {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt;
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, Mutex, OnceLock};

    use flick_core::ir::memory::Name;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    use wasmparser::Validator;

    use super::RegionEntryMeta;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    use super::hot::HotSet;
    use super::runtime::encode_and_instantiate_plan;
    use super::select::RegionPlan;
    use crate::engine::native::backend::{
        RegionBackend, RegionModuleHandle, active_region_backend,
    };
    use crate::engine::opcode::Prepared as EnginePrepared;

    /// Minimum pure-region invocations before a lazy browser backend pays the
    /// one-time `WebAssembly.Module` compile + instantiate cost.
    const BROWSER_REGION_CALL_THRESHOLD: u32 = 8;

    struct LazySource {
        bytecode: Arc<EnginePrepared>,
        plan: RegionPlan,
        backend: Arc<dyn RegionBackend>,
    }

    #[derive(Default)]
    pub(crate) struct CompiledRegionModule {
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        wasm_bytes: Vec<u8>,
        entries: Vec<RegionEntryMeta>,
        entry_by_code: BTreeMap<usize, usize>,
        all_deps: BTreeSet<Name>,
        handle: OnceLock<Option<Box<dyn RegionModuleHandle>>>,
        lazy_source: Mutex<Option<LazySource>>,
        call_hits: AtomicU32,
    }

    impl fmt::Debug for CompiledRegionModule {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("CompiledRegionModule")
                .field("entries", &self.entries.len())
                .field("instantiated", &self.handle.get().is_some())
                .finish_non_exhaustive()
        }
    }

    impl CompiledRegionModule {
        pub(crate) fn compile_all(bytecode: &Arc<EnginePrepared>) -> Result<Self, String> {
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            {
                Self::compile_with_hot(bytecode, &[])
            }
            #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
            {
                let Some(backend) = active_region_backend() else {
                    return Ok(Self::default());
                };
                let plan = RegionPlan::analyze_plain(bytecode);
                Self::from_plan(bytecode, plan, backend)
            }
        }

        /// Compiles the pure regions, taking in the functions of `hot`.
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        pub(crate) fn compile_with_hot(
            bytecode: &Arc<EnginePrepared>,
            hot: &HotSet,
        ) -> Result<Self, String> {
            let Some(backend) = active_region_backend() else {
                return Ok(Self::default());
            };
            let plan = RegionPlan::analyze(bytecode, hot);
            Self::from_plan(bytecode, plan, backend)
        }

        fn from_plan(
            bytecode: &Arc<EnginePrepared>,
            plan: RegionPlan,
            backend: Arc<dyn RegionBackend>,
        ) -> Result<Self, String> {
            if plan.entries.is_empty() {
                return Ok(Self::default());
            }
            if backend.prefers_lazy_instantiation() {
                return Ok(Self {
                    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
                    wasm_bytes: Vec::new(),
                    entries: plan.entries.clone(),
                    entry_by_code: plan.entry_by_code.clone(),
                    all_deps: plan.all_deps.clone(),
                    handle: OnceLock::new(),
                    lazy_source: Mutex::new(Some(LazySource {
                        bytecode: Arc::clone(bytecode),
                        plan,
                        backend,
                    })),
                    call_hits: AtomicU32::new(0),
                });
            }
            let (wasm_bytes, built) =
                encode_and_instantiate_plan(bytecode, &plan, backend.as_ref())?;
            #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
            let _ = wasm_bytes;
            let handle = OnceLock::new();
            let _ = handle.set(Some(built));
            Ok(Self {
                #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
                wasm_bytes,
                entries: plan.entries,
                entry_by_code: plan.entry_by_code,
                all_deps: plan.all_deps,
                handle,
                lazy_source: Mutex::new(None),
                call_hits: AtomicU32::new(0),
            })
        }

        #[must_use]
        pub(crate) fn compiled_count(&self) -> usize {
            self.entries.len()
        }

        #[must_use]
        pub(crate) fn has_entry(&self, code: usize) -> bool {
            self.entry_by_code.contains_key(&code)
        }

        #[must_use]
        pub(crate) fn entry_for(&self, code: usize) -> Option<&RegionEntryMeta> {
            let idx = *self.entry_by_code.get(&code)?;
            self.entries.get(idx)
        }

        /// Returns the instantiated region handle, performing lazy Wasm
        /// encoding/instantiation for browser backends once the compile-cost
        /// threshold is crossed.
        ///
        /// Returns `None` while deferred below threshold or if browser
        /// instantiation failed (graceful Engine fallback).
        #[must_use]
        pub(crate) fn resolve_handle(
            &self,
            force_instantiate: bool,
            entry_has_loop: bool,
        ) -> Option<&dyn RegionModuleHandle> {
            if let Some(opt) = self.handle.get() {
                return opt.as_deref();
            }
            if !force_instantiate && !entry_has_loop {
                let hits = self
                    .call_hits
                    .fetch_add(1, Ordering::Relaxed)
                    .saturating_add(1);
                if hits < BROWSER_REGION_CALL_THRESHOLD {
                    return None;
                }
            }
            self.handle
                .get_or_init(|| {
                    let src = self.lazy_source.lock().ok()?.take()?;
                    encode_and_instantiate_plan(&src.bytecode, &src.plan, src.backend.as_ref())
                        .ok()
                        .map(|(_, built)| built)
                })
                .as_deref()
        }

        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        #[must_use]
        pub(crate) fn wasm_bytes(&self) -> &[u8] {
            &self.wasm_bytes
        }

        #[must_use]
        pub(crate) fn all_deps(&self) -> BTreeSet<Name> {
            self.all_deps.clone()
        }

        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        pub(crate) fn validate_standalone_wasm(&self) -> Result<(), String> {
            if self.wasm_bytes.is_empty() {
                return Ok(());
            }
            Validator::new()
                .validate_all(&self.wasm_bytes)
                .map(|_| ())
                .map_err(|err| err.to_string())
        }
    }
}
