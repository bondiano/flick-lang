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
mod emit_list_cb;
#[cfg(feature = "wasm-region-emit")]
mod emit_list_cb_body;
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
mod emit_ops_data;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_match;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_seq;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_seq_branch;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_str_read;
#[cfg(feature = "wasm-region-emit")]
mod emit_ops_switch;
#[cfg(feature = "wasm-region-emit")]
mod facts;
#[cfg(feature = "wasm-region-emit")]
mod facts_helpers;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) mod heap;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub mod hot;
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
mod runtime_list_ops;
#[cfg(feature = "wasm-region-emit")]
mod runtime_marshal;
#[cfg(feature = "wasm-region-emit")]
mod runtime_marshal_ptr;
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
pub use enabled::CompiledRegionModule;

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

    pub fn compile_in_background(_bytecode: &Arc<EnginePrepared>) -> Result<Self, String> {
        Ok(Self)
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

    #[must_use]
    pub fn all_deps(&self) -> BTreeSet<Name> {
        BTreeSet::new()
    }
}

#[cfg(feature = "wasm-region-emit")]
mod enabled {
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt;
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, Mutex, OnceLock};
    use std::thread;

    use flick_core::ir::memory::Name;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    use wasmparser::Validator;

    use super::RegionEntryMeta;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    use super::heap::run::HeapRegions;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    use super::hot::HotSet;
    use super::runtime::encode_plan;
    use super::select::RegionPlan;
    use crate::native::backend::{RegionBackend, RegionModuleHandle, active_region_backend};
    use crate::opcode::Prepared as EnginePrepared;

    /// Minimum pure-region invocations before a lazy browser backend pays the
    /// one-time `WebAssembly.Module` compile + instantiate cost.
    const BROWSER_REGION_CALL_THRESHOLD: u32 = 8;

    struct LazySource {
        bytecode: Arc<EnginePrepared>,
        plan: RegionPlan,
        backend: Arc<dyn RegionBackend>,
    }

    /// The compiled module, once there is one; `None` if compiling it failed.
    type HandleSlot = OnceLock<Option<Box<dyn RegionModuleHandle>>>;

    #[derive(Default)]
    pub struct CompiledRegionModule {
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        wasm_bytes: Arc<Vec<u8>>,
        entries: Vec<RegionEntryMeta>,
        entry_by_code: BTreeMap<usize, usize>,
        all_deps: BTreeSet<Name>,
        /// Shared with the thread that compiles the module in the background.
        handle: Arc<HandleSlot>,
        background: bool,
        lazy_source: Mutex<Option<LazySource>>,
        call_hits: AtomicU32,
        /// The regions that also run over the heap, once they are compiled.
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        heap: Arc<OnceLock<Option<HeapRegions>>>,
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
        /// Encodes and validates the pure regions now and compiles them on
        /// another thread; the Engine interprets them until they are ready.
        /// A backend that compiles lazily does so as in [`Self::compile_all`].
        pub fn compile_in_background(bytecode: &Arc<EnginePrepared>) -> Result<Self, String> {
            let Some(backend) = active_region_backend() else {
                return Ok(Self::default());
            };
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            let plan = RegionPlan::analyze(bytecode, &[]);
            #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
            let plan = RegionPlan::analyze_plain(bytecode);
            Self::from_plan(bytecode, plan, backend, true)
        }

        pub fn compile_all(bytecode: &Arc<EnginePrepared>) -> Result<Self, String> {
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
                Self::from_plan(bytecode, plan, backend, false)
            }
        }

        /// Compiles the pure regions, taking in the functions of `hot`.
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        pub fn compile_with_hot(
            bytecode: &Arc<EnginePrepared>,
            hot: &HotSet,
        ) -> Result<Self, String> {
            let Some(backend) = active_region_backend() else {
                return Ok(Self::default());
            };
            let plan = RegionPlan::analyze(bytecode, hot);
            Self::from_plan(bytecode, plan, backend, false)
        }

        fn from_plan(
            bytecode: &Arc<EnginePrepared>,
            plan: RegionPlan,
            backend: Arc<dyn RegionBackend>,
            background: bool,
        ) -> Result<Self, String> {
            if plan.entries.is_empty() {
                return Ok(Self::default());
            }
            if backend.prefers_lazy_instantiation() {
                return Ok(Self {
                    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
                    wasm_bytes: Arc::default(),
                    entries: plan.entries.clone(),
                    entry_by_code: plan.entry_by_code.clone(),
                    all_deps: plan.all_deps.clone(),
                    handle: Arc::default(),
                    background: false,
                    lazy_source: Mutex::new(Some(LazySource {
                        bytecode: Arc::clone(bytecode),
                        plan,
                        backend,
                    })),
                    call_hits: AtomicU32::new(0),
                    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
                    heap: Arc::default(),
                });
            }
            let encoded = encode_plan(bytecode, &plan)?;
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            let wasm_bytes = Arc::clone(&encoded.wasm_bytes);
            let handle = Arc::<HandleSlot>::default();
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            let heap = Arc::<OnceLock<Option<HeapRegions>>>::default();
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            let compile_heap = {
                let (slot, bytecode) = (Arc::clone(&heap), Arc::clone(bytecode));
                let wanted = backend.runs_over_heap();
                move || {
                    let regions = wanted.then(|| HeapRegions::compile(&bytecode));
                    // without them the same calls run with an arena
                    debug_assert!(!matches!(regions, Some(Err(_))), "{regions:?}");
                    let _ = slot.set(regions.and_then(Result::ok).flatten());
                }
            };
            if background {
                let slot = Arc::clone(&handle);
                // The module is valid already, so only the backend can fail
                // here; the program then stays interpreted, as it does if the
                // thread does not start.
                let compile = move || {
                    // First: calls that ran with an arena in between could
                    // switch off regions that are worth it over the heap.
                    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
                    compile_heap();
                    let _ = slot.set(encoded.instantiate(backend.as_ref()).ok());
                };
                let _ = thread::Builder::new()
                    .name("flick-region-compile".to_owned())
                    .spawn(compile);
            } else {
                let _ = handle.set(Some(encoded.instantiate(backend.as_ref())?));
                #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
                compile_heap();
            }
            Ok(Self {
                #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
                wasm_bytes,
                entries: plan.entries,
                entry_by_code: plan.entry_by_code,
                all_deps: plan.all_deps,
                handle,
                background,
                lazy_source: Mutex::new(None),
                call_hits: AtomicU32::new(0),
                #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
                heap,
            })
        }

        #[must_use]
        pub fn compiled_count(&self) -> usize {
            self.entries.len()
        }

        #[must_use]
        pub fn has_entry(&self, code: usize) -> bool {
            self.entry_by_code.contains_key(&code)
        }

        /// Whether the module still compiles in the background.
        #[must_use]
        pub fn is_compiling(&self) -> bool {
            self.background && self.handle.get().is_none()
        }

        #[must_use]
        pub(crate) fn entry_for(&self, code: usize) -> Option<&RegionEntryMeta> {
            let idx = *self.entry_by_code.get(&code)?;
            self.entries.get(idx)
        }

        /// The regions that need no copy of what they read.
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        #[must_use]
        pub(crate) fn heap(&self) -> Option<&HeapRegions> {
            self.heap.get()?.as_ref()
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
            if self.background {
                return None;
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
                    encode_plan(&src.bytecode, &src.plan)
                        .and_then(|encoded| encoded.instantiate(src.backend.as_ref()))
                        .ok()
                })
                .as_deref()
        }

        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        #[must_use]
        pub fn wasm_bytes(&self) -> &[u8] {
            &self.wasm_bytes
        }

        #[must_use]
        pub fn all_deps(&self) -> BTreeSet<Name> {
            self.all_deps.clone()
        }

        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        pub fn validate_standalone_wasm(&self) -> Result<(), String> {
            if self.wasm_bytes.is_empty() {
                return Ok(());
            }
            Validator::new()
                .validate_all(&self.wasm_bytes)
                .map(|_| ())
                .map_err(|err| err.to_string())
        }
    }

    #[cfg(all(test, feature = "native-regions", not(target_arch = "wasm32")))]
    mod background_tests;
}
