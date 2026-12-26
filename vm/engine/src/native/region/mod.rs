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
    use super::heap::loop_entries::LoopEntries;
    use super::heap::run::HeapRegions;
    use super::heap::select::HeapPlan;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    use super::hot::HotSet;
    use crate::native::backend::{RegionBackend, active_region_backend};
    use crate::opcode::Prepared as EnginePrepared;

    /// Minimum pure-region invocations before a lazy browser backend pays the
    /// one-time `WebAssembly.Module` compile + instantiate cost.
    const BROWSER_REGION_CALL_THRESHOLD: u32 = 8;

    struct LazySource {
        plan: HeapPlan,
        backend: Arc<dyn RegionBackend>,
    }

    #[derive(Default)]
    pub struct CompiledRegionModule {
        entries: Vec<RegionEntryMeta>,
        entry_by_code: BTreeMap<usize, usize>,
        loops: LoopEntries,
        all_deps: BTreeSet<Name>,
        /// The compiled regions, once there are any; `None` if compiling them
        /// failed. Shared with the thread that compiles them in the background.
        regions: Arc<OnceLock<Option<HeapRegions>>>,
        background: bool,
        lazy_source: Mutex<Option<LazySource>>,
        call_hits: AtomicU32,
    }

    impl fmt::Debug for CompiledRegionModule {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("CompiledRegionModule")
                .field("entries", &self.entries.len())
                .field("compiled", &self.regions.get().is_some())
                .finish_non_exhaustive()
        }
    }

    impl CompiledRegionModule {
        /// Finds the pure regions now and compiles them on another thread; the
        /// Engine interprets them until they are ready.
        /// A backend that compiles lazily does so as in [`Self::compile_all`].
        pub fn compile_in_background(bytecode: &Arc<EnginePrepared>) -> Result<Self, String> {
            let Some(backend) = active_region_backend() else {
                return Ok(Self::default());
            };
            Self::from_plan(HeapPlan::plain(bytecode), backend, true)
        }

        pub fn compile_all(bytecode: &Arc<EnginePrepared>) -> Result<Self, String> {
            let Some(backend) = active_region_backend() else {
                return Ok(Self::default());
            };
            Self::from_plan(HeapPlan::plain(bytecode), backend, false)
        }

        /// Compiles the pure regions of `bytecode` using an explicit [`RegionBackend`].
        pub fn compile_all_with_backend(
            bytecode: &Arc<EnginePrepared>,
            backend: Arc<dyn RegionBackend>,
        ) -> Result<Self, String> {
            Self::from_plan(HeapPlan::plain(bytecode), backend, false)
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
            Self::from_plan(HeapPlan::analyze(bytecode, hot), backend, false)
        }

        fn from_plan(
            plan: HeapPlan,
            backend: Arc<dyn RegionBackend>,
            background: bool,
        ) -> Result<Self, String> {
            if plan.regions.entries.is_empty() {
                return Ok(Self::default());
            }
            let mut module = Self {
                entries: plan.regions.entries.clone(),
                entry_by_code: plan.regions.entry_by_code.clone(),
                loops: plan.loops.clone(),
                all_deps: plan.regions.all_deps.clone(),
                ..Self::default()
            };
            if backend.prefers_lazy_instantiation() {
                module.lazy_source = Mutex::new(Some(LazySource { plan, backend }));
                return Ok(module);
            }
            if background {
                module.background = true;
                let slot = Arc::clone(&module.regions);
                // If this fails, the program stays interpreted, as it does if
                // the thread does not start.
                let compile = move || {
                    let _ = slot.set(HeapRegions::compile(backend.as_ref(), &plan).ok());
                };
                let _ = thread::Builder::new()
                    .name("flick-region-compile".to_owned())
                    .spawn(compile);
            } else {
                let regions = HeapRegions::compile(backend.as_ref(), &plan)?;
                let _ = module.regions.set(Some(regions));
            }
            Ok(module)
        }

        #[must_use]
        pub fn compiled_count(&self) -> usize {
            self.entries.len()
        }

        #[must_use]
        pub fn has_entry(&self, code: usize) -> bool {
            self.entry_by_code.contains_key(&code)
        }

        /// The function that runs the loop `id`, whose turns call `code`.
        #[must_use]
        pub(crate) fn loop_entry(&self, code: usize, id: usize) -> Option<usize> {
            self.loops.get(&(code, id)).copied()
        }

        /// Whether the module still compiles in the background.
        #[must_use]
        pub fn is_compiling(&self) -> bool {
            self.background && self.regions.get().is_none()
        }

        /// The place of the entry for `code` in the compiled regions, and what is
        /// known of it.
        #[must_use]
        pub(crate) fn entry_for(&self, code: usize) -> Option<(usize, &RegionEntryMeta)> {
            let at = *self.entry_by_code.get(&code)?;
            Some((at, self.entries.get(at)?))
        }

        /// The compiled regions. A backend that compiles lazily does so once the
        /// calls are worth it.
        ///
        /// `None` before that, and if compiling them failed.
        #[must_use]
        pub(crate) fn resolve(&self, force: bool, entry_has_loop: bool) -> Option<&HeapRegions> {
            if let Some(regions) = self.regions.get() {
                return regions.as_ref();
            }
            if self.background {
                return None;
            }
            if !force && !entry_has_loop {
                let hits = self
                    .call_hits
                    .fetch_add(1, Ordering::Relaxed)
                    .saturating_add(1);
                if hits < BROWSER_REGION_CALL_THRESHOLD {
                    return None;
                }
            }
            self.regions
                .get_or_init(|| {
                    let LazySource { plan, backend } = self.lazy_source.lock().ok()?.take()?;
                    HeapRegions::compile(backend.as_ref(), &plan).ok()
                })
                .as_ref()
        }

        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        #[must_use]
        pub fn wasm_bytes(&self) -> &[u8] {
            let regions = self.regions.get().and_then(Option::as_ref);
            regions.map_or(&[], |regions| &regions.wasm)
        }

        #[must_use]
        pub fn all_deps(&self) -> BTreeSet<Name> {
            self.all_deps.clone()
        }

        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        pub fn validate_standalone_wasm(&self) -> Result<(), String> {
            if self.wasm_bytes().is_empty() {
                return Ok(());
            }
            Validator::new()
                .validate_all(self.wasm_bytes())
                .map(|_| ())
                .map_err(|err| err.to_string())
        }
    }

    #[cfg(all(test, feature = "native-regions", not(target_arch = "wasm32")))]
    mod background_tests;
}
