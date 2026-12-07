//! Cranelift pure-region compiler, standalone Wasm validator, runtime executor,
//! and live `NativeRegionCache`.

#![allow(
    clippy::cast_possible_wrap,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss
)]

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod arena;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod arena_compact;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod arena_compact_array;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod emit;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod emit_call_ops;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod emit_calls;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod emit_ops;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod emit_ops_arith;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod emit_ops_cmp;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod emit_ops_data;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod emit_ops_match;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod emit_ops_seq;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod facts;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) mod hot;
pub mod invalidation;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod layout;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) mod runtime;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod runtime_cmp;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod runtime_intrinsics;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod runtime_marshal;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod runtime_match;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod runtime_ops;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod runtime_unmarshal;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod runtime_unmarshal_ptr;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) mod select;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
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
    /// Tier-1 `Prepared::functions` index.
    pub code: usize,
    /// Entry calling convention.
    pub kind: RegionEntryKind,
    /// Expected number of Tier-1 arguments (`params.len()`).
    pub param_count: usize,
    /// Exact transitive global `Name` dependencies for cache invalidation.
    pub deps: BTreeSet<Name>,
    /// Indices into `Prepared::globals` transitively referenced by this entry.
    pub referenced_globals: Vec<usize>,
    /// Direct `Instr::Loop` targets when this entry wraps a compiled integer loop.
    pub integer_loop_candidates: Vec<usize>,
}

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
pub(crate) use enabled::CompiledRegionModule;

#[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
use crate::tier1::opcode::Prepared as Tier1Prepared;

#[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
#[derive(Debug, Default)]
pub(crate) struct CompiledRegionModule;

#[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
impl CompiledRegionModule {
    #[expect(
        clippy::unnecessary_wraps,
        reason = "matches native-regions signature when Cranelift regions are disabled"
    )]
    pub(crate) fn compile_all(_bytecode: &Tier1Prepared) -> Result<Self, String> {
        Ok(Self)
    }

    #[must_use]
    #[expect(
        clippy::unused_self,
        reason = "matches native-regions signature when Cranelift regions are disabled"
    )]
    pub(crate) const fn compiled_count(&self) -> usize {
        0
    }

    #[must_use]
    #[expect(
        clippy::unused_self,
        reason = "matches native-regions signature when Cranelift regions are disabled"
    )]
    pub(crate) const fn has_entry(&self, _code: usize) -> bool {
        false
    }

    #[must_use]
    #[expect(
        clippy::unused_self,
        reason = "matches native-regions signature when Cranelift regions are disabled"
    )]
    pub(crate) fn all_deps(&self) -> BTreeSet<Name> {
        BTreeSet::new()
    }
}

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
mod enabled {
    use std::collections::{BTreeMap, BTreeSet};

    use flick_core::ir::memory::Name;
    use wasmparser::Validator;

    use super::RegionEntryMeta;
    use super::hot::HotSet;
    use super::runtime::{RegionInstance, build_and_instantiate};
    use crate::tier1::opcode::Prepared as Tier1Prepared;

    #[derive(Debug, Default)]
    pub(crate) struct CompiledRegionModule {
        wasm_bytes: Vec<u8>,
        entries: Vec<RegionEntryMeta>,
        entry_by_code: BTreeMap<usize, usize>,
        all_deps: BTreeSet<Name>,
        instance: Option<RegionInstance>,
    }

    impl CompiledRegionModule {
        pub(crate) fn compile_all(bytecode: &Tier1Prepared) -> Result<Self, String> {
            Self::compile_with_hot(bytecode, &[])
        }

        /// Compiles the pure regions, taking in the functions of `hot`.
        pub(crate) fn compile_with_hot(
            bytecode: &Tier1Prepared,
            hot: &HotSet,
        ) -> Result<Self, String> {
            let artifacts = build_and_instantiate(bytecode, hot)?;
            Ok(Self {
                wasm_bytes: artifacts.wasm_bytes,
                entries: artifacts.entries,
                entry_by_code: artifacts.entry_by_code,
                all_deps: artifacts.all_deps,
                instance: artifacts.instance,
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

        #[must_use]
        pub(crate) fn instance(&self) -> Option<&RegionInstance> {
            self.instance.as_ref()
        }

        #[must_use]
        pub(crate) fn wasm_bytes(&self) -> &[u8] {
            &self.wasm_bytes
        }

        #[must_use]
        pub(crate) fn all_deps(&self) -> BTreeSet<Name> {
            self.all_deps.clone()
        }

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
