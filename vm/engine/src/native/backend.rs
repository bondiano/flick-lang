//! Pluggable WebAssembly instantiation and linear-memory host seam for native
//! integer loops and pure regions.
//!
//! Native targets default to the built-in `wasmtime` + Cranelift backend when
//! the `native-regions` feature is enabled. `wasm32` hosts (such as
//! `flick-vm-wasm`) register a browser WebAssembly backend via
//! [`register_region_backend`] so the exact same emitted Wasm modules and
//! `"flick_vm"` host runtime execute on both native and browser engines.

#![cfg(feature = "wasm-region-emit")]

use std::collections::HashMap;
use std::fmt;
use std::sync::{Arc, OnceLock};

use flick_vm_core::flat::FlatVal;

use super::MAX_INPUTS;
use super::hooks::RegionBailoutKind;
pub use super::region::layout::RegionTables;
use super::region::runtime_intrinsics::{handle_prim_intrinsic, handle_prim_record_update};
use super::region::runtime_match::handle_prim_match;
use super::region::runtime_ops::handle_prim_binary;

/// Raw result of invoking an instantiated native integer loop export `"run"`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoopCallResult {
    /// Export returned normally with `(status, v0..v7, remaining_budget)`.
    Completed {
        status: i32,
        values: [i32; MAX_INPUTS],
        remaining: i64,
    },
    /// Export trapped at runtime.
    Trap,
}

/// An instantiated native integer loop WebAssembly module exporting `"run"`.
pub trait LoopInstance: fmt::Debug + Send + Sync {
    /// Calls the exported `"run"` function once with `(values, budget, force_trap)`.
    fn run(&self, values: [i32; MAX_INPUTS], budget: i64, force_trap: bool) -> LoopCallResult;
}

/// Backend-independent per-invocation host state shared across `"flick_vm"`
/// imports and host/Wasm marshaling.
#[derive(Debug)]
pub struct RegionHostData {
    pub(crate) tables: Arc<RegionTables>,
    pub(crate) ext_cells: Vec<FlatVal>,
    pub(crate) ext_cell_ids: HashMap<u32, u32>,
    pub(crate) extra_tags: Vec<String>,
    pub(crate) extra_record_fields: Vec<String>,
    pub(crate) boundary_nodes: usize,
    pub(crate) node_budget: Option<usize>,
    pub(crate) copies: u64,
}

impl RegionHostData {
    /// Creates fresh host state backed by the region's immutable interned tables.
    #[must_use]
    pub fn new(tables: Arc<RegionTables>) -> Self {
        Self {
            tables,
            ext_cells: Vec::new(),
            ext_cell_ids: HashMap::new(),
            extra_tags: Vec::new(),
            extra_record_fields: Vec::new(),
            boundary_nodes: 0,
            node_budget: None,
            copies: 0,
        }
    }

    /// Clears transient per-invocation boundary tables before a region entry call.
    pub(crate) fn reset(&mut self) {
        self.ext_cells.clear();
        self.ext_cell_ids.clear();
        self.extra_tags.clear();
        self.extra_record_fields.clear();
        self.boundary_nodes = 0;
        self.node_budget = None;
        self.copies = 0;
    }
}

/// Linear-memory and Wasm-global host interface used by `"flick_vm"` imports
/// and `reference::Heap` <-> Wasm marshaling/unmarshaling.
pub trait ArenaHost {
    /// Reads a little-endian `u32` from linear memory at byte offset `off`.
    fn read_u32(&self, off: u32) -> Option<u32>;
    /// Reads a little-endian `u64` from linear memory at byte offset `off`.
    fn read_u64(&self, off: u32) -> Option<u64>;
    /// Copies `dst.len()` bytes starting at byte offset `off` into `dst`.
    fn read_bytes_into(&self, off: u32, dst: &mut [u8]) -> bool;
    /// Writes a little-endian `u32` to linear memory at byte offset `off`.
    fn write_u32(&mut self, off: u32, val: u32);
    /// Writes a little-endian `u64` to linear memory at byte offset `off`.
    fn write_u64(&mut self, off: u32, val: u64);
    /// Copies `bytes` into linear memory starting at byte offset `off`.
    fn write_bytes(&mut self, off: u32, bytes: &[u8]);
    /// Allocates `size` bytes via the module's exported `"__arena_alloc"`.
    fn alloc(&mut self, size: i32) -> Result<u32, RegionBailoutKind>;
    /// Reads the module's exported `"__bailout_code"` global.
    fn bailout_code(&mut self) -> i32;
    /// Writes the module's exported `"__bailout_code"` global.
    fn set_bailout(&mut self, code: i32);
    /// Reads the module's exported `"__fuel"` global.
    fn fuel(&mut self) -> i64;
    /// Writes the module's exported `"__fuel"` global.
    fn set_fuel(&mut self, val: i64);
    /// Borrows the region's backend-independent host state.
    fn host_data(&self) -> &RegionHostData;
    /// Mutably borrows the region's backend-independent host state.
    fn host_data_mut(&mut self) -> &mut RegionHostData;

    /// Reads `len` bytes starting at byte offset `off` into a newly allocated buffer.
    fn read_bytes(&self, off: u32, len: usize) -> Option<Vec<u8>> {
        let mut buf = vec![0_u8; len];
        self.read_bytes_into(off, &mut buf).then_some(buf)
    }
}

/// Exclusive per-call execution handle for an instantiated pure-region module.
pub trait RegionExecution: ArenaHost {
    /// Resets the region's arena pointer, end, fuel, hook flags, and stack budget.
    fn reset_state(&mut self, fuel: i64, hook_flags: i32, stack_budget: i32) -> bool;
    /// Seeds exported global `"__g_{gid}"` with NaN-boxed `val`.
    fn set_user_global(&mut self, gid: usize, val: u64);
    /// Invokes exported `"entry_{code}"` with NaN-boxed `args`, returning `None` on trap.
    fn call_entry(&mut self, code: usize, args: &[u64]) -> Option<u64>;
    /// Reads exported global `"__unwind_loop"`.
    fn unwind_loop(&mut self) -> i32;
}

/// Thread-safe handle to an instantiated native pure-region WebAssembly module.
pub trait RegionModuleHandle: fmt::Debug + Send + Sync {
    /// Acquires exclusive execution access and invokes `f`.
    ///
    /// Returns `false` if exclusive access could not be acquired without invoking `f`.
    fn with_execution(&self, f: &mut dyn FnMut(&mut dyn RegionExecution)) -> bool;
}

/// Export metadata required by a [`RegionBackend`] when instantiating a pure region module.
#[derive(Debug, Clone)]
pub struct RegionInstantiateSpec {
    /// Global indices exported as `"__g_{gid}"`.
    pub referenced_globals: Vec<usize>,
    /// Exported entry pairs `(code, param_count)` named `"entry_{code}"`.
    pub entries: Vec<(usize, usize)>,
}

/// Pluggable WebAssembly instantiation engine for native loops and pure regions.
pub trait RegionBackend: fmt::Debug + Send + Sync {
    /// Compiles and instantiates a native integer loop Wasm module exporting `"run"`.
    fn instantiate_loop(&self, wasm_bytes: &[u8]) -> Result<Box<dyn LoopInstance>, String>;

    /// Compiles and instantiates a native pure-region Wasm module importing `"flick_vm"`.
    fn instantiate_region(
        &self,
        wasm_bytes: &[u8],
        spec: &RegionInstantiateSpec,
        tables: Arc<RegionTables>,
    ) -> Result<Box<dyn RegionModuleHandle>, String>;

    /// Returns `true` when this backend should defer Wasm encoding/instantiation
    /// behind a compile-cost threshold (used by browser WebAssembly engines).
    fn prefers_lazy_instantiation(&self) -> bool {
        false
    }

    /// Whether regions can also be compiled over the VM heap, which takes the
    /// built-in Wasmtime engine.
    fn runs_over_heap(&self) -> bool {
        false
    }
}

static REGISTERED_BACKEND: OnceLock<Arc<dyn RegionBackend>> = OnceLock::new();

/// Registers the process-wide [`RegionBackend`] used to instantiate native
/// loops and pure regions (returns `true` if installed, `false` if already set).
pub fn register_region_backend(backend: Arc<dyn RegionBackend>) -> bool {
    REGISTERED_BACKEND.set(backend).is_ok()
}

/// Returns the active [`RegionBackend`], falling back to the built-in Wasmtime
/// backend on native targets when `native-regions` is enabled.
#[must_use]
#[cfg_attr(
    all(feature = "native-regions", not(target_arch = "wasm32")),
    expect(
        clippy::unnecessary_wraps,
        reason = "returns None when native-regions is disabled and no custom backend is registered"
    )
)]
pub(crate) fn active_region_backend() -> Option<Arc<dyn RegionBackend>> {
    if let Some(backend) = REGISTERED_BACKEND.get() {
        return Some(Arc::clone(backend));
    }
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    {
        Some(super::wasmtime_backend::wasmtime_backend())
    }
    #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
    {
        None
    }
}

/// Dispatches the `"flick_vm"::"prim_binary"` host import against `host`.
pub fn dispatch_prim_binary(host: &mut dyn ArenaHost, op_idx: i32, left: u64, right: u64) -> u64 {
    handle_prim_binary(host, op_idx, left, right)
}

/// Dispatches the `"flick_vm"::"prim_intrinsic"` host import against `host`.
pub fn dispatch_prim_intrinsic(host: &mut dyn ArenaHost, kind_idx: i32, arg_count: i32) -> u64 {
    handle_prim_intrinsic(host, kind_idx, arg_count)
}

/// Dispatches the `"flick_vm"::"prim_match"` host import against `host`.
pub fn dispatch_prim_match(
    host: &mut dyn ArenaHost,
    pat_idx: i32,
    object: u64,
    flag_only: i32,
) -> u64 {
    handle_prim_match(host, pat_idx, object, flag_only)
}

/// Dispatches the `"flick_vm"::"prim_record_update"` host import against `host`.
pub fn dispatch_prim_record_update(
    host: &mut dyn ArenaHost,
    update_idx: i32,
    object: u64,
    count: i32,
) -> u64 {
    handle_prim_record_update(host, update_idx, object, count)
}
