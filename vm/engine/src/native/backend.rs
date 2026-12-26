//! The engines that run the WebAssembly modules of native code.
//!
//! Native targets have the built-in one on Wasmtime with the `native-regions`
//! feature. A `wasm32` host, such as `flick-vm-wasm`, registers its own with
//! [`register_region_backend`], and runs the same code.

#![cfg(feature = "wasm-region-emit")]

use std::fmt;
use std::sync::{Arc, OnceLock};

pub use flick_vm_core::flat::{FlatHeap, FlatVal};

use super::MAX_INPUTS;
use super::plan_descriptor::{ValidatedLoopPlan, ValidatedRegionPlan};
pub use super::region::heap::host::RegionHost;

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

/// The regions of one program as a WebAssembly module, whose memory is that of a
/// VM heap.
#[derive(Debug)]
pub struct RegionImage {
    pub wasm: Arc<Vec<u8>>,
    /// The code and the count of parameters of each entry `"entry_{code}"`.
    pub entries: Vec<(usize, usize)>,
    /// The indices of the VM globals `"__g_{index}"`.
    pub globals: Vec<usize>,
    /// What the module imports from `"flick_vm"`.
    pub host: RegionHost,
}

/// Compiled regions.
pub trait RegionModule: fmt::Debug + Send + Sync {
    /// An instance over `heap`. `None` when this heap cannot have one.
    fn instantiate(&self, heap: &mut FlatHeap) -> Option<Box<dyn RegionInstance>>;
}

/// Regions over one heap, which keeps them between calls.
pub trait RegionInstance: Send {
    /// Whether the code can still reach the objects of `heap`.
    fn is_over(&self, heap: &FlatHeap) -> bool;
    /// Lends `heap` to the code while `body` calls it. `false`, without running
    /// `body`, when the instance is not over `heap`.
    fn enter(
        &mut self,
        heap: &mut FlatHeap,
        body: &mut dyn FnMut(&mut dyn RegionExecution),
    ) -> bool;
}

/// What a call starts with, in the order `"__reset_state"` takes it.
#[derive(Debug, Clone, Copy)]
pub struct RegionStart {
    pub execution: i32,
    /// The address of the state of native code in the heap, or 0.
    pub state: i32,
    pub fuel: i64,
    pub hook_flags: i32,
    pub stack_budget: i32,
}

/// How a call that did not trap ended.
#[derive(Debug, Clone, Copy)]
pub struct RegionEnd {
    /// `"__bailout_code"`.
    pub bailout: i32,
    /// `"__unwind_loop"`.
    pub unwind_loop: i32,
    /// `"__fuel"`.
    pub fuel: i64,
    /// `"__evaluated"`.
    pub evaluated: i32,
}

/// Calls region code. Globals and entries go by their places in the image.
pub trait RegionExecution {
    /// Prepares one call. `false` on a trap.
    fn reset(&mut self, start: RegionStart) -> bool;
    fn set_global(&mut self, at: usize, value: u64);
    fn global(&mut self, at: usize) -> u64;
    /// The bits of the result, or `None` on a trap.
    fn call(&mut self, entry: usize, args: &[FlatVal]) -> Option<u64>;
    fn end(&mut self) -> RegionEnd;
}

/// Runs the compiled loops and regions of the VM Engine.
///
/// Compilation selection happens *before* target byte emission via
/// [`Self::compile_loop_plan`] and [`Self::compile_region_plan`] (`#2539`);
/// their default implementations invoke the lazy Wasm emitter and forward to
/// [`Self::instantiate_loop`] / [`Self::compile_regions`].
pub trait RegionBackend: fmt::Debug + Send + Sync {
    /// Compiles a validated integer loop plan before any Wasm bytes are emitted.
    fn compile_loop_plan(
        &self,
        plan: &ValidatedLoopPlan<'_>,
    ) -> Result<Box<dyn LoopInstance>, String> {
        let wasm = (plan.emit_wasm)()?;
        self.instantiate_loop(&wasm)
    }

    /// Compiles validated pure regions before any Wasm bytes are emitted.
    fn compile_region_plan(
        &self,
        plan: &ValidatedRegionPlan<'_>,
    ) -> Result<Box<dyn RegionModule>, String> {
        let image = (plan.emit_wasm)()?;
        self.compile_regions(image)
    }

    /// Compiles and instantiates a native integer loop Wasm module exporting `"run"`.
    fn instantiate_loop(&self, wasm_bytes: &[u8]) -> Result<Box<dyn LoopInstance>, String>;

    /// Compiles the regions of a program.
    fn compile_regions(&self, image: RegionImage) -> Result<Box<dyn RegionModule>, String>;

    /// Returns `true` when this backend should defer Wasm encoding/instantiation
    /// behind a compile-cost threshold (used by browser WebAssembly engines).
    fn prefers_lazy_instantiation(&self) -> bool {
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
