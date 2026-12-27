//! Browser WebAssembly engine [`flick_vm::engine::native::backend::RegionBackend`] bridge.
//!
//! Instantiates `flick-vm`'s emitted core WebAssembly loop and pure-region
//! modules synchronously via `new WebAssembly.Module(bytes)` +
//! `new WebAssembly.Instance(mod, imports)` with zero `js-sys` / `web-sys`
//! dependencies. All live module handles live in JS `Map`s keyed by `u32` IDs
//! and are freed deterministically from Rust `Drop` impls on hot swap, module
//! unload, session reset, or shutdown.

#[cfg(target_arch = "wasm32")]
mod wasm_impl {
    use std::cell::RefCell;
    use std::mem;
    use std::sync::{Arc, OnceLock};

    use flick_vm::engine::native::MAX_INPUTS;
    use flick_vm::engine::native::backend::{
        FlatHeap, FlatVal, LoopCallResult, LoopInstance, RegionBackend, RegionEnd, RegionExecution,
        RegionHost, RegionImage, RegionInstance, RegionModule, RegionStart,
        register_region_backend,
    };
    use wasm_bindgen::prelude::*;
    use wasm_bindgen::{exports, memory};

    use crate::regions_js::{
        active_handle_count, loop_drop, loop_instantiate, loop_run, region_call, region_drop,
        region_end, region_global, region_instantiate, region_reset, region_set_base,
        region_set_global,
    };

    #[derive(Debug)]
    struct BrowserLoopInstance {
        id: u32,
    }

    impl Drop for BrowserLoopInstance {
        fn drop(&mut self) {
            loop_drop(self.id);
        }
    }

    impl LoopInstance for BrowserLoopInstance {
        fn run(&self, values: [i32; MAX_INPUTS], budget: i64, force_trap: bool) -> LoopCallResult {
            let [v0, v1, v2, v3, v4, v5, v6, v7] = values;
            let mut out = [0_i32; MAX_INPUTS + 1];
            let Some(remaining) = loop_run(
                self.id, v0, v1, v2, v3, v4, v5, v6, v7, budget, force_trap, &mut out,
            ) else {
                return LoopCallResult::Trap;
            };
            LoopCallResult::Completed {
                status: out[0],
                values: [
                    out[1], out[2], out[3], out[4], out[5], out[6], out[7], out[8],
                ],
                remaining,
            }
        }
    }

    /// Conservative Wasm call-frame ceiling on browser/Node V8 stacks so deep
    /// non-tail or mutual recursion bails out cleanly through `GL_STACK_BUDGET`
    /// to the Engine before hitting a JS `RangeError` stack overflow.
    const MAX_BROWSER_STACK_BUDGET: i32 = 512;

    /// The region that runs. Its code reads and writes the heap here, in the
    /// memory of the VM.
    struct Running {
        id: u32,
        host: Arc<RegionHost>,
        heap: FlatHeap,
    }

    thread_local! {
        static RUNNING: RefCell<Option<Running>> = const { RefCell::new(None) };
    }

    /// Runs what a region imports. That can move the heap, so the region gets
    /// its new address.
    fn import<R>(run: impl FnOnce(&RegionHost, &mut FlatHeap) -> R) -> R {
        RUNNING.with_borrow_mut(|running| {
            let Running { id, host, heap } = running.as_mut().expect("a region runs");
            let before = heap.base_address();
            let result = run(host, heap);
            if heap.base_address() != before {
                set_base(*id, heap);
            }
            result
        })
    }

    /// `false` when the heap has no fixed place for native code.
    fn set_base(id: u32, heap: &FlatHeap) -> bool {
        let Some(base) = heap.base_address() else {
            return false;
        };
        region_set_base(id, u32::try_from(base).expect("a 32-bit memory"));
        true
    }

    // Region modules import these exports by their names, so they are not for JS.
    #[wasm_bindgen(skip_typescript)]
    #[must_use]
    pub fn region_field_slot(shape: i32, field: i32) -> i32 {
        RegionHost::field_slot(shape, field)
    }

    #[wasm_bindgen(skip_typescript)]
    #[must_use]
    pub fn region_closure_code(code: i32) -> i32 {
        import(|host, _| host.closure_code(code))
    }

    #[wasm_bindgen(skip_typescript)]
    #[must_use]
    pub fn region_method(shape: i32, field: i32) -> i32 {
        import(|host, _| host.method(shape, field))
    }

    #[wasm_bindgen(skip_typescript)]
    #[must_use]
    pub fn region_grow(cap: i32) -> i32 {
        import(|_, heap| RegionHost::grow(heap, cap))
    }

    #[wasm_bindgen(skip_typescript)]
    #[must_use]
    pub fn region_log_full(_next: i32) -> i32 {
        import(|_, heap| RegionHost::log_full(heap))
    }

    #[wasm_bindgen(skip_typescript)]
    #[must_use]
    pub fn region_text(op: i32, a: i64, b: i64) -> i32 {
        import(|host, heap| host.text(heap, op, a, b))
    }

    #[wasm_bindgen(skip_typescript)]
    #[must_use]
    pub fn region_number(op: i32, a: i64, b: i64) -> i64 {
        import(|host, heap| host.number(heap, op, a, b))
    }

    #[wasm_bindgen(skip_typescript)]
    #[must_use]
    pub fn region_keep(place: i32, a: i64, b: i64) -> i64 {
        import(|_, heap| RegionHost::keep(heap, place, a, b))
    }

    /// The regions of a program. One instance serves every heap: each call sets
    /// where its heap is.
    #[derive(Debug)]
    struct BrowserRegions {
        id: u32,
        host: Arc<RegionHost>,
    }

    impl Drop for BrowserRegions {
        fn drop(&mut self) {
            region_drop(self.id);
        }
    }

    impl RegionModule for BrowserRegions {
        fn instantiate(&self, heap: &mut FlatHeap) -> Option<Box<dyn RegionInstance>> {
            heap.pin_words().then(|| {
                let host = Arc::clone(&self.host);
                Box::new(BrowserInstance { id: self.id, host }) as Box<dyn RegionInstance>
            })
        }
    }

    struct BrowserInstance {
        id: u32,
        host: Arc<RegionHost>,
    }

    impl RegionInstance for BrowserInstance {
        fn is_over(&self, heap: &FlatHeap) -> bool {
            heap.base_address().is_some()
        }

        fn enter(
            &mut self,
            heap: &mut FlatHeap,
            body: &mut dyn FnMut(&mut dyn RegionExecution),
        ) -> bool {
            if !set_base(self.id, heap) {
                return false;
            }
            RUNNING.set(Some(Running {
                id: self.id,
                host: Arc::clone(&self.host),
                heap: mem::take(heap),
            }));
            body(&mut Entered(self.id));
            // This panics if an import did not return: a JS exception went
            // through it, and what it left of the heap is unknown.
            *heap = RUNNING.take().expect("the region that ran").heap;
            true
        }
    }

    struct Entered(u32);

    impl RegionExecution for Entered {
        fn reset(&mut self, start: RegionStart) -> bool {
            region_reset(
                self.0,
                start.execution,
                start.state,
                start.fuel,
                start.hook_flags,
                start.stack_budget.clamp(0, MAX_BROWSER_STACK_BUDGET),
            );
            true
        }

        fn set_global(&mut self, at: usize, value: u64) {
            region_set_global(self.0, at, value);
        }

        fn global(&mut self, at: usize) -> u64 {
            region_global(self.0, at)
        }

        fn call(&mut self, entry: usize, args: &[FlatVal]) -> Option<u64> {
            let mut inline = [0; 8];
            if let Some(values) = inline.get_mut(..args.len()) {
                for (value, arg) in values.iter_mut().zip(args) {
                    *value = arg.raw();
                }
                return region_call(self.0, entry, values);
            }
            let values: Vec<_> = args.iter().map(|arg| arg.raw()).collect();
            region_call(self.0, entry, &values)
        }

        fn end(&mut self) -> RegionEnd {
            let mut out = [0; 3];
            let fuel = region_end(self.0, &mut out);
            let [bailout, unwind_loop, notes] = out;
            RegionEnd {
                bailout,
                unwind_loop,
                fuel,
                notes,
            }
        }
    }

    #[derive(Debug)]
    struct BrowserRegionBackend;

    impl RegionBackend for BrowserRegionBackend {
        fn instantiate_loop(&self, wasm_bytes: &[u8]) -> Result<Box<dyn LoopInstance>, String> {
            let id = loop_instantiate(wasm_bytes);
            if id == 0 {
                return Err("browser WebAssembly loop instantiation failed".to_owned());
            }
            Ok(Box::new(BrowserLoopInstance { id }))
        }

        fn compile_regions(&self, image: RegionImage) -> Result<Box<dyn RegionModule>, String> {
            let index = |at: usize| u32::try_from(at).expect("indices fit u32");
            let globals: Vec<_> = image.globals.iter().map(|&at| index(at)).collect();
            let entries: Vec<_> = image.entries.iter().map(|&(code, _)| index(code)).collect();
            let id = region_instantiate(&image.wasm, memory(), exports(), &globals, &entries);
            if id == 0 {
                return Err("browser WebAssembly region instantiation failed".to_owned());
            }
            let host = Arc::new(image.host);
            Ok(Box::new(BrowserRegions { id, host }))
        }

        fn prefers_lazy_instantiation(&self) -> bool {
            true
        }
    }

    pub(crate) fn ensure_browser_region_backend() {
        static INSTALLED: OnceLock<()> = OnceLock::new();
        INSTALLED.get_or_init(|| {
            let _ = register_region_backend(Arc::new(BrowserRegionBackend));
        });
    }

    #[must_use]
    pub(crate) fn active_browser_region_handles() -> u32 {
        active_handle_count()
    }
}

#[cfg(target_arch = "wasm32")]
pub(crate) use wasm_impl::{active_browser_region_handles, ensure_browser_region_backend};

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn ensure_browser_region_backend() {}

#[cfg(not(target_arch = "wasm32"))]
#[must_use]
pub(crate) const fn active_browser_region_handles() -> u32 {
    0
}
