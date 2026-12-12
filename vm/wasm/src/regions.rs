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
    use std::collections::BTreeMap;
    use std::sync::{Arc, Mutex, OnceLock};

    use crate::regions_js::{
        active_handle_count, loop_drop, loop_instantiate, loop_run, region_alloc,
        region_call_entry, region_drop, region_get_bailout, region_get_fuel,
        region_get_unwind_loop, region_instantiate, region_read_bytes_into, region_read_u32,
        region_read_u64, region_reset_state, region_set_bailout, region_set_fuel,
        region_set_user_global, region_write_bytes, region_write_u32, region_write_u64,
        register_region_bridge,
    };
    use flick_vm::engine::native::backend::{
        ArenaHost, LoopCallResult, LoopInstance, RegionBackend, RegionExecution, RegionHostData,
        RegionInstantiateSpec, RegionModuleHandle, RegionTables, dispatch_prim_binary,
        dispatch_prim_intrinsic, dispatch_prim_match, dispatch_prim_record_update,
        register_region_backend,
    };
    use flick_vm::engine::native::{MAX_INPUTS, RegionBailoutKind};
    use wasm_bindgen::prelude::*;

    // Standalone table for active region host state during re-entrant
    // `"flick_vm"::"prim_*"` callbacks so callbacks never borrow `VmSession`
    // or `ReplVmSession` and never hold a `RefCell` borrow across JS calls.
    thread_local! {
        static ACTIVE_REGION_HOSTS: RefCell<BTreeMap<u32, RegionHostData>> =
            const { RefCell::new(BTreeMap::new()) };
    }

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

    struct BrowserCallbackArena<'a> {
        id: u32,
        data: &'a mut RegionHostData,
    }

    impl ArenaHost for BrowserCallbackArena<'_> {
        fn read_u32(&self, off: u32) -> Option<u32> {
            region_read_u32(self.id, off)
        }

        fn read_u64(&self, off: u32) -> Option<u64> {
            region_read_u64(self.id, off)
        }

        fn read_bytes_into(&self, off: u32, dst: &mut [u8]) -> bool {
            region_read_bytes_into(self.id, off, dst)
        }

        fn write_u32(&mut self, off: u32, val: u32) {
            region_write_u32(self.id, off, val);
        }

        fn write_u64(&mut self, off: u32, val: u64) {
            region_write_u64(self.id, off, val);
        }

        fn write_bytes(&mut self, off: u32, bytes: &[u8]) {
            region_write_bytes(self.id, off, bytes);
        }

        #[allow(clippy::cast_sign_loss)]
        fn alloc(&mut self, size: i32) -> Result<u32, RegionBailoutKind> {
            let ptr = region_alloc(self.id, size).ok_or(RegionBailoutKind::Trap)?;
            if ptr <= 0 {
                return Err(RegionBailoutKind::ArenaLimit);
            }
            Ok(ptr as u32)
        }

        fn bailout_code(&mut self) -> i32 {
            region_get_bailout(self.id)
        }

        fn set_bailout(&mut self, code: i32) {
            region_set_bailout(self.id, code);
        }

        fn fuel(&mut self) -> i64 {
            region_get_fuel(self.id)
        }

        fn set_fuel(&mut self, val: i64) {
            region_set_fuel(self.id, val);
        }

        fn host_data(&self) -> &RegionHostData {
            self.data
        }

        fn host_data_mut(&mut self) -> &mut RegionHostData {
            self.data
        }
    }

    struct RestoreGuard {
        id: u32,
        data: Option<RegionHostData>,
    }

    impl Drop for RestoreGuard {
        fn drop(&mut self) {
            if let Some(data) = self.data.take() {
                ACTIVE_REGION_HOSTS.with(|cell| {
                    cell.borrow_mut().insert(self.id, data);
                });
            }
        }
    }

    /// Conservative Wasm call-frame ceiling on browser/Node V8 stacks so deep
    /// non-tail or mutual recursion bails out cleanly through `GL_STACK_BUDGET`
    /// to the Engine before hitting a JS `RangeError` stack overflow.
    const MAX_BROWSER_STACK_BUDGET: i32 = 512;

    struct EntryHostGuard<'a> {
        id: u32,
        slot: &'a mut Option<RegionHostData>,
        tables: Arc<RegionTables>,
    }

    impl Drop for EntryHostGuard<'_> {
        fn drop(&mut self) {
            // If a JS exception (e.g. V8 stack overflow) unwound past
            // `dispatch_region_prim`, `RestoreGuard::drop` did not run on
            // wasm32; reconstruct fresh transient host state from `tables`
            // so subsequent bailout inspection and calls never panic.
            let data = ACTIVE_REGION_HOSTS
                .with(|cell| cell.borrow_mut().remove(&self.id))
                .unwrap_or_else(|| RegionHostData::new(Arc::clone(&self.tables)));
            *self.slot = Some(data);
        }
    }

    /// Internal host-import dispatch handle registered once with the inline JS
    /// bridge so `"flick_vm"::"prim_*"` callbacks invoke a direct Wasm export
    /// without relying on `wasm-bindgen` closure table entries across `wasm-opt`.
    #[doc(hidden)]
    #[wasm_bindgen]
    pub struct RegionPrimBridge {
        _private: (),
    }

    #[wasm_bindgen]
    impl RegionPrimBridge {
        #[allow(clippy::unused_self)]
        pub fn dispatch(&self, id: u32, kind: u32, idx: i32, a: i64, b: i64, c: i32) -> i64 {
            dispatch_region_prim(id, kind, idx, a, b, c)
        }
    }

    #[allow(clippy::cast_possible_wrap, clippy::cast_sign_loss)]
    fn dispatch_region_prim(id: u32, kind: u32, idx: i32, a: i64, b: i64, c: i32) -> i64 {
        let Some(data) = ACTIVE_REGION_HOSTS.with(|cell| cell.borrow_mut().remove(&id)) else {
            return 0;
        };
        let mut guard = RestoreGuard {
            id,
            data: Some(data),
        };
        let Some(host_data) = guard.data.as_mut() else {
            return 0;
        };
        let mut arena = BrowserCallbackArena {
            id,
            data: host_data,
        };
        match kind {
            0 => dispatch_prim_binary(&mut arena, idx, a as u64, b as u64) as i64,
            1 => dispatch_prim_intrinsic(&mut arena, idx, c) as i64,
            2 => dispatch_prim_match(&mut arena, idx, a as u64, c) as i64,
            3 => dispatch_prim_record_update(&mut arena, idx, a as u64, c) as i64,
            _ => 0,
        }
    }

    struct BrowserRegionExec<'a> {
        id: u32,
        tables: Arc<RegionTables>,
        data: &'a mut Option<RegionHostData>,
    }

    impl ArenaHost for BrowserRegionExec<'_> {
        fn read_u32(&self, off: u32) -> Option<u32> {
            region_read_u32(self.id, off)
        }

        fn read_u64(&self, off: u32) -> Option<u64> {
            region_read_u64(self.id, off)
        }

        fn read_bytes_into(&self, off: u32, dst: &mut [u8]) -> bool {
            region_read_bytes_into(self.id, off, dst)
        }

        fn write_u32(&mut self, off: u32, val: u32) {
            region_write_u32(self.id, off, val);
        }

        fn write_u64(&mut self, off: u32, val: u64) {
            region_write_u64(self.id, off, val);
        }

        fn write_bytes(&mut self, off: u32, bytes: &[u8]) {
            region_write_bytes(self.id, off, bytes);
        }

        #[allow(clippy::cast_sign_loss)]
        fn alloc(&mut self, size: i32) -> Result<u32, RegionBailoutKind> {
            let ptr = region_alloc(self.id, size).ok_or(RegionBailoutKind::Trap)?;
            if ptr <= 0 {
                return Err(RegionBailoutKind::ArenaLimit);
            }
            Ok(ptr as u32)
        }

        fn bailout_code(&mut self) -> i32 {
            region_get_bailout(self.id)
        }

        fn set_bailout(&mut self, code: i32) {
            region_set_bailout(self.id, code);
        }

        fn fuel(&mut self) -> i64 {
            region_get_fuel(self.id)
        }

        fn set_fuel(&mut self, val: i64) {
            region_set_fuel(self.id, val);
        }

        fn host_data(&self) -> &RegionHostData {
            self.data.as_ref().expect("region host data present")
        }

        fn host_data_mut(&mut self) -> &mut RegionHostData {
            self.data.as_mut().expect("region host data present")
        }
    }

    impl RegionExecution for BrowserRegionExec<'_> {
        fn reset_state(&mut self, fuel: i64, hook_flags: i32, stack_budget: i32) -> bool {
            let effective_stack = stack_budget.clamp(0, MAX_BROWSER_STACK_BUDGET);
            region_reset_state(self.id, fuel, hook_flags, effective_stack)
        }

        #[allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]
        fn set_user_global(&mut self, gid: usize, val: u64) {
            region_set_user_global(self.id, gid as u32, val as i64);
        }

        #[allow(
            clippy::cast_possible_truncation,
            clippy::cast_possible_wrap,
            clippy::cast_sign_loss
        )]
        fn call_entry(&mut self, code: usize, args: &[u64]) -> Option<u64> {
            let host_data = self.data.take()?;
            ACTIVE_REGION_HOSTS.with(|cell| {
                cell.borrow_mut().insert(self.id, host_data);
            });
            let _guard = EntryHostGuard {
                id: self.id,
                slot: self.data,
                tables: Arc::clone(&self.tables),
            };
            let mut inline = [0_i64; 8];
            let mut overflow = Vec::new();
            let slice: &[i64] = if args.len() <= inline.len() {
                for (dst, &src) in inline.iter_mut().zip(args) {
                    *dst = src as i64;
                }
                &inline[..args.len()]
            } else {
                overflow.extend(args.iter().map(|&v| v as i64));
                &overflow
            };
            region_call_entry(self.id, code as u32, slice).map(|v| v as u64)
        }

        fn unwind_loop(&mut self) -> i32 {
            region_get_unwind_loop(self.id)
        }
    }

    #[derive(Debug)]
    struct BrowserRegionHandle {
        id: u32,
        tables: Arc<RegionTables>,
        host_data: Mutex<Option<RegionHostData>>,
    }

    impl Drop for BrowserRegionHandle {
        fn drop(&mut self) {
            region_drop(self.id);
        }
    }

    impl RegionModuleHandle for BrowserRegionHandle {
        fn with_execution(&self, f: &mut dyn FnMut(&mut dyn RegionExecution)) -> bool {
            let Ok(mut guard) = self.host_data.lock() else {
                return false;
            };
            if guard.is_none() {
                *guard = Some(RegionHostData::new(Arc::clone(&self.tables)));
            }
            let mut exec = BrowserRegionExec {
                id: self.id,
                tables: Arc::clone(&self.tables),
                data: &mut guard,
            };
            f(&mut exec);
            true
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

        fn instantiate_region(
            &self,
            wasm_bytes: &[u8],
            spec: &RegionInstantiateSpec,
            tables: Arc<RegionTables>,
        ) -> Result<Box<dyn RegionModuleHandle>, String> {
            let global_ids: Vec<u32> = spec
                .referenced_globals
                .iter()
                .filter_map(|&gid| u32::try_from(gid).ok())
                .collect();
            let entry_codes: Vec<u32> = spec
                .entries
                .iter()
                .filter_map(|&(code, _)| u32::try_from(code).ok())
                .collect();
            let id = region_instantiate(wasm_bytes, &global_ids, &entry_codes);
            if id == 0 {
                return Err("browser WebAssembly region instantiation failed".to_owned());
            }
            Ok(Box::new(BrowserRegionHandle {
                id,
                tables: Arc::clone(&tables),
                host_data: Mutex::new(Some(RegionHostData::new(tables))),
            }))
        }

        fn prefers_lazy_instantiation(&self) -> bool {
            true
        }
    }

    pub(crate) fn ensure_browser_region_backend() {
        static INSTALLED: OnceLock<()> = OnceLock::new();
        INSTALLED.get_or_init(|| {
            register_region_bridge(RegionPrimBridge { _private: () });
            let _ = register_region_backend(Arc::new(BrowserRegionBackend));
        });
    }

    #[must_use]
    pub(crate) fn active_browser_region_handles() -> u32 {
        active_handle_count()
    }
}

#[cfg(target_arch = "wasm32")]
pub(crate) use wasm_impl::{
    RegionPrimBridge, active_browser_region_handles, ensure_browser_region_backend,
};

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn ensure_browser_region_backend() {}

#[cfg(not(target_arch = "wasm32"))]
#[must_use]
pub(crate) const fn active_browser_region_handles() -> u32 {
    0
}
