//! Built-in `wasmtime` + Cranelift [`RegionBackend`] for native targets
//! (`all(feature = "native-regions", not(target_arch = "wasm32"))`).

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
#![allow(
    clippy::cast_possible_wrap,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss
)]

use std::collections::BTreeMap;
use std::fmt;
use std::sync::{Arc, Mutex, OnceLock};

use wasmtime::{
    Caller, Config, Engine, Func, Global, Instance, Linker, Memory, Module, OptLevel, Store,
    Strategy, TypedFunc, Val,
};

use super::MAX_INPUTS;
use super::backend::{
    ArenaHost, LoopCallResult, LoopInstance, RegionBackend, RegionExecution, RegionHostData,
    RegionInstantiateSpec, RegionModuleHandle, RegionTables, dispatch_prim_binary,
    dispatch_prim_intrinsic, dispatch_prim_match, dispatch_prim_record_update,
};
use super::hooks::RegionBailoutKind;

type LoopParams = (i32, i32, i32, i32, i32, i32, i32, i32, i64, i32);
type LoopResults = (i32, i32, i32, i32, i32, i32, i32, i32, i32, i64);

#[derive(Debug)]
struct WasmtimeBackend;

pub(crate) fn wasmtime_backend() -> Arc<dyn RegionBackend> {
    static INSTANCE: OnceLock<Arc<dyn RegionBackend>> = OnceLock::new();
    Arc::clone(INSTANCE.get_or_init(|| Arc::new(WasmtimeBackend)))
}

fn shared_loop_engine() -> Result<&'static Engine, String> {
    static ENGINE: OnceLock<Result<Engine, String>> = OnceLock::new();
    let result = ENGINE.get_or_init(|| {
        let mut config = Config::new();
        config
            .strategy(Strategy::Cranelift)
            .cranelift_opt_level(OptLevel::Speed)
            .wasm_multi_value(true);
        Engine::new(&config).map_err(|err| err.to_string())
    });
    result.as_ref().map_err(Clone::clone)
}

fn shared_region_engine() -> Result<&'static Engine, String> {
    static ENGINE: OnceLock<Result<Engine, String>> = OnceLock::new();
    let res = ENGINE.get_or_init(|| {
        let mut config = Config::new();
        config
            .strategy(Strategy::Cranelift)
            .cranelift_opt_level(OptLevel::Speed)
            .wasm_multi_value(true)
            .wasm_tail_call(true);
        Engine::new(&config).map_err(|err| err.to_string())
    });
    res.as_ref().map_err(Clone::clone)
}

struct WasmtimeLoopInstance {
    store: Mutex<Store<()>>,
    entry: TypedFunc<LoopParams, LoopResults>,
}

impl fmt::Debug for WasmtimeLoopInstance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WasmtimeLoopInstance")
            .finish_non_exhaustive()
    }
}

impl LoopInstance for WasmtimeLoopInstance {
    fn run(&self, values: [i32; MAX_INPUTS], budget: i64, force_trap: bool) -> LoopCallResult {
        let Ok(mut store) = self.store.lock() else {
            return LoopCallResult::Trap;
        };
        let [a, b, c, d, e, f, g, h] = values;
        let trap_flag = i32::from(force_trap);
        let Ok((status, a, b, c, d, e, f, g, h, remaining)) = self
            .entry
            .call(&mut *store, (a, b, c, d, e, f, g, h, budget, trap_flag))
        else {
            return LoopCallResult::Trap;
        };
        LoopCallResult::Completed {
            status,
            values: [a, b, c, d, e, f, g, h],
            remaining,
        }
    }
}

struct WasmtimeHostState {
    data: RegionHostData,
    mem: Option<Memory>,
    alloc_fn: Option<TypedFunc<i32, i32>>,
    g_bailout: Option<Global>,
    g_fuel: Option<Global>,
}

struct WasmtimeCallerArena<'a, 'b> {
    caller: &'a mut Caller<'b, WasmtimeHostState>,
    mem: Memory,
    alloc_fn: TypedFunc<i32, i32>,
    g_bailout: Global,
    g_fuel: Global,
}

impl<'a, 'b> WasmtimeCallerArena<'a, 'b> {
    fn new(caller: &'a mut Caller<'b, WasmtimeHostState>) -> Option<Self> {
        let d = caller.data();
        let mem = d.mem?;
        let alloc_fn = d.alloc_fn.clone()?;
        let g_bailout = d.g_bailout?;
        let g_fuel = d.g_fuel?;
        Some(Self {
            caller,
            mem,
            alloc_fn,
            g_bailout,
            g_fuel,
        })
    }
}

impl ArenaHost for WasmtimeCallerArena<'_, '_> {
    fn read_u32(&self, off: u32) -> Option<u32> {
        let s = off as usize;
        let bytes: [u8; 4] = self
            .mem
            .data(&*self.caller)
            .get(s..s + 4)?
            .try_into()
            .ok()?;
        Some(u32::from_le_bytes(bytes))
    }

    fn read_u64(&self, off: u32) -> Option<u64> {
        let s = off as usize;
        let bytes: [u8; 8] = self
            .mem
            .data(&*self.caller)
            .get(s..s + 8)?
            .try_into()
            .ok()?;
        Some(u64::from_le_bytes(bytes))
    }

    fn read_bytes_into(&self, off: u32, dst: &mut [u8]) -> bool {
        let s = off as usize;
        let Some(src) = self.mem.data(&*self.caller).get(s..s + dst.len()) else {
            return false;
        };
        dst.copy_from_slice(src);
        true
    }

    fn write_u32(&mut self, off: u32, val: u32) {
        let s = off as usize;
        self.mem.data_mut(&mut *self.caller)[s..s + 4].copy_from_slice(&val.to_le_bytes());
    }

    fn write_u64(&mut self, off: u32, val: u64) {
        let s = off as usize;
        self.mem.data_mut(&mut *self.caller)[s..s + 8].copy_from_slice(&val.to_le_bytes());
    }

    fn write_bytes(&mut self, off: u32, bytes: &[u8]) {
        let s = off as usize;
        self.mem.data_mut(&mut *self.caller)[s..s + bytes.len()].copy_from_slice(bytes);
    }

    fn alloc(&mut self, size: i32) -> Result<u32, RegionBailoutKind> {
        let ptr = self
            .alloc_fn
            .call(&mut *self.caller, size)
            .map_err(|_| RegionBailoutKind::Trap)?;
        if ptr <= 0 {
            return Err(RegionBailoutKind::ArenaLimit);
        }
        Ok(ptr as u32)
    }

    fn bailout_code(&mut self) -> i32 {
        match self.g_bailout.get(&mut *self.caller) {
            Val::I32(c) => c,
            _ => 0,
        }
    }

    fn set_bailout(&mut self, code: i32) {
        let _ = self.g_bailout.set(&mut *self.caller, Val::I32(code));
    }

    fn fuel(&mut self) -> i64 {
        match self.g_fuel.get(&mut *self.caller) {
            Val::I64(f) => f,
            _ => 0,
        }
    }

    fn set_fuel(&mut self, val: i64) {
        let _ = self.g_fuel.set(&mut *self.caller, Val::I64(val));
    }

    fn host_data(&self) -> &RegionHostData {
        &self.caller.data().data
    }

    fn host_data_mut(&mut self) -> &mut RegionHostData {
        &mut self.caller.data_mut().data
    }
}

enum EntryCall {
    A0(TypedFunc<(), i64>),
    A1(TypedFunc<i64, i64>),
    A2(TypedFunc<(i64, i64), i64>),
    A3(TypedFunc<(i64, i64, i64), i64>),
    A4(TypedFunc<(i64, i64, i64, i64), i64>),
    Dyn(Func),
}

struct RegionStoreState {
    store: Store<WasmtimeHostState>,
    mem: Memory,
    alloc_fn: TypedFunc<i32, i32>,
    reset_fn: TypedFunc<(i32, i32, i64, i32, i32), ()>,
    g_bailout: Global,
    g_unwind_loop: Global,
    g_fuel: Global,
    user_global_by_id: BTreeMap<usize, Global>,
    entry_calls: BTreeMap<usize, EntryCall>,
    initial_arena_ptr: i32,
}

impl ArenaHost for RegionStoreState {
    fn read_u32(&self, off: u32) -> Option<u32> {
        let s = off as usize;
        let bytes: [u8; 4] = self.mem.data(&self.store).get(s..s + 4)?.try_into().ok()?;
        Some(u32::from_le_bytes(bytes))
    }

    fn read_u64(&self, off: u32) -> Option<u64> {
        let s = off as usize;
        let bytes: [u8; 8] = self.mem.data(&self.store).get(s..s + 8)?.try_into().ok()?;
        Some(u64::from_le_bytes(bytes))
    }

    fn read_bytes_into(&self, off: u32, dst: &mut [u8]) -> bool {
        let s = off as usize;
        let Some(src) = self.mem.data(&self.store).get(s..s + dst.len()) else {
            return false;
        };
        dst.copy_from_slice(src);
        true
    }

    fn write_u32(&mut self, off: u32, val: u32) {
        let s = off as usize;
        self.mem.data_mut(&mut self.store)[s..s + 4].copy_from_slice(&val.to_le_bytes());
    }

    fn write_u64(&mut self, off: u32, val: u64) {
        let s = off as usize;
        self.mem.data_mut(&mut self.store)[s..s + 8].copy_from_slice(&val.to_le_bytes());
    }

    fn write_bytes(&mut self, off: u32, bytes: &[u8]) {
        let s = off as usize;
        self.mem.data_mut(&mut self.store)[s..s + bytes.len()].copy_from_slice(bytes);
    }

    fn alloc(&mut self, size: i32) -> Result<u32, RegionBailoutKind> {
        let ptr = self
            .alloc_fn
            .call(&mut self.store, size)
            .map_err(|_| RegionBailoutKind::Trap)?;
        if ptr <= 0 {
            return Err(RegionBailoutKind::ArenaLimit);
        }
        Ok(ptr as u32)
    }

    fn bailout_code(&mut self) -> i32 {
        match self.g_bailout.get(&mut self.store) {
            Val::I32(c) => c,
            _ => 0,
        }
    }

    fn set_bailout(&mut self, code: i32) {
        let _ = self.g_bailout.set(&mut self.store, Val::I32(code));
    }

    fn fuel(&mut self) -> i64 {
        match self.g_fuel.get(&mut self.store) {
            Val::I64(f) => f,
            _ => 0,
        }
    }

    fn set_fuel(&mut self, val: i64) {
        let _ = self.g_fuel.set(&mut self.store, Val::I64(val));
    }

    fn host_data(&self) -> &RegionHostData {
        &self.store.data().data
    }

    fn host_data_mut(&mut self) -> &mut RegionHostData {
        &mut self.store.data_mut().data
    }
}

impl RegionExecution for RegionStoreState {
    fn reset_state(&mut self, fuel: i64, hook_flags: i32, stack_budget: i32) -> bool {
        let end = i32::try_from(self.mem.data_size(&self.store)).unwrap_or(i32::MAX);
        self.reset_fn
            .call(
                &mut self.store,
                (self.initial_arena_ptr, end, fuel, hook_flags, stack_budget),
            )
            .is_ok()
    }

    fn set_user_global(&mut self, gid: usize, val: u64) {
        if let Some(g) = self.user_global_by_id.get(&gid) {
            let _ = g.set(&mut self.store, Val::I64(val as i64));
        }
    }

    fn call_entry(&mut self, code: usize, args: &[u64]) -> Option<u64> {
        let call = self.entry_calls.get(&code)?;
        let ret = match call {
            EntryCall::A0(f) => f.call(&mut self.store, ()),
            EntryCall::A1(f) => f.call(&mut self.store, args[0] as i64),
            EntryCall::A2(f) => f.call(&mut self.store, (args[0] as i64, args[1] as i64)),
            EntryCall::A3(f) => f.call(
                &mut self.store,
                (args[0] as i64, args[1] as i64, args[2] as i64),
            ),
            EntryCall::A4(f) => f.call(
                &mut self.store,
                (
                    args[0] as i64,
                    args[1] as i64,
                    args[2] as i64,
                    args[3] as i64,
                ),
            ),
            EntryCall::Dyn(f) => {
                let dyn_args: Vec<Val> = args.iter().map(|&v| Val::I64(v as i64)).collect();
                let mut results = [Val::I64(0)];
                f.call(&mut self.store, &dyn_args, &mut results)
                    .map(|()| match results[0] {
                        Val::I64(v) => v,
                        _ => 0,
                    })
            }
        };
        ret.ok().map(|v| v as u64)
    }

    fn unwind_loop(&mut self) -> i32 {
        match self.g_unwind_loop.get(&mut self.store) {
            Val::I32(id) => id,
            _ => -1,
        }
    }
}

struct WasmtimeRegionHandle {
    store: Mutex<RegionStoreState>,
}

impl fmt::Debug for WasmtimeRegionHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WasmtimeRegionHandle")
            .finish_non_exhaustive()
    }
}

impl RegionModuleHandle for WasmtimeRegionHandle {
    fn with_execution(&self, f: &mut dyn FnMut(&mut dyn RegionExecution)) -> bool {
        let Ok(mut guard) = self.store.lock() else {
            return false;
        };
        f(&mut *guard);
        true
    }
}

impl RegionBackend for WasmtimeBackend {
    fn instantiate_loop(&self, wasm_bytes: &[u8]) -> Result<Box<dyn LoopInstance>, String> {
        let engine = shared_loop_engine()?;
        let module = Module::new(engine, wasm_bytes).map_err(|err| err.to_string())?;
        let mut store = Store::new(engine, ());
        let instance = Instance::new(&mut store, &module, &[]).map_err(|err| err.to_string())?;
        let entry = instance
            .get_typed_func::<LoopParams, LoopResults>(&mut store, "run")
            .map_err(|err| err.to_string())?;
        Ok(Box::new(WasmtimeLoopInstance {
            store: Mutex::new(store),
            entry,
        }))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "instantiates wasmtime module, links flick_vm imports, and caches export handles"
    )]
    fn instantiate_region(
        &self,
        wasm_bytes: &[u8],
        spec: &RegionInstantiateSpec,
        tables: Arc<RegionTables>,
    ) -> Result<Box<dyn RegionModuleHandle>, String> {
        let engine = shared_region_engine()?;
        let module = Module::new(engine, wasm_bytes).map_err(|err| err.to_string())?;
        let mut linker = Linker::new(engine);
        linker
            .func_wrap(
                "flick_vm",
                "prim_binary",
                |mut caller: Caller<'_, WasmtimeHostState>,
                 op_idx: i32,
                 left: i64,
                 right: i64|
                 -> i64 {
                    let Some(mut arena) = WasmtimeCallerArena::new(&mut caller) else {
                        return 0;
                    };
                    dispatch_prim_binary(&mut arena, op_idx, left as u64, right as u64) as i64
                },
            )
            .map_err(|err| err.to_string())?;
        linker
            .func_wrap(
                "flick_vm",
                "prim_intrinsic",
                |mut caller: Caller<'_, WasmtimeHostState>, kind_idx: i32, argc: i32| -> i64 {
                    let Some(mut arena) = WasmtimeCallerArena::new(&mut caller) else {
                        return 0;
                    };
                    dispatch_prim_intrinsic(&mut arena, kind_idx, argc) as i64
                },
            )
            .map_err(|err| err.to_string())?;
        linker
            .func_wrap(
                "flick_vm",
                "prim_match",
                |mut caller: Caller<'_, WasmtimeHostState>,
                 pat_idx: i32,
                 obj: i64,
                 flag_only: i32|
                 -> i64 {
                    let Some(mut arena) = WasmtimeCallerArena::new(&mut caller) else {
                        return 0;
                    };
                    dispatch_prim_match(&mut arena, pat_idx, obj as u64, flag_only) as i64
                },
            )
            .map_err(|err| err.to_string())?;
        linker
            .func_wrap(
                "flick_vm",
                "prim_record_update",
                |mut caller: Caller<'_, WasmtimeHostState>,
                 uid: i32,
                 obj: i64,
                 count: i32|
                 -> i64 {
                    let Some(mut arena) = WasmtimeCallerArena::new(&mut caller) else {
                        return 0;
                    };
                    dispatch_prim_record_update(&mut arena, uid, obj as u64, count) as i64
                },
            )
            .map_err(|err| err.to_string())?;

        let mut store = Store::new(
            engine,
            WasmtimeHostState {
                data: RegionHostData::new(tables),
                mem: None,
                alloc_fn: None,
                g_bailout: None,
                g_fuel: None,
            },
        );
        let instance = linker
            .instantiate(&mut store, &module)
            .map_err(|err| err.to_string())?;
        let mem = instance
            .get_memory(&mut store, "memory")
            .ok_or_else(|| "missing memory export".to_owned())?;
        let alloc_fn = instance
            .get_typed_func::<i32, i32>(&mut store, "__arena_alloc")
            .map_err(|err| err.to_string())?;
        let reset_fn = instance
            .get_typed_func::<(i32, i32, i64, i32, i32), ()>(&mut store, "__reset_state")
            .map_err(|err| err.to_string())?;
        let g_arena_ptr = instance
            .get_global(&mut store, "__arena_ptr")
            .ok_or_else(|| "missing __arena_ptr export".to_owned())?;
        let g_bailout = instance
            .get_global(&mut store, "__bailout_code")
            .ok_or_else(|| "missing __bailout_code export".to_owned())?;
        let g_unwind_loop = instance
            .get_global(&mut store, "__unwind_loop")
            .ok_or_else(|| "missing __unwind_loop export".to_owned())?;
        let g_fuel = instance
            .get_global(&mut store, "__fuel")
            .ok_or_else(|| "missing __fuel export".to_owned())?;

        let Val::I32(initial_arena_ptr) = g_arena_ptr.get(&mut store) else {
            return Err("invalid __arena_ptr export".to_owned());
        };

        let mut user_global_by_id = BTreeMap::new();
        for &gid in &spec.referenced_globals {
            if let Some(g) = instance.get_global(&mut store, &format!("__g_{gid}")) {
                user_global_by_id.insert(gid, g);
            }
        }
        let mut entry_calls = BTreeMap::new();
        for &(code, param_count) in &spec.entries {
            let name = format!("entry_{code}");
            let entry_call = match param_count {
                0 => instance
                    .get_typed_func::<(), i64>(&mut store, &name)
                    .ok()
                    .map(EntryCall::A0),
                1 => instance
                    .get_typed_func::<i64, i64>(&mut store, &name)
                    .ok()
                    .map(EntryCall::A1),
                2 => instance
                    .get_typed_func::<(i64, i64), i64>(&mut store, &name)
                    .ok()
                    .map(EntryCall::A2),
                3 => instance
                    .get_typed_func::<(i64, i64, i64), i64>(&mut store, &name)
                    .ok()
                    .map(EntryCall::A3),
                4 => instance
                    .get_typed_func::<(i64, i64, i64, i64), i64>(&mut store, &name)
                    .ok()
                    .map(EntryCall::A4),
                _ => None,
            }
            .or_else(|| instance.get_func(&mut store, &name).map(EntryCall::Dyn));
            if let Some(c) = entry_call {
                entry_calls.insert(code, c);
            }
        }

        store.data_mut().mem = Some(mem);
        store.data_mut().alloc_fn = Some(alloc_fn.clone());
        store.data_mut().g_bailout = Some(g_bailout);
        store.data_mut().g_fuel = Some(g_fuel);

        Ok(Box::new(WasmtimeRegionHandle {
            store: Mutex::new(RegionStoreState {
                store,
                mem,
                alloc_fn,
                reset_fn,
                g_bailout,
                g_unwind_loop,
                g_fuel,
                user_global_by_id,
                entry_calls,
                initial_arena_ptr,
            }),
        }))
    }
}
