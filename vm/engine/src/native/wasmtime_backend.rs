//! Built-in `wasmtime` + Cranelift [`RegionBackend`] for native targets
//! (`all(feature = "native-regions", not(target_arch = "wasm32"))`).

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use std::borrow::Cow;
use std::collections::HashMap;
use std::fmt;
use std::sync::{Arc, Mutex, OnceLock};

use flick_vm_core::flat::{FlatHeap, FlatVal};
use flick_vm_heap::native::{HeapInstance, use_heap_memory};
use flick_wasmtime_host::{EngineSpec, OptLevel, build_engine, build_engine_with};
use wasmtime::{
    CacheStore, Caller, Engine, Global, Instance, InstancePre, Linker, Module, Store, TypedFunc,
    Val,
};

use super::MAX_INPUTS;
use super::backend::{
    LoopCallResult, LoopInstance, RegionBackend, RegionEnd, RegionExecution, RegionHost,
    RegionImage, RegionInstance, RegionModule, RegionStart,
};
use super::entry_call::EntryCall;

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
    ENGINE
        .get_or_init(|| {
            build_engine(&EngineSpec {
                opt_level: Some(OptLevel::Speed),
                multi_value: Some(true),
                ..EngineSpec::default()
            })
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// The engine whose memories are heaps. An engine has one way to make memories,
/// so the loops need another.
fn region_engine() -> Result<&'static Engine, String> {
    static ENGINE: OnceLock<Result<Engine, String>> = OnceLock::new();
    ENGINE
        .get_or_init(|| {
            build_engine_with(
                &EngineSpec {
                    opt_level: Some(OptLevel::Speed),
                    multi_value: Some(true),
                    tail_call: Some(true),
                    ..EngineSpec::default()
                },
                |config| {
                    use_heap_memory(config);
                    config.wasm_branch_hinting(true);
                    config
                        .enable_incremental_compilation(Arc::<CompiledFunctions>::default())
                        .expect("a compiler with a cache");
                },
            )
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// The most machine code that is kept.
const MOST_CODE: usize = 32 << 20;

/// The machine code of functions, by a hash of what it was compiled from. The next
/// module of a program has most functions of the one before.
#[derive(Default)]
struct CompiledFunctions(Mutex<Compiled>);

#[derive(Default)]
struct Compiled {
    functions: HashMap<Box<[u8]>, Vec<u8>>,
    bytes: usize,
}

impl fmt::Debug for CompiledFunctions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompiledFunctions").finish_non_exhaustive()
    }
}

impl CacheStore for CompiledFunctions {
    fn get(&self, key: &[u8]) -> Option<Cow<'_, [u8]>> {
        let compiled = self.0.lock().ok()?;
        compiled.functions.get(key).cloned().map(Cow::Owned)
    }

    fn insert(&self, key: &[u8], code: Vec<u8>) -> bool {
        let Ok(mut compiled) = self.0.lock() else {
            return false;
        };
        // shortcut: forgets every program at once, keep them by age if a server
        // goes through more code than this
        if compiled.bytes > MOST_CODE {
            *compiled = Compiled::default();
        }
        compiled.bytes += key.len() + code.len();
        compiled.functions.insert(key.into(), code);
        true
    }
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
        let [v0, v1, v2, v3, v4, v5, v6, v7] = values;
        let trap_flag = i32::from(force_trap);
        let Ok((status, v0, v1, v2, v3, v4, v5, v6, v7, remaining)) = self.entry.call(
            &mut *store,
            (v0, v1, v2, v3, v4, v5, v6, v7, budget, trap_flag),
        ) else {
            return LoopCallResult::Trap;
        };
        LoopCallResult::Completed {
            status,
            values: [v0, v1, v2, v3, v4, v5, v6, v7],
            remaining,
        }
    }
}

/// Compiled regions, instantiated once for each heap.
struct Regions {
    module: InstancePre<FlatHeap>,
    entries: Vec<(usize, usize)>,
    globals: Vec<usize>,
}

impl fmt::Debug for Regions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Regions")
            .field("entries", &self.entries.len())
            .finish_non_exhaustive()
    }
}

struct Exports {
    reset: TypedFunc<(i32, i32, i64, i32, i32), ()>,
    bailout: Global,
    unwind_loop: Global,
    fuel: Global,
    notes: Global,
    globals: Vec<Global>,
    entries: Vec<EntryCall>,
}

impl RegionModule for Regions {
    fn instantiate(&self, heap: &mut FlatHeap) -> Option<Box<dyn RegionInstance>> {
        if !heap.pin_words() {
            return None;
        }
        let mut instance = HeapInstance::new(&self.module, heap).ok()?;
        let exports = instance.with(heap, |store, instance| self.exports(store, instance))??;
        Some(Box::new(HeapRegions { instance, exports }))
    }
}

impl Regions {
    fn exports(&self, store: &mut Store<FlatHeap>, instance: &Instance) -> Option<Exports> {
        let reset = instance.get_typed_func(&mut *store, "__reset_state").ok()?;
        let mut global = |name: &str| instance.get_global(&mut *store, name);
        let (bailout, unwind_loop) = (global("__bailout_code")?, global("__unwind_loop")?);
        let (fuel, notes) = (global("__fuel")?, global("__notes")?);
        let globals = (self.globals.iter())
            .map(|id| global(&format!("__g_{id}")))
            .collect::<Option<_>>()?;
        let entries = (self.entries.iter())
            .map(|&(code, params)| EntryCall::new(&mut *store, instance, code, params))
            .collect::<Option<_>>()?;
        Some(Exports {
            reset,
            bailout,
            unwind_loop,
            fuel,
            notes,
            globals,
            entries,
        })
    }
}

struct HeapRegions {
    instance: HeapInstance<FlatHeap>,
    exports: Exports,
}

impl RegionInstance for HeapRegions {
    fn is_over(&self, heap: &FlatHeap) -> bool {
        self.instance.is_over(heap)
    }

    fn enter(
        &mut self,
        heap: &mut FlatHeap,
        body: &mut dyn FnMut(&mut dyn RegionExecution),
    ) -> bool {
        let exports = &self.exports;
        (self.instance)
            .with(heap, |store, _| body(&mut Entered { store, exports }))
            .is_some()
    }
}

struct Entered<'a> {
    store: &'a mut Store<FlatHeap>,
    exports: &'a Exports,
}

impl RegionExecution for Entered<'_> {
    fn reset(&mut self, start: RegionStart) -> bool {
        let RegionStart {
            execution,
            state,
            fuel,
            hook_flags,
            stack_budget,
        } = start;
        let start = (execution, state, fuel, hook_flags, stack_budget);
        self.exports.reset.call(&mut *self.store, start).is_ok()
    }

    fn set_global(&mut self, at: usize, value: u64) {
        (self.exports.globals[at])
            .set(&mut *self.store, Val::I64(value.cast_signed()))
            .expect("a mutable i64 global");
    }

    fn global(&mut self, at: usize) -> u64 {
        self.exports.globals[at]
            .get(&mut *self.store)
            .unwrap_i64()
            .cast_unsigned()
    }

    fn call(&mut self, entry: usize, args: &[FlatVal]) -> Option<u64> {
        self.exports.entries[entry].call(&mut *self.store, args.len(), |at| args[at].raw())
    }

    fn end(&mut self) -> RegionEnd {
        let exports = self.exports;
        let mut read = |global: &Global| global.get(&mut *self.store);
        RegionEnd {
            bailout: read(&exports.bailout).unwrap_i32(),
            unwind_loop: read(&exports.unwind_loop).unwrap_i32(),
            fuel: read(&exports.fuel).unwrap_i64(),
            notes: read(&exports.notes).unwrap_i32(),
        }
    }
}

fn linker(engine: &Engine, host: RegionHost) -> wasmtime::Result<Linker<FlatHeap>> {
    const MODULE: &str = "flick_vm";
    type Heap<'a> = Caller<'a, FlatHeap>;
    let mut linker = Linker::new(engine);
    linker.func_wrap(MODULE, "field_slot", RegionHost::field_slot)?;
    linker.func_wrap(MODULE, "grow", |mut heap: Heap<'_>, cap: i32| {
        RegionHost::grow(heap.data_mut(), cap)
    })?;
    linker.func_wrap(MODULE, "log_full", |mut heap: Heap<'_>, _: i32| {
        RegionHost::log_full(heap.data_mut())
    })?;
    let of = &Arc::new(host);
    let host = Arc::clone(of);
    linker.func_wrap(MODULE, "closure_code", move |code: i32| {
        host.closure_code(code)
    })?;
    let host = Arc::clone(of);
    linker.func_wrap(MODULE, "method", move |shape: i32, field: i32| {
        host.method(shape, field)
    })?;
    let host = Arc::clone(of);
    let text =
        move |mut heap: Heap<'_>, op: i32, a: i64, b: i64| host.text(heap.data_mut(), op, a, b);
    linker.func_wrap(MODULE, "text", text)?;
    let host = Arc::clone(of);
    let number =
        move |mut heap: Heap<'_>, op: i32, a: i64, b: i64| host.number(heap.data_mut(), op, a, b);
    linker.func_wrap(MODULE, "number", number)?;
    let keep = |mut heap: Heap<'_>, place: i32, a: i64, b: i64| {
        RegionHost::keep(heap.data_mut(), place, a, b)
    };
    linker.func_wrap(MODULE, "keep", keep)?;
    Ok(linker)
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

    fn compile_regions(&self, image: RegionImage) -> Result<Box<dyn RegionModule>, String> {
        let engine = region_engine()?;
        let module = Module::new(engine, image.wasm.as_slice()).map_err(|err| err.to_string())?;
        // otherwise the first run does this, and takes memory for it
        (module.initialize_copy_on_write_image()).map_err(|err| err.to_string())?;
        let module = linker(engine, image.host)
            .and_then(|linker| linker.instantiate_pre(&module))
            .map_err(|err| err.to_string())?;
        Ok(Box::new(Regions {
            module,
            entries: image.entries,
            globals: image.globals,
        }))
    }
}
