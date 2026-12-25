//! Compiles the regions over the heap and calls them.

use std::fmt;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use flick_vm_core::flat::{FieldId, FlatHeap, FlatVal, ShapeId};
use flick_vm_heap::native::{HeapInstance, use_heap_memory};
use flick_wasmtime_host::{EngineSpec, OptLevel, build_engine_with};
use wasmtime::{Engine, Global, Instance, InstancePre, Linker, Module, Store, TypedFunc, Val};

use super::super::facts::RegionFacts;
use super::super::layout::{val_initializing, val_uninit};
use super::super::select::RegionPlan;
use super::{direct, module, select};
use crate::machine_state::GlobalState;
use crate::native::entry_call::EntryCall;
use crate::opcode::Prepared as EnginePrepared;

/// The regions of one image that run over the heap.
pub(crate) struct HeapRegions {
    /// Tells the instances of different modules apart.
    id: u64,
    instance: InstancePre<FlatHeap>,
    plan: RegionPlan,
}

impl fmt::Debug for HeapRegions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HeapRegions")
            .field("entries", &self.plan.entries.len())
            .finish_non_exhaustive()
    }
}

/// How a call over the heap ended.
pub(crate) enum HeapRun {
    /// The result, owned by the caller, and the fuel that is left.
    Completed(FlatVal, i64),
    /// The region gave up, with this much fuel left, and changed nothing.
    Bailout(i64),
    Trap,
    /// There is no instance over this heap.
    Unavailable,
}

/// An instance over one heap, which keeps it between calls.
struct Loaded {
    module: u64,
    instance: HeapInstance<FlatHeap>,
    exports: Exports,
}

struct Exports {
    reset: TypedFunc<(i32, i32, i64, i32, i32), ()>,
    bailout: Global,
    unwind_loop: Global,
    fuel: Global,
    /// In the order of the plan.
    entries: Vec<Entry>,
}

struct Entry {
    call: EntryCall,
    /// The VM globals the entry reads.
    globals: Vec<(usize, Global)>,
}

/// The engine whose memories are heaps. An engine has one way to make memories,
/// so the regions with an arena need another.
fn heap_engine() -> Result<&'static Engine, String> {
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
                use_heap_memory,
            )
        })
        .as_ref()
        .map_err(Clone::clone)
}

impl HeapRegions {
    /// Compiles the regions of `bytecode` that read heap objects in place;
    /// `None` when it has none.
    pub(crate) fn compile(bytecode: &EnginePrepared) -> Result<Option<Self>, String> {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let bytecode = &*direct::take_direct_calls(bytecode);
        let plan = select::plan(bytecode);
        if plan.entries.is_empty() {
            return Ok(None);
        }
        let facts = RegionFacts::analyze(bytecode, &plan);
        let wasm = module::encode(bytecode, &plan, &facts)?;
        let engine = heap_engine()?;
        let module = Module::new(engine, wasm).map_err(|err| err.to_string())?;
        let instance = linker(engine, bytecode)
            .and_then(|linker| linker.instantiate_pre(&module))
            .map_err(|err| err.to_string())?;
        Ok(Some(Self {
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            instance,
            plan,
        }))
    }

    /// The place of the entry of `code`, for `run`.
    pub(crate) fn entry(&self, code: usize) -> Option<usize> {
        self.plan.entry_by_code.get(&code).copied()
    }

    /// Runs `entry` on `args`, which stay with the caller, as does the heap.
    #[expect(
        clippy::too_many_arguments,
        reason = "the machine state one region call reads"
    )]
    pub(crate) fn run(
        &self,
        entry: usize,
        heap: &mut FlatHeap,
        execution: usize,
        globals: &[GlobalState],
        args: &[FlatVal],
        fuel: i64,
        stack_budget: i32,
    ) -> HeapRun {
        let Ok(execution) = i32::try_from(execution) else {
            return HeapRun::Unavailable;
        };
        let Some(mut loaded) = self.loaded(heap) else {
            return HeapRun::Unavailable;
        };
        let exports = &loaded.exports;
        let Entry {
            call,
            globals: read,
        } = &exports.entries[entry];
        let run = loaded.instance.with(heap, |store, _| {
            exports
                .reset
                .call(&mut *store, (execution, 0, fuel, 0, stack_budget))
                .ok()?;
            for (id, global) in read {
                let value = match globals.get(*id) {
                    Some(GlobalState::Initializing) => val_initializing(),
                    Some(GlobalState::Ready(value)) => value.raw(),
                    _ => val_uninit(),
                };
                global
                    .set(&mut *store, Val::I64(value.cast_signed()))
                    .ok()?;
            }
            let result = call.call(&mut *store, args.len(), |at| args[at].raw())?;
            let gave_up = exports.bailout.get(&mut *store).i32() != Some(0)
                || exports.unwind_loop.get(&mut *store).i32() != Some(-1);
            let fuel = exports.fuel.get(&mut *store).i64()?;
            Some((result, gave_up, fuel))
        });
        heap.put_native_instance(loaded);
        match run {
            Some(Some((_, true, fuel))) => HeapRun::Bailout(fuel),
            // the region borrowed its arguments, and the result can be in them
            Some(Some((result, false, fuel))) => match heap.dup(FlatVal::from_raw(result)) {
                Ok(result) => HeapRun::Completed(result, fuel),
                Err(_) => HeapRun::Trap,
            },
            Some(None) => HeapRun::Trap,
            None => HeapRun::Unavailable,
        }
    }

    /// The instance over `heap`, made on the first call.
    fn loaded(&self, heap: &mut FlatHeap) -> Option<Box<Loaded>> {
        if let Some(loaded) = heap.take_native_instance()
            && let Ok(loaded) = loaded.downcast::<Loaded>()
            && loaded.module == self.id
            && loaded.instance.is_over(heap)
        {
            return Some(loaded);
        }
        if !heap.pin_words() {
            return None;
        }
        let mut instance = HeapInstance::new(&self.instance, heap).ok()?;
        let exports = instance.with(heap, |store, instance| self.exports(store, instance))??;
        Some(Box::new(Loaded {
            module: self.id,
            instance,
            exports,
        }))
    }

    fn exports(&self, store: &mut Store<FlatHeap>, instance: &Instance) -> Option<Exports> {
        let reset = instance.get_typed_func(&mut *store, "__reset_state").ok()?;
        let mut global = |name: &str| instance.get_global(&mut *store, name);
        let (bailout, unwind_loop) = (global("__bailout_code")?, global("__unwind_loop")?);
        let fuel = global("__fuel")?;
        let entries = (self.plan.entries.iter())
            .map(|entry| {
                let globals = (entry.referenced_globals.iter())
                    .map(|&id| {
                        let global = instance.get_global(&mut *store, &format!("__g_{id}"))?;
                        Some((id, global))
                    })
                    .collect::<Option<_>>()?;
                let call = EntryCall::new(&mut *store, instance, entry.code, entry.param_count)?;
                Some(Entry { call, globals })
            })
            .collect::<Option<_>>()?;
        Some(Exports {
            reset,
            bailout,
            unwind_loop,
            fuel,
            entries,
        })
    }
}

fn linker(engine: &Engine, bytecode: &EnginePrepared) -> wasmtime::Result<Linker<FlatHeap>> {
    let mut linker = Linker::new(engine);
    linker.func_wrap("flick_vm", "field_slot", |shape: i32, field: i32| -> i32 {
        ShapeId::from_raw(shape.cast_unsigned())
            .get()
            .slot_of(FieldId::from_raw(field.cast_unsigned()))
            .and_then(|slot| i32::try_from(slot).ok())
            .unwrap_or(-1)
    })?;
    let codes = bytecode.code_indices.clone();
    linker.func_wrap("flick_vm", "closure_code", move |code: i32| -> i32 {
        (codes.get(&code.cast_unsigned()))
            .and_then(|&code| i32::try_from(code).ok())
            .unwrap_or(module::NO_CODE.cast_signed())
    })?;
    Ok(linker)
}
