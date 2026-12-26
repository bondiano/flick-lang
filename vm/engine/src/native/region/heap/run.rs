//! Compiles the regions over the heap and calls them.

use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};
use std::{fmt, iter};

use flick_vm_core::Error;
use flick_vm_core::flat::{DictShapeId, FieldId, FlatHeap, FlatVal, ShapeId};
use flick_vm_core::record_shapes::RecordShapeConfig;
use flick_vm_heap::native::{HeapInstance, use_heap_memory};
use flick_wasmtime_host::{EngineSpec, OptLevel, build_engine_with};
use wasmtime::{
    Caller, Engine, Global, Instance, InstancePre, Linker, Module, Store, TypedFunc, Val,
};

use super::super::facts::RegionFacts;
use super::super::layout::{val_initializing, val_uninit};
use super::select::{HeapPlan, plan};
use super::{Tables, direct, module, numbers, texts};
use crate::machine_state::GlobalState;
use crate::native::entry_call::EntryCall;
use crate::opcode::Prepared as EnginePrepared;

/// The regions of one image that run over the heap.
pub(crate) struct HeapRegions {
    /// Tells the instances of different modules apart.
    id: u64,
    instance: InstancePre<FlatHeap>,
    plan: HeapPlan,
}

impl fmt::Debug for HeapRegions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HeapRegions")
            .field("entries", &self.plan.regions.entries.len())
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
    evaluated: Global,
    /// The VM globals some region reads.
    globals: Vec<(usize, Global)>,
    /// In the order of the plan.
    entries: Vec<Entry>,
}

struct Entry {
    call: EntryCall,
    /// Whether a call can make objects.
    makes: bool,
    /// The places in `Exports::globals` of those the entry reads. A closure it
    /// applies can read more, which come here once one did.
    globals: Vec<usize>,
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
        let plan = plan(bytecode);
        if plan.regions.entries.is_empty() {
            return Ok(None);
        }
        let facts = RegionFacts::analyze(bytecode, &plan.regions);
        let (wasm, tables) = module::encode(bytecode, &plan, &facts)?;
        let engine = heap_engine()?;
        let module = Module::new(engine, wasm).map_err(|err| err.to_string())?;
        // otherwise the first run does this, and takes memory for it
        (module.initialize_copy_on_write_image()).map_err(|err| err.to_string())?;
        let instance = linker(engine, bytecode, tables)
            .and_then(|linker| linker.instantiate_pre(&module))
            .map_err(|err| err.to_string())?;
        Ok(Some(Self {
            id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
            instance,
            plan,
        }))
    }

    /// The place of the entry of `code`, for `run`. `None` when a call with
    /// `args` does not gain from the heap.
    pub(crate) fn entry(&self, code: usize, args: &[FlatVal]) -> Option<usize> {
        let entry = self.plan.regions.entry_by_code.get(&code)?;
        let gains = !self.plan.movers.contains(&code) || args.iter().any(|arg| arg.is_ptr());
        gains.then_some(*entry)
    }

    /// Runs `entry` on `args`, which stay with the caller.
    #[expect(
        clippy::too_many_arguments,
        reason = "the machine state one region call reads"
    )]
    pub(crate) fn run(
        &self,
        entry: usize,
        heap: &mut FlatHeap,
        execution: usize,
        globals: &mut [GlobalState],
        args: &[FlatVal],
        fuel: i64,
        stack_budget: i32,
    ) -> HeapRun {
        // that of a closure takes 16 bits
        let Ok(execution) = u16::try_from(execution) else {
            return HeapRun::Unavailable;
        };
        let Some(mut loaded) = self.loaded(heap) else {
            return HeapRun::Unavailable;
        };
        let run = loaded.run(entry, heap, execution, globals, args, fuel, stack_budget);
        heap.put_native_instance(loaded);
        run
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
        let (fuel, evaluated) = (global("__fuel")?, global("__evaluated")?);
        let globals: Vec<_> = (self.plan.regions.referenced_globals.iter())
            .map(|&id| Some((id, global(&format!("__g_{id}"))?)))
            .collect::<Option<_>>()?;
        let entries = (self.plan.regions.entries.iter())
            .map(|entry| {
                let globals = (entry.referenced_globals.iter())
                    .map(|id| globals.iter().position(|(global, _)| global == id))
                    .collect::<Option<_>>()?;
                let call = EntryCall::new(&mut *store, instance, entry.code, entry.param_count)?;
                let makes = self.plan.makers.contains(&entry.code);
                Some(Entry {
                    call,
                    makes,
                    globals,
                })
            })
            .collect::<Option<_>>()?;
        Some(Exports {
            reset,
            bailout,
            unwind_loop,
            fuel,
            evaluated,
            globals,
            entries,
        })
    }
}

fn linker(
    engine: &Engine,
    bytecode: &EnginePrepared,
    Tables { literals, ops }: Tables,
) -> wasmtime::Result<Linker<FlatHeap>> {
    let mut linker = Linker::new(engine);
    linker.func_wrap("flick_vm", "field_slot", |shape: i32, field: i32| -> i32 {
        ShapeId::from_raw(shape.cast_unsigned())
            .get()
            .slot_of(FieldId::from_raw(field.cast_unsigned()))
            .and_then(|slot| i32::try_from(slot).ok())
            .unwrap_or(-1)
    })?;
    linker.func_wrap(
        "flick_vm",
        "grow",
        |mut caller: Caller<'_, FlatHeap>, cap: i32| -> i32 {
            i32::from(caller.data_mut().grow_new_objects(cap.cast_unsigned()))
        },
    )?;
    linker.func_wrap(
        "flick_vm",
        "log_full",
        |mut caller: Caller<'_, FlatHeap>, _: i32| -> i32 {
            caller.data_mut().take_log().cast_signed()
        },
    )?;
    let labels = bytecode.dictionary_label_ids.clone();
    linker.func_wrap("flick_vm", "method", move |shape: i32, field: i32| -> i32 {
        let label = labels[field.cast_unsigned() as usize];
        let entries = DictShapeId::from_raw(shape.cast_unsigned()).entries();
        let Some(at) = entries.iter().position(|&(name, _)| name == label) else {
            return -1;
        };
        // the lowest bit tells a getter
        i32::try_from(at * 2).map_or(-1, |place| place | i32::from(entries[at].1))
    })?;
    linker.func_wrap(
        "flick_vm",
        "text",
        move |mut caller: Caller<'_, FlatHeap>, op: i32, a: i64, b: i64| -> i32 {
            texts::run(caller.data_mut(), &literals, op, a, b)
        },
    )?;
    linker.func_wrap(
        "flick_vm",
        "number",
        move |mut caller: Caller<'_, FlatHeap>, op: i32, a: i64, b: i64| -> i64 {
            let [a, b] = [a, b].map(|raw| FlatVal::from_raw(raw.cast_unsigned()));
            numbers::run(caller.data_mut(), ops[op.cast_unsigned() as usize], a, b)
                .raw()
                .cast_signed()
        },
    )?;
    let codes = bytecode.code_indices.clone();
    linker.func_wrap("flick_vm", "closure_code", move |code: i32| -> i32 {
        (codes.get(&code.cast_unsigned()))
            .and_then(|&code| i32::try_from(code).ok())
            .unwrap_or(module::NO_CODE.cast_signed())
    })?;
    Ok(linker)
}

impl Loaded {
    #[expect(
        clippy::too_many_arguments,
        reason = "the machine state one region call reads"
    )]
    fn run(
        &mut self,
        entry: usize,
        heap: &mut FlatHeap,
        execution: u16,
        globals: &mut [GlobalState],
        args: &[FlatVal],
        fuel: i64,
        stack_budget: i32,
    ) -> HeapRun {
        let exports = &mut self.exports;
        let Entry {
            call,
            makes,
            globals: read,
        } = &mut exports.entries[entry];
        let mut evaluated = Vec::new();
        let state = if *makes {
            // the code keeps the fields of a record in the order of the source
            if heap.record_shape_config() != RecordShapeConfig::Named {
                return HeapRun::Unavailable;
            }
            let Some(state) = heap.begin_new_objects() else {
                return HeapRun::Unavailable;
            };
            state.cast_signed()
        } else {
            0
        };
        let run = self.instance.with(heap, |store, _| {
            exports
                .reset
                .call(
                    &mut *store,
                    (execution.into(), state, fuel, 0, stack_budget),
                )
                .ok()?;
            for &at in &*read {
                let (id, global) = &exports.globals[at];
                let value = match globals.get(*id) {
                    Some(GlobalState::Initializing) => val_initializing(),
                    Some(GlobalState::Ready(value)) => value.raw(),
                    _ => val_uninit(),
                };
                global
                    .set(&mut *store, Val::I64(value.cast_signed()))
                    .ok()?;
            }
            let result =
                FlatVal::from_raw(call.call(&mut *store, args.len(), |at| args[at].raw())?);
            let gave_up = exports.bailout.get(&mut *store).i32() != Some(0)
                || exports.unwind_loop.get(&mut *store).i32() != Some(-1);
            let fuel = exports.fuel.get(&mut *store).i64()?;
            if exports.evaluated.get(&mut *store).i32() != Some(0) {
                for (at, (id, global)) in exports.globals.iter().enumerate() {
                    let value = global.get(&mut *store).i64()?.cast_unsigned();
                    let known =
                        matches!(&globals[*id], GlobalState::Ready(known) if known.raw() == value);
                    if known || [val_uninit(), val_initializing()].contains(&value) {
                        continue;
                    }
                    evaluated.push((*id, FlatVal::from_raw(value)));
                    if !read.contains(&at) {
                        read.push(at);
                    }
                }
            }
            Some((result, gave_up, fuel))
        });
        let Some(Some((result, false, fuel))) = run else {
            if *makes {
                heap.abandon_new_objects();
            }
            return match run {
                Some(Some((_, _, fuel))) => HeapRun::Bailout(fuel),
                Some(None) => HeapRun::Trap,
                None => HeapRun::Unavailable,
            };
        };
        // the region borrowed its arguments, and the result can be in them
        adopt(heap, *makes, result, &evaluated, globals)
            .map_or(HeapRun::Trap, |result| HeapRun::Completed(result, fuel))
    }
}

/// Takes over what a call gave: its result, which the caller owns then, and the
/// globals it `evaluated`. The call can make objects if `makes`.
fn adopt(
    heap: &mut FlatHeap,
    makes: bool,
    result: FlatVal,
    evaluated: &[(usize, FlatVal)],
    globals: &mut [GlobalState],
) -> Result<FlatVal, Error> {
    if evaluated.is_empty() {
        let mut roots = [result];
        adopt_roots(heap, makes, &mut roots)?;
        return Ok(roots[0]);
    }
    let values = evaluated.iter().map(|&(_, value)| value);
    let mut roots: Vec<_> = iter::once(result).chain(values).collect();
    adopt_roots(heap, makes, &mut roots)?;
    for (&(id, _), &value) in evaluated.iter().zip(&roots[1..]) {
        if matches!(globals[id], GlobalState::Empty) {
            globals[id] = GlobalState::Ready(value);
        } else {
            heap.drop_val(value)?;
        }
    }
    Ok(roots[0])
}

fn adopt_roots(heap: &mut FlatHeap, makes: bool, roots: &mut [FlatVal]) -> Result<(), Error> {
    if makes {
        return heap.adopt_new_objects(roots);
    }
    for root in roots {
        *root = heap.dup(*root)?;
    }
    Ok(())
}
