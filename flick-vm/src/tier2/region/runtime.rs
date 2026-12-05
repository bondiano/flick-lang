//! `wasmtime` region module instantiation, `Mutex` entry serialization,
//! `tier0::Heap` marshaling/unmarshaling with `CellHandle` identity preservation,
//! and zero-leak Tier-1 bailout replay.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::{Arc, Mutex, OnceLock};

use flick_core::ir::memory::Name;
use wasmtime::{
    Caller, Config, Engine, Func, Global, Linker, Memory, Module, OptLevel, Store, Strategy,
    TypedFunc, Val,
};

use super::RegionEntryMeta;
use super::emit::encode_and_validate_region_module;
use super::facts::RegionFacts;
use super::hot::HotSet;
use super::layout::{
    BAILOUT_ARENA_LIMIT, BAILOUT_CELL_IDENTITY, BAILOUT_TRAP, BAILOUT_UNREPRESENTABLE,
    HOOK_FORCE_ARENA_LIMIT, HOOK_FORCE_TRAP, RegionTables, val_initializing, val_uninit,
};
use super::runtime_intrinsics::{handle_prim_intrinsic, handle_prim_record_update};
use super::runtime_marshal::marshal_reg;
use super::runtime_match::handle_prim_match;
use super::runtime_ops::handle_prim_binary;
use super::runtime_unmarshal::unmarshal_reg;
use super::select::RegionPlan;
use crate::tier0::{CellHandle, Heap};
use crate::tier1::machine_state::{GlobalState, RegVal};
use crate::tier1::opcode::Prepared as Tier1Prepared;
use crate::tier2::hooks::{RegionBailoutHook, RegionBailoutKind};

pub(crate) struct HostState {
    pub(crate) tables: Arc<RegionTables>,
    pub(crate) mem: Option<Memory>,
    pub(crate) alloc_fn: Option<TypedFunc<i32, i32>>,
    pub(crate) g_bailout: Option<Global>,
    pub(crate) g_fuel: Option<Global>,
    pub(crate) ext_cells: Vec<CellHandle>,
    pub(crate) extra_tags: Vec<String>,
    pub(crate) extra_record_fields: Vec<String>,
    pub(crate) boundary_nodes: usize,
}

impl HostState {
    fn reset(&mut self) {
        self.ext_cells.clear();
        self.extra_tags.clear();
        self.extra_record_fields.clear();
        self.boundary_nodes = 0;
    }
}

pub(crate) struct RegionInstance {
    store: Mutex<RegionStoreState>,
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
    store: Store<HostState>,
    mem: Memory,
    reset_fn: TypedFunc<(i32, i32, i64, i32), ()>,
    g_bailout: Global,
    g_unwind_loop: Global,
    g_fuel: Global,
    user_global_by_id: BTreeMap<usize, Global>,
    entry_calls: BTreeMap<usize, EntryCall>,
    initial_arena_ptr: i32,
}

impl fmt::Debug for RegionInstance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RegionInstance").finish_non_exhaustive()
    }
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

pub(crate) struct CompiledRegionArtifacts {
    pub(crate) wasm_bytes: Vec<u8>,
    pub(crate) entries: Vec<RegionEntryMeta>,
    pub(crate) entry_by_code: BTreeMap<usize, usize>,
    pub(crate) all_deps: BTreeSet<Name>,
    pub(crate) instance: Option<RegionInstance>,
}

#[expect(
    clippy::too_many_lines,
    reason = "instantiates module, links host imports, and caches handles"
)]
pub(crate) fn build_and_instantiate(
    bytecode: &Tier1Prepared,
    hot: &HotSet,
) -> Result<CompiledRegionArtifacts, String> {
    let plan = RegionPlan::analyze(bytecode, hot);
    if plan.entries.is_empty() {
        return Ok(CompiledRegionArtifacts {
            wasm_bytes: Vec::new(),
            entries: Vec::new(),
            entry_by_code: BTreeMap::default(),
            all_deps: BTreeSet::new(),
            instance: None,
        });
    }
    let facts = RegionFacts::analyze(bytecode, &plan);
    let mut tables = RegionTables::build(bytecode, &plan);
    let wasm_bytes = encode_and_validate_region_module(bytecode, &plan, &facts, &mut tables)?;
    let tables = Arc::new(tables);
    let engine = shared_region_engine()?;
    let module = Module::new(engine, &wasm_bytes).map_err(|err| err.to_string())?;
    let mut linker = Linker::new(engine);
    linker
        .func_wrap(
            "flick_vm",
            "prim_binary",
            |mut caller: Caller<'_, HostState>, op_idx: i32, left: i64, right: i64| -> i64 {
                handle_prim_binary(&mut caller, op_idx, left as u64, right as u64) as i64
            },
        )
        .map_err(|err| err.to_string())?;
    linker
        .func_wrap(
            "flick_vm",
            "prim_intrinsic",
            |mut caller: Caller<'_, HostState>, kind_idx: i32, argc: i32| -> i64 {
                handle_prim_intrinsic(&mut caller, kind_idx, argc) as i64
            },
        )
        .map_err(|err| err.to_string())?;
    linker
        .func_wrap(
            "flick_vm",
            "prim_match",
            |mut caller: Caller<'_, HostState>, pat_idx: i32, obj: i64, flag_only: i32| -> i64 {
                handle_prim_match(&mut caller, pat_idx, obj as u64, flag_only) as i64
            },
        )
        .map_err(|err| err.to_string())?;
    linker
        .func_wrap(
            "flick_vm",
            "prim_record_update",
            |mut caller: Caller<'_, HostState>, uid: i32, obj: i64, count: i32| -> i64 {
                handle_prim_record_update(&mut caller, uid, obj as u64, count) as i64
            },
        )
        .map_err(|err| err.to_string())?;

    let mut store = Store::new(
        engine,
        HostState {
            tables,
            mem: None,
            alloc_fn: None,
            g_bailout: None,
            g_fuel: None,
            ext_cells: Vec::new(),
            extra_tags: Vec::new(),
            extra_record_fields: Vec::new(),
            boundary_nodes: 0,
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
        .get_typed_func::<(i32, i32, i64, i32), ()>(&mut store, "__reset_state")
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
    for &gid in &plan.referenced_globals {
        if let Some(g) = instance.get_global(&mut store, &format!("__g_{gid}")) {
            user_global_by_id.insert(gid, g);
        }
    }
    let mut entry_calls = BTreeMap::new();
    for entry in &plan.entries {
        let name = format!("entry_{}", entry.code);
        let entry_call = match entry.param_count {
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
            entry_calls.insert(entry.code, c);
        }
    }

    store.data_mut().mem = Some(mem);
    store.data_mut().alloc_fn = Some(alloc_fn);
    store.data_mut().g_bailout = Some(g_bailout);
    store.data_mut().g_fuel = Some(g_fuel);

    Ok(CompiledRegionArtifacts {
        wasm_bytes,
        entries: plan.entries,
        entry_by_code: plan.entry_by_code,
        all_deps: plan.all_deps,
        instance: Some(RegionInstance {
            store: Mutex::new(RegionStoreState {
                store,
                mem,
                reset_fn,
                g_bailout,
                g_unwind_loop,
                g_fuel,
                user_global_by_id,
                entry_calls,
                initial_arena_ptr,
            }),
        }),
    })
}

const HEAVY_BOUNDARY_NODES: usize = 1024;

pub(crate) enum RegionRunOutcome {
    Completed {
        result: RegVal,
        remaining_fuel: u64,
        heavy_boundary: bool,
    },
    Bailout {
        kind: RegionBailoutKind,
        heavy_boundary: bool,
    },
}

#[expect(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "marshaling boundary executes entry and handles bailout paths"
)]
pub(crate) fn execute_region_entry(
    instance: &RegionInstance,
    meta: &RegionEntryMeta,
    heap: &mut Heap,
    bytecode: &Tier1Prepared,
    execution: usize,
    globals: &[GlobalState],
    args: &[RegVal],
    fuel: u64,
    hook: RegionBailoutHook,
) -> RegionRunOutcome {
    let Ok(mut guard) = instance.store.lock() else {
        return RegionRunOutcome::Bailout {
            kind: RegionBailoutKind::Trap,
            heavy_boundary: false,
        };
    };
    let RegionStoreState {
        store,
        mem,
        reset_fn,
        g_bailout,
        g_unwind_loop,
        g_fuel,
        user_global_by_id,
        entry_calls,
        initial_arena_ptr,
    } = &mut *guard;

    store.data_mut().reset();
    let mem = *mem;
    let end = i32::try_from(mem.data_size(&*store)).unwrap_or(i32::MAX);
    let fuel_i64 = if fuel == u64::MAX {
        i64::MAX
    } else {
        i64::try_from(fuel).unwrap_or(i64::MAX)
    };
    let flags = match hook {
        RegionBailoutHook::ForceWasmTrap => HOOK_FORCE_TRAP,
        RegionBailoutHook::ForceArenaLimit => HOOK_FORCE_ARENA_LIMIT,
        _ => 0,
    };
    if reset_fn
        .call(&mut *store, (*initial_arena_ptr, end, fuel_i64, flags))
        .is_err()
    {
        return RegionRunOutcome::Bailout {
            kind: RegionBailoutKind::Trap,
            heavy_boundary: false,
        };
    }

    // Seed referenced globals from live Machine::globals so VmSession hot swaps
    // and persistent/migrated globals are strictly observed.
    for &gid in &meta.referenced_globals {
        let gval = match globals.get(gid) {
            Some(GlobalState::Initializing) => val_initializing(),
            Some(GlobalState::Ready(reg)) => {
                match marshal_reg(store, mem, heap, bytecode, execution, reg) {
                    Ok(v) => v,
                    Err(kind) => {
                        return RegionRunOutcome::Bailout {
                            kind,
                            heavy_boundary: store.data().boundary_nodes > HEAVY_BOUNDARY_NODES,
                        };
                    }
                }
            }
            _ => val_uninit(),
        };
        if let Some(g) = user_global_by_id.get(&gid) {
            let _ = g.set(&mut *store, Val::I64(gval as i64));
        }
    }

    let mut arg_bits = [0_i64; 4];
    let mut dyn_args: Vec<Val> = if args.len() > 4 {
        Vec::with_capacity(args.len())
    } else {
        Vec::new()
    };
    for (idx, arg) in args.iter().enumerate() {
        match marshal_reg(store, mem, heap, bytecode, execution, arg) {
            Ok(v) => {
                if args.len() <= 4 {
                    arg_bits[idx] = v as i64;
                } else {
                    dyn_args.push(Val::I64(v as i64));
                }
            }
            Err(kind) => {
                return RegionRunOutcome::Bailout {
                    kind,
                    heavy_boundary: store.data().boundary_nodes > HEAVY_BOUNDARY_NODES,
                };
            }
        }
    }

    let Some(call) = entry_calls.get(&meta.code) else {
        return RegionRunOutcome::Bailout {
            kind: RegionBailoutKind::Guard,
            heavy_boundary: store.data().boundary_nodes > HEAVY_BOUNDARY_NODES,
        };
    };

    let ret_bits = match call {
        EntryCall::A0(f) => f.call(&mut *store, ()),
        EntryCall::A1(f) => f.call(&mut *store, arg_bits[0]),
        EntryCall::A2(f) => f.call(&mut *store, (arg_bits[0], arg_bits[1])),
        EntryCall::A3(f) => f.call(&mut *store, (arg_bits[0], arg_bits[1], arg_bits[2])),
        EntryCall::A4(f) => f.call(
            &mut *store,
            (arg_bits[0], arg_bits[1], arg_bits[2], arg_bits[3]),
        ),
        EntryCall::Dyn(f) => {
            let mut results = [Val::I64(0)];
            f.call(&mut *store, &dyn_args, &mut results)
                .map(|()| match results[0] {
                    Val::I64(v) => v,
                    _ => 0,
                })
        }
    };
    let Ok(ret_bits) = ret_bits else {
        return RegionRunOutcome::Bailout {
            kind: RegionBailoutKind::Trap,
            heavy_boundary: store.data().boundary_nodes > HEAVY_BOUNDARY_NODES,
        };
    };

    let bailout_code = match g_bailout.get(&mut *store) {
        Val::I32(c) => c,
        _ => BAILOUT_TRAP,
    };
    if bailout_code != 0 {
        let kind = match bailout_code {
            BAILOUT_ARENA_LIMIT => RegionBailoutKind::ArenaLimit,
            BAILOUT_UNREPRESENTABLE => RegionBailoutKind::UnrepresentableValue,
            BAILOUT_CELL_IDENTITY => RegionBailoutKind::CellIdentity,
            BAILOUT_TRAP => RegionBailoutKind::Trap,
            _ => RegionBailoutKind::Guard,
        };
        return RegionRunOutcome::Bailout {
            kind,
            heavy_boundary: store.data().boundary_nodes > HEAVY_BOUNDARY_NODES,
        };
    }
    if matches!(g_unwind_loop.get(&mut *store), Val::I32(id) if id >= 0) {
        return RegionRunOutcome::Bailout {
            kind: RegionBailoutKind::Guard,
            heavy_boundary: store.data().boundary_nodes > HEAVY_BOUNDARY_NODES,
        };
    }

    let mut unmarshal_nodes = 0usize;
    let result = match unmarshal_reg(
        store,
        mem,
        heap,
        bytecode,
        execution,
        ret_bits as u64,
        &mut unmarshal_nodes,
    ) {
        Ok(reg) => reg,
        Err(kind) => {
            return RegionRunOutcome::Bailout {
                kind,
                heavy_boundary: store.data().boundary_nodes.saturating_add(unmarshal_nodes)
                    > HEAVY_BOUNDARY_NODES,
            };
        }
    };

    let remaining_fuel = if fuel == u64::MAX {
        u64::MAX
    } else {
        match g_fuel.get(&mut *store) {
            Val::I64(f) => u64::try_from(f.max(0)).unwrap_or(0),
            _ => 0,
        }
    };

    RegionRunOutcome::Completed {
        result,
        remaining_fuel,
        heavy_boundary: store.data().boundary_nodes.saturating_add(unmarshal_nodes)
            > HEAVY_BOUNDARY_NODES,
    }
}

pub(crate) fn read_u32_mem(
    mem: wasmtime::Memory,
    store: &Store<HostState>,
    off: u32,
) -> Option<u32> {
    let s = off as usize;
    let b: [u8; 4] = mem.data(store).get(s..s + 4)?.try_into().ok()?;
    Some(u32::from_le_bytes(b))
}

pub(crate) fn read_u64_mem(
    mem: wasmtime::Memory,
    store: &Store<HostState>,
    off: u32,
) -> Option<u64> {
    let s = off as usize;
    let b: [u8; 8] = mem.data(store).get(s..s + 8)?.try_into().ok()?;
    Some(u64::from_le_bytes(b))
}

pub(crate) fn write_u32_mem(mem: wasmtime::Memory, store: &mut Store<HostState>, off: u32, v: u32) {
    let s = off as usize;
    mem.data_mut(store)[s..s + 4].copy_from_slice(&v.to_le_bytes());
}

pub(crate) fn write_u64_mem(mem: wasmtime::Memory, store: &mut Store<HostState>, off: u32, v: u64) {
    let s = off as usize;
    mem.data_mut(store)[s..s + 8].copy_from_slice(&v.to_le_bytes());
}
