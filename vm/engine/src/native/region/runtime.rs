//! Backend-agnostic native pure-region instantiation, entry execution,
//! `reference::Heap` marshaling/unmarshaling with `CellHandle` identity preservation,
//! and zero-leak Engine bailout replay.

#![cfg(feature = "wasm-region-emit")]

use std::sync::Arc;

use super::RegionEntryMeta;
use super::emit::encode_and_validate_region_module;
use super::facts::RegionFacts;
use super::layout::{
    BAILOUT_ARENA_LIMIT, BAILOUT_CELL_IDENTITY, BAILOUT_TRAP, BAILOUT_UNREPRESENTABLE,
    HOOK_FORCE_ARENA_LIMIT, HOOK_FORCE_GUARD, HOOK_FORCE_TRAP, RegionTables, val_initializing,
    val_uninit,
};
use super::runtime_marshal::marshal_reg;
use super::runtime_unmarshal::unmarshal_reg;
use super::select::RegionPlan;
use crate::machine_state::{GlobalState, RegVal};
use crate::native::backend::{
    RegionBackend, RegionExecution, RegionInstantiateSpec, RegionModuleHandle,
};
use crate::native::hooks::{RegionBailoutHook, RegionBailoutKind};
use crate::opcode::Prepared as EnginePrepared;
use flick_vm_core::flat::FlatHeap;

const HEAVY_BOUNDARY_NODES: usize = 64;

pub(crate) enum RegionRunOutcome {
    Completed {
        result: RegVal,
        remaining_fuel: u64,
        fuel_consumed: u64,
        boundary_nodes: usize,
        heavy_boundary: bool,
    },
    Bailout {
        kind: RegionBailoutKind,
        heavy_boundary: bool,
    },
}

/// A validated region module with what a [`RegionBackend`] needs to compile it.
pub(crate) struct EncodedRegion {
    pub(crate) wasm_bytes: Arc<Vec<u8>>,
    spec: RegionInstantiateSpec,
    tables: Arc<RegionTables>,
}

impl EncodedRegion {
    pub(crate) fn instantiate(
        self,
        backend: &dyn RegionBackend,
    ) -> Result<Box<dyn RegionModuleHandle>, String> {
        backend.instantiate_region(&self.wasm_bytes, &self.spec, self.tables)
    }
}

pub(crate) fn encode_plan(
    bytecode: &EnginePrepared,
    plan: &RegionPlan,
) -> Result<EncodedRegion, String> {
    let facts = RegionFacts::analyze(bytecode, plan);
    let mut tables = RegionTables::build(bytecode, plan);
    let wasm_bytes = encode_and_validate_region_module(bytecode, plan, &facts, &mut tables)?;
    let spec = RegionInstantiateSpec {
        referenced_globals: plan.referenced_globals.clone(),
        entries: plan
            .entries
            .iter()
            .map(|entry| (entry.code, entry.param_count))
            .collect(),
    };
    Ok(EncodedRegion {
        wasm_bytes: Arc::new(wasm_bytes),
        spec,
        tables: Arc::new(tables),
    })
}

/// Runs one region entry and returns its outcome with the number of heap
/// objects copied into and out of region memory, which a bailout has paid too.
#[expect(
    clippy::too_many_arguments,
    reason = "the machine state one region call reads"
)]
pub(crate) fn execute_region_entry(
    handle: &dyn RegionModuleHandle,
    meta: &RegionEntryMeta,
    heap: &mut FlatHeap,
    bytecode: &EnginePrepared,
    execution: usize,
    globals: &[GlobalState],
    args: &[RegVal],
    fuel: u64,
    stack_budget: i32,
    hook: RegionBailoutHook,
) -> (RegionRunOutcome, u64) {
    let mut outcome = RegionRunOutcome::Bailout {
        kind: RegionBailoutKind::Trap,
        heavy_boundary: false,
    };
    let mut copies = 0;
    handle.with_execution(&mut |exec: &mut dyn RegionExecution| {
        outcome = run_entry(
            exec,
            meta,
            heap,
            bytecode,
            execution,
            globals,
            args,
            fuel,
            stack_budget,
            hook,
        );
        copies = exec.host_data().copies;
    });
    (outcome, copies)
}

#[expect(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "marshaling boundary executes entry and handles bailout paths"
)]
fn run_entry(
    exec: &mut dyn RegionExecution,
    meta: &RegionEntryMeta,
    heap: &mut FlatHeap,
    bytecode: &EnginePrepared,
    execution: usize,
    globals: &[GlobalState],
    args: &[RegVal],
    fuel: u64,
    stack_budget: i32,
    hook: RegionBailoutHook,
) -> RegionRunOutcome {
    exec.host_data_mut().reset();
    exec.host_data_mut().node_budget =
        (hook == RegionBailoutHook::None).then_some(HEAVY_BOUNDARY_NODES);
    let fuel_i64 = if fuel == u64::MAX {
        i64::MAX
    } else {
        i64::try_from(fuel).unwrap_or(i64::MAX)
    };
    let flags = match hook {
        RegionBailoutHook::ForceWasmTrap => HOOK_FORCE_TRAP,
        RegionBailoutHook::ForceArenaLimit => HOOK_FORCE_ARENA_LIMIT,
        RegionBailoutHook::ForceWasmGuard => HOOK_FORCE_GUARD,
        _ => 0,
    };
    if !exec.reset_state(fuel_i64, flags, stack_budget) {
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
                match marshal_reg(exec, heap, bytecode, execution, *reg) {
                    Ok(v) => v,
                    Err(kind) => {
                        return RegionRunOutcome::Bailout {
                            kind,
                            heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
                        };
                    }
                }
            }
            _ => val_uninit(),
        };
        exec.set_user_global(gid, gval);
    }

    let mut inline_args = [0_u64; 8];
    let mut overflow_args = Vec::new();
    let arg_slice: &[u64] = if args.len() <= inline_args.len() {
        for (idx, arg) in args.iter().enumerate() {
            match marshal_reg(exec, heap, bytecode, execution, *arg) {
                Ok(v) => inline_args[idx] = v,
                Err(kind) => {
                    return RegionRunOutcome::Bailout {
                        kind,
                        heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
                    };
                }
            }
        }
        &inline_args[..args.len()]
    } else {
        overflow_args.reserve(args.len());
        for arg in args {
            match marshal_reg(exec, heap, bytecode, execution, *arg) {
                Ok(v) => overflow_args.push(v),
                Err(kind) => {
                    return RegionRunOutcome::Bailout {
                        kind,
                        heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
                    };
                }
            }
        }
        &overflow_args
    };

    let Some(ret_bits) = exec.call_entry(meta.code, arg_slice) else {
        return RegionRunOutcome::Bailout {
            kind: RegionBailoutKind::Trap,
            heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
        };
    };

    let bailout_code = exec.bailout_code();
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
            heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
        };
    }
    if exec.unwind_loop() >= 0 {
        return RegionRunOutcome::Bailout {
            kind: RegionBailoutKind::Guard,
            heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
        };
    }

    let mut unmarshal_nodes = 0usize;
    let allocated = heap.stats().allocations;
    let unmarshaled = unmarshal_reg(
        exec,
        heap,
        bytecode,
        execution,
        ret_bits,
        &mut unmarshal_nodes,
    );
    exec.host_data_mut().copies += (heap.stats().allocations - allocated) as u64;
    let result = match unmarshaled {
        Ok(reg) => reg,
        Err(kind) => {
            return RegionRunOutcome::Bailout {
                kind,
                heavy_boundary: exec
                    .host_data()
                    .boundary_nodes
                    .saturating_add(unmarshal_nodes)
                    > HEAVY_BOUNDARY_NODES,
            };
        }
    };

    let end_fuel = exec.fuel().max(0);
    let fuel_consumed = u64::try_from(fuel_i64.saturating_sub(end_fuel)).unwrap_or(0);
    let remaining_fuel = if fuel == u64::MAX {
        u64::MAX
    } else {
        u64::try_from(end_fuel).unwrap_or(0)
    };
    let boundary_nodes = exec
        .host_data()
        .boundary_nodes
        .saturating_add(unmarshal_nodes);

    RegionRunOutcome::Completed {
        result,
        remaining_fuel,
        fuel_consumed,
        boundary_nodes,
        heavy_boundary: boundary_nodes > HEAVY_BOUNDARY_NODES,
    }
}
