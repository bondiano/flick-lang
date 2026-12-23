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

#[expect(
    clippy::too_many_lines,
    clippy::too_many_arguments,
    reason = "marshaling boundary executes entry and handles bailout paths"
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
) -> RegionRunOutcome {
    let mut outcome = RegionRunOutcome::Bailout {
        kind: RegionBailoutKind::Trap,
        heavy_boundary: false,
    };
    let acquired = handle.with_execution(&mut |exec: &mut dyn RegionExecution| {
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
            outcome = RegionRunOutcome::Bailout {
                kind: RegionBailoutKind::Trap,
                heavy_boundary: false,
            };
            return;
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
                            outcome = RegionRunOutcome::Bailout {
                                kind,
                                heavy_boundary: exec.host_data().boundary_nodes
                                    > HEAVY_BOUNDARY_NODES,
                            };
                            return;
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
                        outcome = RegionRunOutcome::Bailout {
                            kind,
                            heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
                        };
                        return;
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
                        outcome = RegionRunOutcome::Bailout {
                            kind,
                            heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
                        };
                        return;
                    }
                }
            }
            &overflow_args
        };

        let Some(ret_bits) = exec.call_entry(meta.code, arg_slice) else {
            outcome = RegionRunOutcome::Bailout {
                kind: RegionBailoutKind::Trap,
                heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
            };
            return;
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
            outcome = RegionRunOutcome::Bailout {
                kind,
                heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
            };
            return;
        }
        if exec.unwind_loop() >= 0 {
            outcome = RegionRunOutcome::Bailout {
                kind: RegionBailoutKind::Guard,
                heavy_boundary: exec.host_data().boundary_nodes > HEAVY_BOUNDARY_NODES,
            };
            return;
        }

        let mut unmarshal_nodes = 0usize;
        let result = match unmarshal_reg(
            exec,
            heap,
            bytecode,
            execution,
            ret_bits,
            &mut unmarshal_nodes,
        ) {
            Ok(reg) => reg,
            Err(kind) => {
                outcome = RegionRunOutcome::Bailout {
                    kind,
                    heavy_boundary: exec
                        .host_data()
                        .boundary_nodes
                        .saturating_add(unmarshal_nodes)
                        > HEAVY_BOUNDARY_NODES,
                };
                return;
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

        outcome = RegionRunOutcome::Completed {
            result,
            remaining_fuel,
            fuel_consumed,
            boundary_nodes,
            heavy_boundary: boundary_nodes > HEAVY_BOUNDARY_NODES,
        };
    });

    if !acquired {
        return RegionRunOutcome::Bailout {
            kind: RegionBailoutKind::Trap,
            heavy_boundary: false,
        };
    }
    outcome
}
