//! Tier-2 Cranelift integer loop dispatch, runtime guards, and clean tier-1 bailout.

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use std::collections::BTreeSet;
#[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
use std::marker::PhantomData;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use std::mem;

use crate::stdlib::ConsoleSink;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use crate::tier0::{CellHandle, ObjectId, VarHandle};
use crate::tier0::{Error, ExecutionReport, Heap, HostMode, ProgramOutcome, Value};
use crate::tier2::native::CompiledLoopTable;
use crate::tier2::region::CompiledRegionModule;
use crate::tier2::{BailoutHook, ExecutionCounters, RegionBailoutHook};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use crate::tier2::{
    BailoutKind, MAX_INPUTS,
    native::NativeLoopOutcome,
    plan::{CellKind, LoopInput},
};

use super::machine::Machine;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::machine::RegVal;
use super::opcode::Prepared;

/// Live tier-2 state attached to a [`Machine`] during tier-2 execution.
pub(super) struct Tier2Runtime<'p> {
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(super) loops: &'p CompiledLoopTable,
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(super) regions: &'p CompiledRegionModule,
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(super) hook: BailoutHook,
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(super) region_hook: RegionBailoutHook,
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(super) trapped_regions: BTreeSet<usize>,
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(super) arena_limited_regions: BTreeSet<usize>,
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(super) heavy_boundary_regions: BTreeSet<usize>,
    #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
    _marker: PhantomData<(&'p CompiledLoopTable, &'p CompiledRegionModule)>,
    pub(super) counters: ExecutionCounters,
}

impl<'p> Tier2Runtime<'p> {
    pub(super) fn new(
        loops: &'p CompiledLoopTable,
        regions: &'p CompiledRegionModule,
        hook: BailoutHook,
        region_hook: RegionBailoutHook,
    ) -> Self {
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        {
            Self {
                loops,
                regions,
                hook,
                region_hook,
                trapped_regions: BTreeSet::new(),
                arena_limited_regions: BTreeSet::new(),
                heavy_boundary_regions: BTreeSet::new(),
                counters: ExecutionCounters::default(),
            }
        }
        #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
        {
            let _ = (loops, regions, hook, region_hook);
            Self {
                _marker: PhantomData,
                counters: ExecutionCounters::default(),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn execute_prepared_tier2_with_hooks(
    heap: &mut Heap,
    image: &Prepared,
    loops: &CompiledLoopTable,
    regions: &CompiledRegionModule,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    main_protocol: bool,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
    hook: BailoutHook,
    region_hook: RegionBailoutHook,
) -> (ExecutionReport, ExecutionCounters) {
    execute_prepared_with_runtime(
        heap,
        image,
        Some(Tier2Runtime::new(loops, regions, hook, region_hook)),
        arguments,
        fuel,
        host_mode,
        program_args,
        main_protocol,
        console_sink,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn execute_prepared_with_runtime<'p>(
    heap: &mut Heap,
    image: &'p Prepared,
    tier2: Option<Tier2Runtime<'p>>,
    arguments: Vec<Value>,
    fuel: u64,
    host_mode: HostMode,
    program_args: Vec<String>,
    main_protocol: bool,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> (ExecutionReport, ExecutionCounters) {
    if let Err(error) = heap.ensure_owned(&arguments) {
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(error),
                stdout: String::new(),
                stderr: String::new(),
            },
            ExecutionCounters::default(),
        );
    }
    if let Err(error) = heap.admit_values(&arguments) {
        let _ = heap.drop_values(arguments);
        return (
            ExecutionReport {
                outcome: ProgramOutcome::Fault(error),
                stdout: String::new(),
                stderr: String::new(),
            },
            ExecutionCounters::default(),
        );
    }
    let mut machine = Machine::new(
        heap,
        image,
        arguments,
        fuel,
        host_mode,
        program_args,
        main_protocol,
    );
    machine.console_sink = console_sink;
    machine.tier2 = tier2;
    let result = machine.start_entry().and_then(|()| machine.run());
    let outcome = machine.finish(result);
    let counters = machine.tier2.take().map_or_default(|t2| t2.counters);
    (
        ExecutionReport {
            outcome,
            stdout: machine.stdout,
            stderr: machine.stderr,
        },
        counters,
    )
}

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
enum BoundCell {
    Var(VarHandle),
    Ref(CellHandle),
}

impl Machine<'_, '_> {
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    fn record_tier2_bailout(&mut self, kind: BailoutKind) {
        if let Some(t2) = self.tier2.as_mut() {
            t2.counters.record_bailout(kind);
        }
    }

    /// Attempts to execute `Instr::Loop` as one Cranelift-compiled native call.
    ///
    /// Returns `Ok(true)` if the loop completed natively and wrote back all
    /// modified cell contents (consuming `args` and storing `Unit` into `dst`).
    /// Returns `Ok(false)` if no compiled loop applies or a runtime guard /
    /// bailout fired, leaving all registers and heap cells completely untouched
    /// so tier 1 replays the loop with its original inputs.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    #[allow(clippy::too_many_lines)]
    pub(super) fn try_run_tier2_loop(
        &mut self,
        dst: usize,
        id: usize,
        code: usize,
        args: &[usize],
    ) -> Result<bool, Error> {
        if self.debug_blocks_native() {
            return Ok(false);
        }
        let (compiled, hook) = {
            let Some(t2) = self.tier2.as_ref() else {
                return Ok(false);
            };
            let Some(compiled) = t2.loops.get(code) else {
                return Ok(false);
            };
            (compiled, t2.hook)
        };
        if compiled.exit != id || args.len() != compiled.inputs.len() {
            return Ok(false);
        }
        if let BailoutHook::ForceBeforeCall(kind) = hook {
            self.record_tier2_bailout(kind);
            return Ok(false);
        }
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let has_wall_deadline =
            self.test_wall_deadline.is_some() || self.sandbox.wall_deadline.is_some();
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        let has_wall_deadline = self.sandbox.wall_deadline.is_some();
        if !self.run_queue.is_empty()
            || (!self.test_clock_mode && !self.timers.is_empty())
            || self.interrupt_requested.is_some()
            || has_wall_deadline
        {
            self.record_tier2_bailout(BailoutKind::SchedulerActive);
            return Ok(false);
        }

        let mut values = [0_i32; MAX_INPUTS];
        let mut cells: [Option<(BoundCell, bool)>; MAX_INPUTS] = [const { None }; MAX_INPUTS];
        let mut seen_ids: [Option<ObjectId>; MAX_INPUTS] = [None; MAX_INPUTS];

        for (index, (&kind, &slot)) in compiled.inputs.iter().zip(args).enumerate() {
            let Ok(reg) = self.peek_reg(slot) else {
                return Ok(false);
            };
            match (kind, reg) {
                (LoopInput::Ignored, _) => {}
                (LoopInput::Int, RegVal::Value(Value::Int(value))) => {
                    values[index] = *value;
                }
                (LoopInput::Int, _) => {
                    self.record_tier2_bailout(BailoutKind::NonIntInput);
                    return Ok(false);
                }
                (
                    LoopInput::Cell {
                        kind: CellKind::Var,
                        written,
                    },
                    RegVal::Value(Value::Var(handle)),
                ) => {
                    if seen_ids[..index]
                        .iter()
                        .flatten()
                        .any(|&other| other == handle.id)
                    {
                        self.record_tier2_bailout(BailoutKind::AliasedCell);
                        return Ok(false);
                    }
                    let Ok(contents) = self.heap.var_contents(self.execution, handle) else {
                        self.record_tier2_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    };
                    let Value::Int(value) = *contents else {
                        self.record_tier2_bailout(BailoutKind::NonIntInput);
                        return Ok(false);
                    };
                    seen_ids[index] = Some(handle.id);
                    cells[index] = Some((
                        BoundCell::Var(VarHandle {
                            id: handle.id,
                            execution: handle.execution,
                        }),
                        written,
                    ));
                    values[index] = value;
                }
                (
                    LoopInput::Cell {
                        kind: CellKind::Ref,
                        written,
                    },
                    RegVal::Value(Value::Cell(handle)),
                ) => {
                    if seen_ids[..index]
                        .iter()
                        .flatten()
                        .any(|&other| other == handle.id)
                    {
                        self.record_tier2_bailout(BailoutKind::AliasedCell);
                        return Ok(false);
                    }
                    let Ok(contents) = self.heap.cell_contents(self.execution, handle) else {
                        self.record_tier2_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    };
                    let Value::Int(value) = *contents else {
                        self.record_tier2_bailout(BailoutKind::NonIntInput);
                        return Ok(false);
                    };
                    seen_ids[index] = Some(handle.id);
                    cells[index] = Some((
                        BoundCell::Ref(CellHandle {
                            id: handle.id,
                            execution: handle.execution,
                        }),
                        written,
                    ));
                    values[index] = value;
                }
                (LoopInput::Cell { .. }, _) => {
                    self.record_tier2_bailout(BailoutKind::InvalidCell);
                    return Ok(false);
                }
            }
        }

        let natural_budget = if self.fuel == u64::MAX {
            i64::MAX
        } else {
            i64::try_from(self.fuel / compiled.iter_cost).unwrap_or(i64::MAX)
        };
        let budget = if let BailoutHook::ForceFuelBailoutAfter(limit) = hook {
            natural_budget.min(i64::try_from(limit).unwrap_or(i64::MAX))
        } else {
            if natural_budget == 0 {
                self.record_tier2_bailout(BailoutKind::FuelBudget);
                return Ok(false);
            }
            natural_budget
        };

        if let Some(t2) = self.tier2.as_mut() {
            t2.counters.native_calls += 1;
        }
        let force_trap = hook == BailoutHook::ForceWasmTrap;
        match compiled.run(&mut values, budget, force_trap) {
            NativeLoopOutcome::Trap => {
                self.record_tier2_bailout(BailoutKind::Trap);
                Ok(false)
            }
            NativeLoopOutcome::FuelBailout => {
                self.record_tier2_bailout(BailoutKind::FuelBudget);
                Ok(false)
            }
            NativeLoopOutcome::Completed { iterations } => {
                if let Some(inst) = self.instrumentation.as_deref_mut() {
                    inst.metrics.native_region_entries += 1;
                }
                if self.fuel != u64::MAX {
                    self.fuel = self
                        .fuel
                        .saturating_sub(iterations.saturating_mul(compiled.iter_cost));
                }
                for (cell, value) in cells.into_iter().zip(values) {
                    match cell {
                        Some((BoundCell::Var(handle), true)) => {
                            let old = mem::replace(
                                self.heap.var_contents_mut(self.execution, &handle)?,
                                Value::Int(value),
                            );
                            self.heap.drop_value(old)?;
                        }
                        Some((BoundCell::Ref(handle), true)) => {
                            let old = mem::replace(
                                self.heap.cell_contents_mut(self.execution, &handle)?,
                                Value::Int(value),
                            );
                            self.heap.drop_value(old)?;
                        }
                        _ => {}
                    }
                }
                for &slot in args {
                    let reg = self.take_reg(slot)?;
                    self.drop_reg(reg)?;
                }
                self.store_raw(dst, RegVal::Value(Value::Unit));
                Ok(true)
            }
        }
    }

    #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
    #[expect(
        clippy::unnecessary_wraps,
        clippy::unused_self,
        reason = "matches native-regions signature when Cranelift loops are disabled"
    )]
    pub(super) fn try_run_tier2_loop(
        &mut self,
        _dst: usize,
        _id: usize,
        _code: usize,
        _args: &[usize],
    ) -> Result<bool, Error> {
        Ok(false)
    }
}
