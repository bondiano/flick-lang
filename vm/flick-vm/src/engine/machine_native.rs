//! native WebAssembly integer loop dispatch, runtime guards, and clean Engine bailout.

#[cfg(feature = "wasm-region-emit")]
use std::collections::BTreeSet;
#[cfg(not(feature = "wasm-region-emit"))]
use std::marker::PhantomData;
#[cfg(feature = "wasm-region-emit")]
use std::mem;
#[cfg(feature = "wasm-region-emit")]
use std::sync::atomic::Ordering;

use crate::engine::native::compiled::CompiledLoopTable;
use crate::engine::native::region::CompiledRegionModule;
use crate::engine::native::{BailoutHook, ExecutionCounters, RegionBailoutHook};
#[cfg(feature = "wasm-region-emit")]
use crate::engine::native::{
    BailoutKind, MAX_INPUTS,
    compiled::NativeLoopOutcome,
    plan::{CellKind, LoopInput},
};
#[cfg(feature = "wasm-region-emit")]
use crate::reference::{CellHandle, ObjectId, VarHandle};
use crate::reference::{Error, ExecutionReport, Heap, HostMode, ProgramOutcome, Value};
#[cfg(feature = "wasm-region-emit")]
use crate::sandbox::WallDeadline;
use crate::stdlib::ConsoleSink;

use super::machine::Machine;
#[cfg(feature = "wasm-region-emit")]
use super::machine::{RegVal, SliceBudget};
use super::opcode::Prepared;

#[cfg(feature = "wasm-region-emit")]
const WALL_CHECK_ITER_CHUNK: i64 = 65_536;

/// Live native state attached to a [`Machine`] during native execution.
pub(super) struct NativeRuntime<'p> {
    #[cfg(feature = "wasm-region-emit")]
    pub(super) loops: &'p CompiledLoopTable,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) regions: &'p CompiledRegionModule,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) hook: BailoutHook,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) region_hook: RegionBailoutHook,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) trapped_regions: BTreeSet<usize>,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) arena_limited_regions: BTreeSet<usize>,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) heavy_boundary_regions: BTreeSet<usize>,
    #[cfg(not(feature = "wasm-region-emit"))]
    _marker: PhantomData<(&'p CompiledLoopTable, &'p CompiledRegionModule)>,
    pub(super) counters: ExecutionCounters,
}

impl<'p> NativeRuntime<'p> {
    pub(super) fn new(
        loops: &'p CompiledLoopTable,
        regions: &'p CompiledRegionModule,
        hook: BailoutHook,
        region_hook: RegionBailoutHook,
    ) -> Self {
        #[cfg(feature = "wasm-region-emit")]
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
        #[cfg(not(feature = "wasm-region-emit"))]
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
pub(crate) fn execute_prepared_native_with_hooks(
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
        Some(NativeRuntime::new(loops, regions, hook, region_hook)),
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
    native: Option<NativeRuntime<'p>>,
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
    machine.native = native;
    let result = machine.start_entry().and_then(|()| machine.run());
    let outcome = machine.finish(result);
    let counters = machine.native.take().map_or_default(|t2| t2.counters);
    (
        ExecutionReport {
            outcome,
            stdout: machine.stdout,
            stderr: machine.stderr,
        },
        counters,
    )
}

#[cfg(feature = "wasm-region-emit")]
enum BoundCell {
    Var(VarHandle),
    Ref(CellHandle),
}

impl Machine<'_, '_> {
    #[cfg(feature = "wasm-region-emit")]
    fn record_native_bailout(&mut self, kind: BailoutKind) {
        if let Some(t2) = self.native.as_mut() {
            t2.counters.record_bailout(kind);
        }
    }

    #[cfg(feature = "wasm-region-emit")]
    fn commit_loop_cells(
        &mut self,
        cells: &[Option<(BoundCell, bool)>; MAX_INPUTS],
        values: [i32; MAX_INPUTS],
    ) -> Result<(), Error> {
        for (cell, value) in cells.iter().zip(values) {
            match cell {
                Some((BoundCell::Var(handle), true)) => {
                    let old = mem::replace(
                        self.heap.var_contents_mut(self.execution, handle)?,
                        Value::Int(value),
                    );
                    self.heap.drop_value(old)?;
                }
                Some((BoundCell::Ref(handle), true)) => {
                    let old = mem::replace(
                        self.heap.cell_contents_mut(self.execution, handle)?,
                        Value::Int(value),
                    );
                    self.heap.drop_value(old)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Attempts to execute `Instr::Loop` as one compiled WebAssembly loop call.
    ///
    /// Returns `Ok(true)` if the loop completed natively (writing back all
    /// modified cells, consuming `args`, and storing `Unit` into `dst`) OR
    /// yielded cleanly mid-loop at a cooperative slice boundary (committing
    /// updated cells, rewinding `pc`, and setting `self.slice_yielded`).
    /// Returns `Ok(false)` if no compiled loop applies or a runtime guard /
    /// bailout fired, leaving all registers and heap cells completely untouched
    /// so the Engine replays the loop with its original inputs.
    #[cfg(feature = "wasm-region-emit")]
    #[allow(clippy::too_many_lines)]
    pub(super) fn try_run_native_loop(
        &mut self,
        dst: usize,
        id: usize,
        code: usize,
        args: &[usize],
    ) -> Result<bool, Error> {
        if self.debug_blocks_native() || self.sandbox.abort.is_some() {
            return Ok(false);
        }
        let (compiled, hook) = {
            let Some(t2) = self.native.as_ref() else {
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
            self.record_native_bailout(kind);
            return Ok(false);
        }
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let has_test_wall = self.test_wall_deadline.is_some();
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        let has_test_wall = false;
        let has_external_interrupt = self
            .attn
            .external_interrupt()
            .is_some_and(|flag| flag.load(Ordering::Acquire));
        let sandbox_expired = self
            .sandbox
            .wall_deadline
            .as_ref()
            .is_some_and(WallDeadline::is_expired);
        if !self.run_queue.is_empty()
            || (!self.test_clock_mode && !self.timers.is_empty())
            || self.attn.interrupt_requested().is_some()
            || has_test_wall
            || sandbox_expired
            || has_external_interrupt
        {
            self.record_native_bailout(BailoutKind::SchedulerActive);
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
                (LoopInput::Int, RegVal::Int(value)) => {
                    values[index] = *value;
                }
                (LoopInput::Int, _) => {
                    self.record_native_bailout(BailoutKind::NonIntInput);
                    return Ok(false);
                }
                (
                    LoopInput::Cell {
                        kind: CellKind::Var,
                        written,
                    },
                    RegVal::Other(boxed),
                ) if matches!(boxed.as_ref(), Value::Var(_)) => {
                    let Value::Var(handle) = boxed.as_ref() else {
                        unreachable!();
                    };
                    if seen_ids[..index]
                        .iter()
                        .flatten()
                        .any(|&other| other == handle.id)
                    {
                        self.record_native_bailout(BailoutKind::AliasedCell);
                        return Ok(false);
                    }
                    let Ok(contents) = self.heap.var_contents(self.execution, handle) else {
                        self.record_native_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    };
                    let Value::Int(value) = *contents else {
                        self.record_native_bailout(BailoutKind::NonIntInput);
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
                    RegVal::Other(boxed),
                ) if matches!(boxed.as_ref(), Value::Cell(_)) => {
                    let Value::Cell(handle) = boxed.as_ref() else {
                        unreachable!();
                    };
                    if seen_ids[..index]
                        .iter()
                        .flatten()
                        .any(|&other| other == handle.id)
                    {
                        self.record_native_bailout(BailoutKind::AliasedCell);
                        return Ok(false);
                    }
                    let Ok(contents) = self.heap.cell_contents(self.execution, handle) else {
                        self.record_native_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    };
                    let Value::Int(value) = *contents else {
                        self.record_native_bailout(BailoutKind::NonIntInput);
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
                    self.record_native_bailout(BailoutKind::InvalidCell);
                    return Ok(false);
                }
            }
        }

        let natural_budget = if self.fuel == u64::MAX {
            i64::MAX
        } else {
            i64::try_from(self.fuel / compiled.iter_cost).unwrap_or(i64::MAX)
        };
        let forced_budget = if let BailoutHook::ForceFuelBailoutAfter(limit) = hook {
            Some(natural_budget.min(i64::try_from(limit).unwrap_or(i64::MAX)))
        } else {
            if natural_budget == 0 {
                self.record_native_bailout(BailoutKind::FuelBudget);
                return Ok(false);
            }
            None
        };

        let slice_budget = if forced_budget.is_none() {
            if let SliceBudget::Active { remaining, .. } = self.slice_budget {
                let slice_iters = i64::try_from(remaining / compiled.iter_cost).unwrap_or(i64::MAX);
                if slice_iters == 0 {
                    self.frame_mut().pc -= 1;
                    self.slice_budget = SliceBudget::Active {
                        remaining,
                        yielded: true,
                    };
                    return Ok(true);
                }
                Some(slice_iters)
            } else {
                None
            }
        } else {
            None
        };

        let total_limit = forced_budget
            .unwrap_or_else(|| slice_budget.map_or(natural_budget, |sb| natural_budget.min(sb)));
        let is_slice_capped =
            forced_budget.is_none() && slice_budget.is_some() && total_limit < natural_budget;

        let force_trap = hook == BailoutHook::ForceWasmTrap;
        let force_instantiate = hook != BailoutHook::None;
        let has_wall_deadline = self.sandbox.wall_deadline.is_some();

        let mut work_values = values;
        let mut left = total_limit;
        let mut total_iters: u64 = 0;
        let mut did_call = false;
        let yielded_mid_loop;

        loop {
            let chunk = if forced_budget.is_none() && has_wall_deadline {
                left.min(WALL_CHECK_ITER_CHUNK)
            } else {
                left
            };
            match compiled.run(&mut work_values, chunk, force_trap, force_instantiate) {
                NativeLoopOutcome::Deferred => return Ok(false),
                NativeLoopOutcome::Trap => {
                    if !did_call && let Some(t2) = self.native.as_mut() {
                        t2.counters.native_calls += 1;
                    }
                    self.record_native_bailout(BailoutKind::Trap);
                    return Ok(false);
                }
                NativeLoopOutcome::Completed { iterations } => {
                    if !did_call && let Some(t2) = self.native.as_mut() {
                        t2.counters.native_calls += 1;
                    }
                    total_iters = total_iters.saturating_add(iterations);
                    yielded_mid_loop = false;
                    break;
                }
                NativeLoopOutcome::FuelBailout {
                    iterations,
                    values: next_values,
                } => {
                    if !did_call {
                        did_call = true;
                        if let Some(t2) = self.native.as_mut() {
                            t2.counters.native_calls += 1;
                        }
                    }
                    work_values = next_values;
                    total_iters = total_iters.saturating_add(iterations);
                    let spent = i64::try_from(iterations).unwrap_or(left);
                    left = left.saturating_sub(spent);

                    if forced_budget.is_some()
                        || (!is_slice_capped && (left <= 0 || iterations == 0))
                    {
                        self.record_native_bailout(BailoutKind::FuelBudget);
                        return Ok(false);
                    }
                    if self
                        .sandbox
                        .wall_deadline
                        .as_ref()
                        .is_some_and(WallDeadline::is_expired)
                    {
                        self.record_native_bailout(BailoutKind::SchedulerActive);
                        return Ok(false);
                    }
                    if is_slice_capped && (left <= 0 || iterations == 0) {
                        yielded_mid_loop = true;
                        break;
                    }
                }
            }
        }

        let consumed = total_iters.saturating_mul(compiled.iter_cost);
        if self.fuel != u64::MAX {
            self.fuel = self.fuel.saturating_sub(consumed);
        }
        if let SliceBudget::Active { remaining, .. } = &mut self.slice_budget {
            *remaining = remaining.saturating_sub(consumed);
        }
        self.commit_loop_cells(&cells, work_values)?;

        if yielded_mid_loop {
            self.frame_mut().pc -= 1;
            if let SliceBudget::Active { yielded, .. } = &mut self.slice_budget {
                *yielded = true;
            }
            return Ok(true);
        }

        if let Some(inst) = self.instrumentation.as_deref_mut() {
            inst.metrics.native_region_entries += 1;
        }
        for &slot in args {
            let reg = self.take_reg(slot)?;
            self.drop_reg(reg)?;
        }
        self.store_raw(dst, RegVal::Unit);
        Ok(true)
    }

    #[cfg(not(feature = "wasm-region-emit"))]
    #[expect(
        clippy::unnecessary_wraps,
        clippy::unused_self,
        reason = "matches wasm-region-emit signature when loop emission is disabled"
    )]
    pub(super) fn try_run_native_loop(
        &mut self,
        _dst: usize,
        _id: usize,
        _code: usize,
        _args: &[usize],
    ) -> Result<bool, Error> {
        Ok(false)
    }
}
