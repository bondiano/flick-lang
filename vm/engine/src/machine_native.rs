//! native WebAssembly integer loop dispatch, runtime guards, and clean Engine bailout.

#[cfg(not(feature = "wasm-region-emit"))]
use std::marker::PhantomData;
#[cfg(feature = "wasm-region-emit")]
use std::sync::{Arc, atomic::Ordering};

#[cfg(feature = "wasm-region-emit")]
use super::machine_region_backoff::{RegionBackoffTable, counts_for_backoff};

use crate::native::compiled::CompiledLoopTable;
use crate::native::region::CompiledRegionModule;
#[cfg(feature = "wasm-region-emit")]
use crate::native::region::units::Unit;
use crate::native::{BailoutHook, ExecutionCounters, RegionBailoutHook};
#[cfg(feature = "wasm-region-emit")]
use crate::native::{
    BailoutKind, MAX_INPUTS,
    compiled::NativeLoopOutcome,
    plan::{CellKind, LoopInput},
};
#[cfg(feature = "wasm-region-emit")]
use flick_vm_core::flat::{FlatId, FlatVal, OBJ_CELL, OBJ_VAR_CELL, word0_kind};
#[cfg(feature = "wasm-region-emit")]
use flick_vm_core::sandbox::WallDeadline;
use flick_vm_core::{Error, ExecutionReport, Heap, ProgramOutcome, Value};
use flick_vm_stdlib::ConsoleSink;
use flick_vm_stdlib::HostMode;

use super::flat_cold_boundary::{
    export_outcome_preserving_error, import_values_consuming, new_flat_heap_like,
};
use super::machine::Machine;
#[cfg(feature = "wasm-region-emit")]
use super::machine::SliceBudget;
use super::opcode::Prepared;

#[cfg(feature = "wasm-region-emit")]
const WALL_CHECK_ITER_CHUNK: i64 = 65_536;

/// Live native state attached to a [`Machine`] during native execution.
pub(super) struct NativeRuntime<'p> {
    #[cfg(feature = "wasm-region-emit")]
    pub(super) loops: &'p CompiledLoopTable,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) regions: &'p CompiledRegionModule,
    /// The newest unit of `regions` when its version was that.
    #[cfg(feature = "wasm-region-emit")]
    pub(super) unit: Option<Arc<Unit>>,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) version: u32,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) hook: BailoutHook,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) region_hook: RegionBailoutHook,
    #[cfg(feature = "wasm-region-emit")]
    pub(super) region_backoff: RegionBackoffTable,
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
            if !counts_for_backoff(region_hook) {
                regions.compile_now();
            }
            // it can be older than the unit, never newer
            let version = regions.version();
            Self {
                loops,
                regions,
                unit: regions.newest(),
                version,
                hook,
                region_hook,
                region_backoff: RegionBackoffTable::new(regions.is_growing()),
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
pub fn execute_prepared_native_with_hooks(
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
    let mut flat = new_flat_heap_like(heap);
    let flat_args = match import_values_consuming(heap, &mut flat, arguments) {
        Ok(args) => args,
        Err(err) => {
            let _ = flat.finish();
            return (
                ExecutionReport {
                    outcome: ProgramOutcome::Fault(err),
                    stdout: String::new(),
                    stderr: String::new(),
                },
                ExecutionCounters::default(),
            );
        }
    };
    let (k_outcome, mut counters, stdout, stderr) = {
        let mut machine = Machine::new(
            &mut flat,
            image,
            flat_args,
            fuel,
            host_mode,
            program_args,
            main_protocol,
        );
        machine.console_sink = console_sink;
        machine.native = native;
        let result = machine.start_entry().and_then(|()| machine.run());
        let outcome = machine.finish(result);
        let counters = machine.take_counters();
        (outcome, counters, machine.stdout, machine.stderr)
    };
    let outcome = export_outcome_preserving_error(&mut flat, heap, k_outcome);
    match flat.finish() {
        Ok(stats) => heap.merge_external_stats(&stats, flat.peak_live_bytes()),
        Err(_) => counters.left_objects = flat.stats().live_objects,
    }
    (
        ExecutionReport {
            outcome,
            stdout,
            stderr,
        },
        counters,
    )
}

#[cfg(feature = "wasm-region-emit")]
enum BoundCell {
    Var(FlatVal),
    Ref(FlatId),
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
                    self.heap
                        .var_set(*handle, self.execution, FlatVal::from_int(value))?;
                }
                Some((BoundCell::Ref(id), true)) => {
                    self.heap
                        .cell_write(self.execution, *id, FlatVal::from_int(value))?;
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
        let mut seen_ids: [Option<FlatId>; MAX_INPUTS] = [None; MAX_INPUTS];

        for (index, (&kind, &slot)) in compiled.inputs.iter().zip(args).enumerate() {
            let Ok(reg) = self.peek_reg(slot) else {
                return Ok(false);
            };
            match kind {
                LoopInput::Ignored => {}
                LoopInput::Int => {
                    let Some(value) = reg.as_int() else {
                        self.record_native_bailout(BailoutKind::NonIntInput);
                        return Ok(false);
                    };
                    values[index] = value;
                }
                LoopInput::Cell {
                    kind: CellKind::Var,
                    written,
                } => {
                    let Ok(ptr) = self.heap.check_ptr(reg) else {
                        self.record_native_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    };
                    if word0_kind(self.heap.word0(ptr)) != OBJ_VAR_CELL {
                        self.record_native_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    }
                    let id = FlatId::from_ptr_val(reg).expect("ptr");
                    if seen_ids[..index].iter().flatten().any(|&other| other == id) {
                        self.record_native_bailout(BailoutKind::AliasedCell);
                        return Ok(false);
                    }
                    let Ok(contents) = self.heap.var_get(reg, self.execution) else {
                        self.record_native_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    };
                    let Some(value) = contents.as_int() else {
                        let _ = self.heap.drop_val(contents);
                        self.record_native_bailout(BailoutKind::NonIntInput);
                        return Ok(false);
                    };
                    seen_ids[index] = Some(id);
                    cells[index] = Some((BoundCell::Var(reg), written));
                    values[index] = value;
                }
                LoopInput::Cell {
                    kind: CellKind::Ref,
                    written,
                } => {
                    let Ok(ptr) = self.heap.check_ptr(reg) else {
                        self.record_native_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    };
                    if word0_kind(self.heap.word0(ptr)) != OBJ_CELL {
                        self.record_native_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    }
                    let id = FlatId::from_ptr_val(reg).expect("ptr");
                    if seen_ids[..index].iter().flatten().any(|&other| other == id) {
                        self.record_native_bailout(BailoutKind::AliasedCell);
                        return Ok(false);
                    }
                    let Ok(contents) = self.heap.cell_read(self.execution, id) else {
                        self.record_native_bailout(BailoutKind::InvalidCell);
                        return Ok(false);
                    };
                    let Some(value) = contents.as_int() else {
                        let _ = self.heap.drop_val(contents);
                        self.record_native_bailout(BailoutKind::NonIntInput);
                        return Ok(false);
                    };
                    seen_ids[index] = Some(id);
                    cells[index] = Some((BoundCell::Ref(id), written));
                    values[index] = value;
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
        self.store_raw(dst, FlatVal::UNIT);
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
