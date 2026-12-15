//! Engine adapters for `flick-vm-kernel` coordinators, races, deferreds, test clocks, and RNG.

use std::mem;

use flick_core::ir::memory::AsyncIntrinsic;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
use flick_vm_core::{DefectSpec, Error};
use flick_vm_kernel::coords::{
    CoordHost, alloc_coord_id, exec_fiber_all, exec_fiber_interrupt_all,
    exec_parallel_race_intrinsic,
};
use flick_vm_kernel::coords_done::{cleanup_coords_and_groups, on_coord_child_done};
use flick_vm_kernel::deferred::{
    DeferredHost, exec_deferred_intrinsic, exec_random_with_seed, exec_test_clock_adjust,
    exec_test_clock_set_time,
};
use flick_vm_kernel::fibers::{duplicate_service_reps, snapshot_fiber_refs};
use flick_vm_kernel::fibers_wake::wake_fiber_run_task;
use flick_vm_kernel::race::{interrupt_coord_parent, on_timeout_timer};
use flick_vm_stdlib::primitives;

use super::machine::{
    AllMode, ColdEnd, CoordState, DeferredState, End, FiberRecord, Finalizer, LayerBuildTarget,
    Machine, OwnerEvidence, ParkReason, Provider, TestClockAdvance, TimerAction,
};

impl CoordHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;

    fn c_execution(&self) -> usize {
        self.execution
    }

    fn c_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn c_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn c_heap_and_fuel_mut(&mut self) -> (&mut FlatHeap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn c_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn c_current_owner(&self) -> usize {
        self.current_owner
    }

    fn c_current_evidence(&self) -> Option<OwnerEvidence> {
        self.current_evidence
    }

    fn c_owners_add_finalizer_close_child(&mut self, parent_owner: usize, child_owner: usize) {
        self.owners[parent_owner]
            .finalizers
            .push(Finalizer::CloseChildOwner(child_owner));
    }

    fn c_coords_mut(&mut self) -> &mut flick_vm_core::IdMap<CoordState> {
        &mut self.coords
    }

    fn c_next_coord_mut(&mut self) -> &mut usize {
        &mut self.next_coord
    }

    fn c_fiber_table(&self) -> &flick_vm_core::IdMap<FiberRecord> {
        &self.fiber_table
    }

    fn c_fiber_table_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberRecord> {
        &mut self.fiber_table
    }

    fn c_fiber_id_of(&self, val: &FlatVal) -> Result<usize, Error> {
        self.fiber_id_of(*val)
    }

    fn c_fiber_outcome_to_exit(&mut self, fid: usize) -> Result<FlatVal, Error> {
        self.fiber_outcome_to_exit(fid)
    }

    fn c_check_active_interrupt(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn c_snapshot_active_services(&mut self) -> Result<Vec<FlatVal>, Error> {
        self.snapshot_active_services()
    }

    fn c_snapshot_fiber_refs(&mut self) -> Result<flick_vm_core::StringMap<FlatVal>, Error> {
        self.snapshot_fiber_refs()
    }

    fn c_fiber_services_for_spawn(&mut self, fid: usize) -> Result<Vec<FlatVal>, Error> {
        self.fiber_services_for_spawn(fid)
    }

    fn c_fiber_refs_for_spawn(
        &mut self,
        fid: usize,
    ) -> Result<flick_vm_core::StringMap<FlatVal>, Error> {
        self.fiber_refs_for_spawn(fid)
    }

    fn c_fiber_evidence(&self, fid: usize) -> Option<OwnerEvidence> {
        self.fiber_evidence(fid)
    }

    fn c_spawn_raw_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        task: FlatVal,
        services: Vec<FlatVal>,
        fiber_refs: flick_vm_core::StringMap<FlatVal>,
        mask_depth: usize,
    ) -> Result<usize, Error> {
        self.spawn_raw_fiber(owner, evidence, task, services, fiber_refs, mask_depth)
    }

    fn c_request_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error> {
        self.request_interrupt(fiber, by)
    }

    fn c_interrupt_cause(&mut self, by: u64) -> Result<FlatCause, Error> {
        self.interrupt_cause(by)
    }

    fn c_register_timer(&mut self, delay_ns: u64, action: TimerAction) -> usize {
        self.register_timer(delay_ns, action)
    }

    fn c_cancel_timer(&mut self, timer_id: usize) {
        self.cancel_timer(timer_id);
    }

    fn c_park_current(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn c_store_val(&mut self, binding: usize, val: FlatVal) -> Result<(), Error> {
        self.store_value(binding, val)
    }

    fn c_store_unit(&mut self, binding: usize) -> Result<(), Error> {
        self.store_reg(binding, FlatVal::UNIT)
    }

    fn c_set_failure_elected(&mut self, cause: FlatCause) {
        self.attn.set_failure(cause);
        self.failure_elected = true;
    }

    fn c_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error> {
        self.raise_defect(defect)
    }

    fn c_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: usize,
        val: FlatVal,
    ) -> Result<(), Error> {
        self.wake_fiber_with_value(fiber, binding, val)
    }

    fn c_wake_fiber_with_failure(&mut self, fiber: usize, cause: FlatCause) -> Result<(), Error> {
        self.wake_fiber_with_failure(fiber, cause)
    }

    fn c_wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        val: FlatVal,
    ) -> Result<(), Error> {
        self.wake_fiber_build_value(fiber, target, val)
    }

    fn c_wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        cause: FlatCause,
    ) -> Result<(), Error> {
        self.wake_fiber_build_failure(fiber, target, cause)
    }

    fn c_wake_fiber_run_task(
        &mut self,
        target: usize,
        binding: usize,
        task: FlatVal,
    ) -> Result<(), Error> {
        wake_fiber_run_task(self, target, binding, task)
    }

    fn c_wake_owner_closer(&mut self, owner: usize) {
        self.wake_owner_closer(owner);
    }
}

impl DeferredHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;

    fn d_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn d_execution(&self) -> usize {
        self.execution
    }

    fn d_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn d_deferreds_mut(&mut self) -> &mut flick_vm_core::IdMap<DeferredState> {
        &mut self.deferreds
    }

    fn d_next_deferred_mut(&mut self) -> &mut usize {
        &mut self.next_deferred
    }

    fn d_virtual_now_mut(&mut self) -> &mut u64 {
        &mut self.virtual_now_ns
    }

    fn d_test_clock_mode(&self) -> bool {
        self.test_clock_mode
    }

    fn d_test_clock_waiter_mut(&mut self) -> &mut Option<TestClockAdvance> {
        &mut self.test_clock_waiter
    }

    fn d_next_rng_mut(&mut self) -> &mut usize {
        &mut self.next_rng
    }

    fn d_isaac_rngs_mut(&mut self) -> &mut flick_vm_core::IdMap<primitives::IsaacRng> {
        &mut self.isaac_rngs
    }

    fn d_seeded_random_mut(&mut self) -> &mut Option<usize> {
        &mut self.seeded_random
    }

    fn d_check_active_interrupt(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn d_interrupt_cause(&mut self, by: u64) -> Result<FlatCause, Error> {
        self.interrupt_cause(by)
    }

    fn d_store_val(&mut self, binding: usize, val: FlatVal) -> Result<(), Error> {
        self.store_value(binding, val)
    }

    fn d_store_bool(&mut self, binding: usize, b: bool) -> Result<(), Error> {
        self.store_reg(binding, FlatVal::from_bool(b))
    }

    fn d_store_unit(&mut self, binding: usize) -> Result<(), Error> {
        self.store_reg(binding, FlatVal::UNIT)
    }

    fn d_set_failure_elected(&mut self, cause: FlatCause) {
        self.attn.set_failure(cause);
        self.failure_elected = true;
    }

    fn d_park_current(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn d_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: usize,
        val: FlatVal,
    ) -> Result<(), Error> {
        self.wake_fiber_with_value(fiber, binding, val)
    }

    fn d_wake_fiber_with_failure(&mut self, fiber: usize, cause: FlatCause) -> Result<(), Error> {
        self.wake_fiber_with_failure(fiber, cause)
    }

    fn d_wake_fiber_run_task(
        &mut self,
        target: usize,
        binding: usize,
        task: FlatVal,
    ) -> Result<(), Error> {
        wake_fiber_run_task(self, target, binding, task)
    }

    fn d_await_self(&mut self, binding: usize, task: FlatVal) -> Result<(), Error> {
        self.await_task_reg(task, End::Store(binding))
    }

    fn d_await_restore_random(
        &mut self,
        task: FlatVal,
        previous: Option<usize>,
        rng_id: usize,
        binding: usize,
    ) -> Result<(), Error> {
        self.await_task_reg(
            task,
            End::cold(ColdEnd::RestoreRandom {
                previous,
                rng_id,
                dst: binding,
            }),
        )
    }
}

impl Machine<'_, '_> {
    pub(super) fn alloc_coord_id(&mut self) -> usize {
        alloc_coord_id(self)
    }

    pub(super) fn parallel_race_intrinsic(
        &mut self,
        op: AsyncIntrinsic,
        dst: usize,
    ) -> Result<(), Error> {
        let mut args = mem::take(&mut self.scratch);
        let res = exec_parallel_race_intrinsic(self, op, &mut args, dst);
        if !args.is_empty() {
            if res.is_ok() {
                self.heap.drop_values(args)?;
            } else {
                self.scratch.extend(args);
            }
        }
        res
    }

    pub(super) fn exec_fiber_all(&mut self, mode: AllMode, dst: usize) -> Result<(), Error> {
        let list_val = self.scratch.pop().expect("fiber_all list");
        exec_fiber_all(self, mode, list_val, dst)
    }

    pub(super) fn exec_fiber_interrupt_all(
        &mut self,
        by: Option<u64>,
        dst: usize,
    ) -> Result<(), Error> {
        let list_val = self.scratch.pop().expect("interrupt_all list");
        exec_fiber_interrupt_all(self, list_val, by, dst)
    }

    pub(super) fn on_coord_child_done(
        &mut self,
        coord_id: usize,
        idx: usize,
        child_fiber: usize,
    ) -> Result<(), Error> {
        on_coord_child_done(self, coord_id, idx, child_fiber)
    }

    pub(super) fn on_timeout_timer(&mut self, coord_id: usize) -> Result<(), Error> {
        on_timeout_timer(self, coord_id)
    }

    pub(super) fn interrupt_coord_parent(
        &mut self,
        coord_id: usize,
        parent: usize,
        by: u64,
    ) -> Result<(), Error> {
        interrupt_coord_parent(self, coord_id, parent, by)
    }

    pub(super) fn deferred_intrinsic(
        &mut self,
        op: AsyncIntrinsic,
        dst: usize,
    ) -> Result<(), Error> {
        let mut args = mem::take(&mut self.scratch);
        let res = exec_deferred_intrinsic(self, op, &mut args, dst);
        if !args.is_empty() {
            if res.is_ok() {
                self.heap.drop_values(args)?;
            } else {
                self.scratch.extend(args);
            }
        }
        res
    }

    pub(super) fn exec_test_clock_adjust(&mut self, dst: usize) -> Result<(), Error> {
        let delta_val = self.scratch.pop().expect("clock_adjust delta");
        exec_test_clock_adjust(self, delta_val, dst)
    }

    pub(super) fn exec_test_clock_set_time(&mut self, dst: usize) -> Result<(), Error> {
        let target_val = self.scratch.pop().expect("clock_set_time target");
        exec_test_clock_set_time(self, target_val, dst)
    }

    pub(super) fn exec_random_with_seed(&mut self, dst: usize) -> Result<(), Error> {
        let task = self.scratch.pop().expect("with_seed task");
        let seed_val = self.scratch.pop().expect("with_seed seed");
        exec_random_with_seed(self, seed_val, task, dst)
    }

    pub(super) fn fiber_services_for_spawn(&mut self, fid: usize) -> Result<Vec<FlatVal>, Error> {
        if fid == self.active_fiber {
            return self.snapshot_active_services();
        }
        let Some(ctx) = self.parked_fibers.get(&fid) else {
            return Ok(Vec::new());
        };
        let mut reps = Vec::new();
        for frame in ctx.frames.iter().rev() {
            Self::collect_end_services_rep(&frame.end, &self.providers, &mut reps);
        }
        reps.extend(ctx.inherited_services.iter().copied());
        duplicate_service_reps(self.heap, reps)
    }

    fn collect_end_services_rep(
        end: &End,
        providers: &flick_vm_core::IdMap<Provider>,
        reps: &mut Vec<FlatVal>,
    ) {
        match end {
            End::LayerRun { provider, .. } => {
                if let Some(p) = providers.get(provider) {
                    reps.push(p.layer);
                }
            }
            End::CachedComplete { next, .. } => {
                Self::collect_end_services_rep(next, providers, reps);
            }
            End::Cold(cold) => match cold.as_ref() {
                ColdEnd::ProvideContext { context, .. } => {
                    reps.push(*context);
                }
                ColdEnd::WithServices { services, next } => {
                    reps.extend(services.iter().copied());
                    Self::collect_end_services_rep(next, providers, reps);
                }
                ColdEnd::RestoreMask { next, .. } => {
                    Self::collect_end_services_rep(next, providers, reps);
                }
                _ => {}
            },
            _ => {}
        }
    }

    pub(super) fn fiber_refs_for_spawn(
        &mut self,
        fid: usize,
    ) -> Result<flick_vm_core::StringMap<FlatVal>, Error> {
        if fid == self.active_fiber {
            return self.snapshot_fiber_refs();
        }
        let Some(ctx) = self.parked_fibers.get(&fid) else {
            return Ok(flick_vm_core::StringMap::new());
        };
        snapshot_fiber_refs(self.heap, &ctx.fiber_refs)
    }

    pub(super) fn fiber_evidence(&self, fid: usize) -> Option<OwnerEvidence> {
        if fid == self.active_fiber {
            return self.current_evidence;
        }
        self.parked_fibers
            .get(&fid)
            .and_then(|c| c.current_evidence)
    }

    pub(super) fn cleanup_coords_and_groups(&mut self, roots: &mut Vec<FlatVal>) {
        cleanup_coords_and_groups(
            self.heap,
            &mut self.deferreds,
            &mut self.cached_cells,
            &mut self.coords,
            &mut self.fiber_groups,
            roots,
        );
    }
}
