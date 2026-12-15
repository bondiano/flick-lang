//! Engine adapters for `flick-vm-kernel` fiber groups, join/await, and structured stop.

use std::mem;

use flick_core::ir::memory::AsyncIntrinsic;
use flick_vm_core::Error;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
use flick_vm_kernel::fiber_groups::{FiberGroupHost, exec_fiber_group_intrinsic};
use flick_vm_kernel::fiber_groups_stop::{on_group_child_done, stop_fiber_group_for_close};

use super::machine::{
    CoordState, FiberGroupState, FiberRecord, Machine, OwnerEvidence, OwnerState, ParkReason,
};

impl FiberGroupHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;

    fn g_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn g_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn g_heap_and_fuel_mut(&mut self) -> (&mut FlatHeap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn g_execution(&self) -> usize {
        self.execution
    }

    fn g_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn g_current_owner(&self) -> usize {
        self.current_owner
    }

    fn g_owners(&self) -> &[OwnerState] {
        &self.owners
    }

    fn g_owners_mut(&mut self) -> &mut [OwnerState] {
        &mut self.owners
    }

    fn g_groups(&self) -> &flick_vm_core::IdMap<FiberGroupState> {
        &self.fiber_groups
    }

    fn g_groups_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberGroupState> {
        &mut self.fiber_groups
    }

    fn g_next_group_mut(&mut self) -> &mut usize {
        &mut self.next_group
    }

    fn g_fiber_table(&self) -> &flick_vm_core::IdMap<FiberRecord> {
        &self.fiber_table
    }

    fn g_fiber_table_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberRecord> {
        &mut self.fiber_table
    }

    fn g_coords_mut(&mut self) -> &mut flick_vm_core::IdMap<CoordState> {
        &mut self.coords
    }

    fn g_alloc_fiber_id(&mut self) -> usize {
        self.alloc_fiber_id()
    }

    fn g_alloc_coord_id(&mut self) -> usize {
        self.alloc_coord_id()
    }

    fn g_fiber_id_of(&self, val: &FlatVal) -> Result<usize, Error> {
        self.fiber_id_of(*val)
    }

    fn g_interrupt_cause(&mut self, by: u64) -> Result<FlatCause, Error> {
        self.interrupt_cause(by)
    }

    fn g_request_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error> {
        self.request_interrupt(fiber, by)
    }

    fn g_snapshot_active_services(&mut self) -> Result<Vec<FlatVal>, Error> {
        self.snapshot_active_services()
    }

    fn g_snapshot_fiber_refs(&mut self) -> Result<flick_vm_core::StringMap<FlatVal>, Error> {
        self.snapshot_fiber_refs()
    }

    fn g_spawn_raw_fiber(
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

    fn g_park_current(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn g_yield_current(&mut self, preferred: Option<usize>) -> Result<(), Error> {
        self.yield_current(preferred)
    }

    fn g_store_val(&mut self, binding: usize, val: FlatVal) -> Result<(), Error> {
        self.store_value(binding, val)
    }

    fn g_store_bool(&mut self, binding: usize, b: bool) -> Result<(), Error> {
        self.store_reg(binding, FlatVal::from_bool(b))
    }

    fn g_store_int(&mut self, binding: usize, n: i32) -> Result<(), Error> {
        self.store_reg(binding, FlatVal::from_int(n))
    }

    fn g_store_unit(&mut self, binding: usize) -> Result<(), Error> {
        self.store_reg(binding, FlatVal::UNIT)
    }

    fn g_set_failure_elected(&mut self, cause: FlatCause) {
        self.attn.set_failure(cause);
        self.failure_elected = true;
    }

    fn g_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: usize,
        val: FlatVal,
    ) -> Result<(), Error> {
        self.wake_fiber_with_value(fiber, binding, val)
    }

    fn g_wake_fiber_with_failure(&mut self, fiber: usize, cause: FlatCause) -> Result<(), Error> {
        self.wake_fiber_with_failure(fiber, cause)
    }
}

impl Machine<'_, '_> {
    pub(super) fn fiber_group_intrinsic(
        &mut self,
        op: AsyncIntrinsic,
        dst: usize,
    ) -> Result<(), Error> {
        let mut args = mem::take(&mut self.scratch);
        let res = exec_fiber_group_intrinsic(self, op, &mut args, dst);
        if !args.is_empty() {
            if res.is_ok() {
                self.heap.drop_values(args)?;
            } else {
                self.scratch.extend(args);
            }
        }
        res
    }

    pub(super) fn stop_fiber_group_for_close(
        &mut self,
        group_id: usize,
        closer_owner: usize,
    ) -> Result<Option<usize>, Error> {
        stop_fiber_group_for_close(self, group_id, closer_owner)
    }

    pub(super) fn on_group_child_done(
        &mut self,
        group_id: usize,
        entry_id: usize,
        child_fiber: usize,
    ) -> Result<(), Error> {
        on_group_child_done(self, group_id, entry_id, child_fiber)
    }
}
