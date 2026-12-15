// Structured concurrency coordinators via flick_vm_kernel::{coords, coords_done}.

impl CoordHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;

    fn c_execution(&self) -> usize {
        self.execution
    }

    fn c_heap(&self) -> &Heap {
        self.heap
    }

    fn c_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn c_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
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

    fn c_fiber_id_of(&self, val: &Value) -> Result<usize, Error> {
        self.fiber_id_of(val)
    }

    fn c_fiber_outcome_to_exit(&mut self, fid: usize) -> Result<Value, Error> {
        self.fiber_outcome_to_exit(fid)
    }

    fn c_check_active_interrupt(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn c_snapshot_active_services(&mut self) -> Result<Vec<Value>, Error> {
        self.snapshot_active_services()
    }

    fn c_snapshot_fiber_refs(&mut self) -> Result<flick_vm_core::StringMap<Value>, Error> {
        self.snapshot_fiber_refs()
    }

    fn c_fiber_services_for_spawn(&mut self, fid: usize) -> Result<Vec<Value>, Error> {
        self.fiber_services_for_spawn(fid)
    }

    fn c_fiber_refs_for_spawn(&mut self, fid: usize) -> Result<flick_vm_core::StringMap<Value>, Error> {
        self.fiber_refs_for_spawn(fid)
    }

    fn c_fiber_evidence(&self, fid: usize) -> Option<OwnerEvidence> {
        self.fiber_evidence(fid)
    }

    fn c_spawn_raw_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        task: Value,
        services: Vec<Value>,
        fiber_refs: flick_vm_core::StringMap<Value>,
        mask_depth: usize,
    ) -> Result<usize, Error> {
        self.spawn_raw_fiber(owner, evidence, task, services, fiber_refs, mask_depth)
    }

    fn c_request_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error> {
        self.request_interrupt(fiber, by)
    }

    fn c_interrupt_cause(&mut self, by: u64) -> Result<CauseToken, Error> {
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

    fn c_store_val(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn c_store_unit(&mut self, binding: Local) -> Result<(), Error> {
        self.store(binding, Value::Unit)
    }

    fn c_set_failure_elected(&mut self, cause: CauseToken) {
        self.failure = Some(cause);
        self.failure_elected = true;
    }

    fn c_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error> {
        self.raise_defect(defect)
    }

    fn c_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: Local,
        val: Value,
    ) -> Result<(), Error> {
        self.wake_fiber_with_value(fiber, binding, val)
    }

    fn c_wake_fiber_with_failure(&mut self, fiber: usize, cause: CauseToken) -> Result<(), Error> {
        self.wake_fiber_with_failure(fiber, cause)
    }

    fn c_wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        val: Value,
    ) -> Result<(), Error> {
        self.wake_fiber_build_value(fiber, target, val)
    }

    fn c_wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        cause: CauseToken,
    ) -> Result<(), Error> {
        self.wake_fiber_build_failure(fiber, target, cause)
    }

    fn c_wake_fiber_run_task(
        &mut self,
        target: usize,
        binding: Local,
        task: Value,
    ) -> Result<(), Error> {
        fibers_wake::wake_fiber_run_task(self, target, binding, task)
    }

    fn c_wake_owner_closer(&mut self, owner: usize) {
        self.wake_owner_closer(owner);
    }
}

impl Machine<'_, '_> {
    fn alloc_coord_id(&mut self) -> usize {
        coords::alloc_coord_id(self)
    }

    fn on_coord_child_done(
        &mut self,
        coord_id: usize,
        index: usize,
        child_id: usize,
    ) -> Result<(), Error> {
        coords_done::on_coord_child_done(self, coord_id, index, child_id)
    }
}
