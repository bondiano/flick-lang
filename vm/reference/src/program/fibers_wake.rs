// Fiber parking, yielding, interruption, and wakeup helpers via flick_vm_kernel::fibers_wake.

impl FiberWakeHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;

    fn w_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn w_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn w_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn w_mask_depth(&self) -> usize {
        self.mask_depth
    }

    fn w_has_failure_or_discard(&self) -> bool {
        self.failure.is_some() || self.discard.is_some()
    }

    fn w_active_interrupt_requested(&self) -> Option<u64> {
        self.interrupt_requested
    }

    fn w_request_active_interrupt_and_is_masked(&mut self, by: u64) -> bool {
        self.interrupt_requested.get_or_insert(by);
        self.mask_depth > 0
    }

    fn w_request_parked_interrupt_and_is_masked(&mut self, target: usize, by: u64) -> bool {
        if let Some(ctx) = self.parked_fibers.get_mut(&target) {
            ctx.interrupt_requested.get_or_insert(by);
            ctx.mask_depth > 0
        } else {
            false
        }
    }

    fn w_run_queue_mut(&mut self) -> &mut VecDeque<usize> {
        &mut self.run_queue
    }

    fn w_fiber_table(&self) -> &flick_vm_core::IdMap<FiberRecord> {
        &self.fiber_table
    }

    fn w_fiber_table_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberRecord> {
        &mut self.fiber_table
    }

    fn w_owners_mut(&mut self) -> &mut [OwnerState] {
        &mut self.owners
    }

    fn w_lazy_waiters_remove_fiber(&mut self, lazy_id: ObjectId, target: usize) {
        if let Some(waiters) = self.lazy_waiters.get_mut(&lazy_id) {
            waiters.retain(|(fid, _)| *fid != target);
        }
    }

    fn w_schedule_next(&mut self, active_finished: bool) -> Result<(), Error> {
        self.schedule_next(active_finished)
    }

    fn w_interrupt_coord_parent(
        &mut self,
        coord_id: usize,
        parent: usize,
        by: u64,
    ) -> Result<(), Error> {
        self.interrupt_coord_parent(coord_id, parent, by)
    }

    fn w_cancel_timer(&mut self, timer_id: usize) {
        self.cancel_timer(timer_id);
    }

    fn w_cancel_foreign_call(&mut self, call_id: u64) -> Result<(), Error> {
        self.cancel_foreign_call(call_id)
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn w_cancel_host_task(&mut self, id: u64) -> Result<(), Error> {
        self.cancel_pending_host_task(id)
    }

    fn w_store_active_value(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn w_store_parked_value(
        &mut self,
        target: usize,
        binding: Local,
        val: Value,
    ) -> Result<(), Error> {
        let caller = self.active_fiber;
        self.switch_to_fiber(target);
        let res = self.store(binding, val);
        self.switch_to_fiber(caller);
        res
    }

    fn w_set_active_top(&mut self, val: Value) {
        self.top = Some(val);
    }

    fn w_set_parked_top(&mut self, target: usize, val: Value) -> Result<(), Error> {
        let Some(ctx) = self.parked_fibers.get_mut(&target) else {
            return self.heap.drop_value(val);
        };
        ctx.top = Some(val);
        Ok(())
    }

    fn w_set_active_failure(&mut self, cause: CauseToken) -> Result<(), Error> {
        if let Some(prev) = self.failure.replace(cause) {
            self.heap.drop_cause(prev)?;
        }
        self.failure_elected = true;
        Ok(())
    }

    fn w_set_parked_failure(&mut self, target: usize, cause: CauseToken) -> Result<(), Error> {
        let Some(ctx) = self.parked_fibers.get_mut(&target) else {
            return self.heap.drop_cause(cause);
        };
        if let Some(prev) = ctx.failure.replace(cause) {
            self.heap.drop_cause(prev)?;
        }
        ctx.failure_elected = true;
        Ok(())
    }

    fn w_set_active_provide_result(&mut self, res: PendingProvideResult) {
        self.pending_provide_result = Some(res);
    }

    fn w_set_parked_provide_result(
        &mut self,
        target: usize,
        res: PendingProvideResult,
    ) -> Option<PendingProvideResult> {
        match self.parked_fibers.get_mut(&target) {
            Some(ctx) => {
                ctx.pending_provide_result = Some(res);
                None
            }
            None => Some(res),
        }
    }

    fn w_set_active_resume_close(&mut self, owner: usize) {
        self.pending_resume_close = Some(owner);
    }

    fn w_set_parked_resume_close(&mut self, target: usize, owner: usize) -> bool {
        if let Some(ctx) = self.parked_fibers.get_mut(&target) {
            ctx.pending_resume_close = Some(owner);
            true
        } else {
            false
        }
    }

    fn w_switch_to_fiber(&mut self, target: usize) {
        self.switch_to_fiber(target);
    }

    fn w_await_task_top_or_binding(&mut self, binding: Local, task: Value) -> Result<(), Error> {
        self.scratch.push(task);
        self.scratch.push(Value::Unit);
        self.await_task_fresh(Destination::Bind(binding))
    }
}

impl Machine<'_, '_> {
    fn park_current(&mut self, reason: ParkReason) -> Result<(), Error> {
        fibers_wake::park_current(self, reason)
    }

    fn yield_current(&mut self, front_child: Option<usize>) -> Result<(), Error> {
        fibers_wake::yield_current(self, front_child)
    }

    fn check_active_interrupt(&mut self) -> Result<bool, Error> {
        fibers_wake::check_active_interrupt(self)
    }

    fn interrupt_cause(&mut self, by: u64) -> Result<CauseToken, Error> {
        fibers_wake::interrupt_cause(self, by)
    }

    fn request_interrupt(&mut self, target: usize, by: u64) -> Result<(), Error> {
        fibers_wake::request_interrupt(self, target, by)
    }

    fn wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: Local,
        val: Value,
    ) -> Result<(), Error> {
        fibers_wake::wake_fiber_with_value(self, fiber, binding, val)
    }

    fn wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        val: Value,
    ) -> Result<(), Error> {
        fibers_wake::wake_fiber_build_value(self, fiber, target, val)
    }

    fn wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        cause: CauseToken,
    ) -> Result<(), Error> {
        fibers_wake::wake_fiber_build_failure(self, fiber, target, cause)
    }

    fn wake_fiber_with_failure(
        &mut self,
        target: usize,
        cause: CauseToken,
    ) -> Result<(), Error> {
        fibers_wake::wake_fiber_with_failure(self, target, cause)
    }

    fn wake_owner_closer(&mut self, owner: usize) {
        fibers_wake::wake_owner_closer(self, owner);
    }
}
