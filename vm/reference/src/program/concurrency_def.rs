// Deferred, TestClock, and Seeded Random via flick_vm_kernel::deferred.

impl DeferredHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;

    fn d_heap_mut(&mut self) -> &mut Heap {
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

    fn d_interrupt_cause(&mut self, by: u64) -> Result<CauseToken, Error> {
        self.interrupt_cause(by)
    }

    fn d_store_val(&mut self, binding: Local, val: Value) -> Result<(), Error> {
        self.store(binding, val)
    }

    fn d_store_bool(&mut self, binding: Local, b: bool) -> Result<(), Error> {
        self.store(binding, Value::Bool(b))
    }

    fn d_store_unit(&mut self, binding: Local) -> Result<(), Error> {
        self.store(binding, Value::Unit)
    }

    fn d_set_failure_elected(&mut self, cause: CauseToken) {
        self.failure = Some(cause);
        self.failure_elected = true;
    }

    fn d_park_current(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn d_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: Local,
        val: Value,
    ) -> Result<(), Error> {
        self.wake_fiber_with_value(fiber, binding, val)
    }

    fn d_wake_fiber_with_failure(&mut self, fiber: usize, cause: CauseToken) -> Result<(), Error> {
        self.wake_fiber_with_failure(fiber, cause)
    }

    fn d_wake_fiber_run_task(
        &mut self,
        target: usize,
        binding: Local,
        task: Value,
    ) -> Result<(), Error> {
        fibers_wake::wake_fiber_run_task(self, target, binding, task)
    }

    fn d_await_self(&mut self, binding: Local, task: Value) -> Result<(), Error> {
        self.scratch.extend([task, Value::Unit]);
        self.await_task_fresh(Destination::Bind(binding))
    }

    fn d_await_restore_random(
        &mut self,
        task: Value,
        previous: Option<usize>,
        rng_id: usize,
        binding: Local,
    ) -> Result<(), Error> {
        self.scratch.extend([task, Value::Unit]);
        self.await_task_fresh(Destination::RestoreRandom {
            previous,
            rng_id,
            binding,
        })
    }
}

impl Machine<'_, '_> {
    fn deferred_intrinsic(&mut self, op: AsyncIntrinsic, binding: Local) -> Result<(), Error> {
        let mut args = mem::take(&mut self.scratch);
        let res = deferred::exec_deferred_intrinsic(self, op, &mut args, binding);
        if !args.is_empty() {
            if res.is_ok() {
                self.heap.drop_values(args)?;
            } else {
                self.scratch.extend(args);
            }
        }
        res
    }

    fn exec_test_clock_adjust(&mut self, binding: Local) -> Result<(), Error> {
        let dur = self.scratch.pop().expect("duration");
        deferred::exec_test_clock_adjust(self, dur, binding)
    }

    fn exec_test_clock_set_time(&mut self, binding: Local) -> Result<(), Error> {
        let ms_val = self.scratch.pop().expect("target ms");
        deferred::exec_test_clock_set_time(self, ms_val, binding)
    }

    fn exec_random_with_seed(&mut self, binding: Local) -> Result<(), Error> {
        let task = self.scratch.pop().expect("task");
        let seed_val = self.scratch.pop().expect("seed");
        deferred::exec_random_with_seed(self, seed_val, task, binding)
    }
}
