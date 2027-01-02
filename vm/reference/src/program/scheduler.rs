// Cooperative scheduler loop, timers, TestClock stepping, child completion, and async cleanup.

/// Maximum single OS sleep slice while waiting on a live host timer so
/// external interrupts, sandbox wall deadlines, and bridge events wake
/// the scheduler promptly.
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
const LIVE_TIMER_POLL_SLICE_NS: u64 = 1_000_000;

impl SchedulerHost for Machine<'_, '_> {
    type Id = ObjectId;
    type Val = Value;
    type Cause = CauseToken;
    type Heap = Heap;
    type Binding = Local;
    type FiberCtx = FiberContext;

    fn s_execution(&self) -> usize {
        self.execution
    }

    fn s_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn s_set_active_fiber(&mut self, fid: usize) {
        self.active_fiber = fid;
    }

    fn s_quantum_mut(&mut self) -> &mut u32 {
        &mut self.quantum
    }

    fn s_virtual_now_ns(&self) -> u64 {
        self.virtual_now_ns
    }

    fn s_virtual_now_ns_mut(&mut self) -> &mut u64 {
        &mut self.virtual_now_ns
    }

    fn s_next_timer_mut(&mut self) -> &mut usize {
        &mut self.next_timer
    }

    fn s_timers_mut(&mut self) -> &mut flick_vm_core::KeyedSlab<(u64, usize), TimerEntry> {
        &mut self.timers
    }

    fn s_run_queue_mut(&mut self) -> &mut VecDeque<usize> {
        &mut self.run_queue
    }

    fn s_parked_fibers_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberContext> {
        &mut self.parked_fibers
    }

    fn s_fiber_table(&self) -> &flick_vm_core::IdMap<FiberRecord> {
        &self.fiber_table
    }

    fn s_fiber_table_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberRecord> {
        &mut self.fiber_table
    }

    fn s_owners_mut(&mut self) -> &mut [OwnerState] {
        &mut self.owners
    }

    fn s_root_defects_mut(&mut self) -> &mut Vec<CauseToken> {
        &mut self.root_defects
    }

    fn s_test_clock_waiter_mut(&mut self) -> &mut Option<TestClockAdvance> {
        &mut self.test_clock_waiter
    }

    fn s_fiber_refs(&self) -> &flick_vm_core::StringMap<Value> {
        &self.fiber_refs
    }

    fn s_heap(&self) -> &Heap {
        self.heap
    }

    fn s_heap_mut(&mut self) -> &mut Heap {
        self.heap
    }

    fn s_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn s_owner_evidence(&self, owner: usize) -> OwnerEvidence {
        OwnerEvidence::from_owner(&self.owner_handle(owner))
    }

    fn s_is_sync_task_active(&self) -> bool {
        self.foreign.sync_task_fiber.is_some()
    }

    fn s_interrupt_requested(&self) -> Option<u64> {
        self.interrupt_requested
    }

    fn s_has_modify_or_global_frame(&self) -> bool {
        self.frames.iter().any(|frame| {
            matches!(
                frame.destination,
                Destination::Modify { .. } | Destination::Initialize { .. }
            )
        })
    }

    fn s_check_active_interrupt(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn s_end_first_turn(&mut self) -> Result<(), Error> {
        fibers_wake::end_first_turn(self, self.active_fiber)
    }

    fn s_deliver_host_interrupt(&mut self) -> Result<bool, Error> {
        Ok(false)
    }

    fn s_await_host_interrupt(&mut self) -> Result<bool, Error> {
        Ok(false)
    }

    fn s_sync_live_clock(&mut self) -> u64 {
        self.sync_live_clock()
    }

    fn s_uses_live_clock(&self) -> bool {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.uses_live_clock()
        }
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        {
            false
        }
    }

    fn s_wait_and_fire_live_timer(&mut self) -> Result<bool, Error> {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.wait_and_fire_live_timer()
        }
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        {
            Ok(false)
        }
    }

    fn s_yield_on_idle_active(&self) -> bool {
        self.yield_on_idle
    }

    fn s_test_clock_mode(&self) -> bool {
        self.test_clock_mode
    }

    fn s_has_pending_foreign_work(&self) -> bool {
        self.has_pending_foreign_work()
    }

    fn s_has_pending_host_tasks(&self) -> bool {
        self.has_pending_host_tasks()
    }

    fn s_try_poll_host_tasks_nonblocking(&mut self) -> Result<bool, Error> {
        self.poll_host_tasks_nonblocking()
    }

    fn s_wait_host_tasks_or_timer(&mut self) -> Result<bool, Error> {
        self.wait_host_tasks_or_timer()
    }

    fn s_try_poll_bridge_nonblocking(&mut self) -> Result<bool, Error> {
        self.try_poll_bridge_nonblocking()
    }

    fn s_poll_bridge_with_timer_budget(&mut self) -> Result<bool, Error> {
        self.poll_bridge_with_timer_budget()
    }

    fn s_poll_bridge_once(&mut self) -> Result<(), Error> {
        self.poll_bridge_once()
    }

    fn s_set_idle_yield(&mut self, active_finished: bool) {
        self.idle_yield = Some(active_finished);
    }

    fn s_swap_and_drain_parked(&mut self, mut next_ctx: FiberContext) -> Result<(), Error> {
        self.swap_fiber_context(&mut next_ctx);
        let mut roots = Vec::new();
        self.drain_fiber_ctx_roots(next_ctx, &mut roots);
        self.heap.drop_values(roots)
    }

    fn s_switch_to_fiber(&mut self, next_id: usize) {
        self.switch_to_fiber(next_id);
    }

    fn s_wake_fiber_with_value(
        &mut self,
        fib: usize,
        binding: Local,
        val: Value,
    ) -> Result<(), Error> {
        self.wake_fiber_with_value(fib, binding, val)
    }

    fn s_wake_fiber_with_failure(&mut self, fib: usize, cause: CauseToken) -> Result<(), Error> {
        self.wake_fiber_with_failure(fib, cause)
    }

    fn s_wake_owner_closer(&mut self, owner: usize) {
        self.wake_owner_closer(owner);
    }

    fn s_on_timeout_timer(&mut self, coord_id: usize) -> Result<(), Error> {
        self.on_timeout_timer(coord_id)
    }

    fn s_on_group_child_done(
        &mut self,
        group_id: usize,
        entry_key: usize,
        fid: usize,
    ) -> Result<(), Error> {
        self.on_group_child_done(group_id, entry_key, fid)
    }

    fn s_on_coord_child_done(
        &mut self,
        coord_id: usize,
        idx: usize,
        fid: usize,
    ) -> Result<(), Error> {
        self.on_coord_child_done(coord_id, idx, fid)
    }

    fn s_on_pending_host_cb(&mut self, fid: usize) -> Result<(), Error> {
        if let Some(req_id) = self.foreign.pending_host_cbs.remove(&fid) {
            self.send_async_cb_return(req_id, fid)?;
        }
        Ok(())
    }

    fn s_debug_fiber_ended(&mut self, fid: usize) {
        if let Some(run) = &mut self.debug {
            run.fiber_ended(fid);
        }
    }

    fn s_spawn_supervisor_fiber(
        &mut self,
        owner: usize,
        evidence: OwnerEvidence,
        callback: Value,
        cause_val: Value,
        services: Vec<Value>,
    ) -> Result<usize, Error> {
        self.spawn_applied_fiber(owner, Some(evidence), callback, cause_val, services, 1)
    }
}

impl Machine<'_, '_> {
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    fn uses_live_clock(&self) -> bool {
        self.host_mode == HostMode::LiveOs && !self.test_clock_mode
    }

    fn sync_live_clock(&mut self) -> u64 {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        if self.uses_live_clock() {
            let elapsed_ns = u64::try_from(self.host_services.monotonic_start.elapsed().as_nanos())
                .unwrap_or(u64::MAX);
            let live_ns = DEFAULT_VIRTUAL_NOW_NS.saturating_add(elapsed_ns);
            if live_ns > self.virtual_now_ns {
                self.virtual_now_ns = live_ns;
            }
        }
        self.virtual_now_ns
    }

    fn has_pending_host_tasks(&self) -> bool {
        !self.pending_host_tasks.is_empty()
    }

    fn cancel_pending_host_task(&mut self, task_id: u64) -> Result<(), Error> {
        self.host_services.wake_hub().cancel(task_id);
        if let Some(pending) = self.pending_host_tasks.remove(&task_id) {
            #[cfg(not(target_arch = "wasm32"))]
            self.tell_embed_host_cancelled(task_id);
            #[cfg(feature = "vm-plugins")]
            self.cancel_plugin_wait(task_id, pending.plugin_wait.as_ref());
            if let Some(cf) = pending.catch_fn {
                self.heap.drop_value(cf)?;
            }
        }
        Ok(())
    }

    fn host_wait_service(
        &mut self,
        op: HostServiceIntrinsic,
        binding: Local,
    ) -> Result<(), Error> {
        let now_ns = self.sync_live_clock();
        let action = self
            .host_services
            .prepare_host_wait(op, self.heap, &self.scratch[0], now_ns);
        self.release_operands()?;
        match action {
            HostWaitAction::Ready => self.store(binding, Value::Unit),
            HostWaitAction::Park(task_id) => {
                self.pending_host_tasks.insert(
                    task_id,
                    KPendingHostTask {
                        fiber: self.active_fiber,
                        binding,
                        catch_fn: None,
                        plugin_wait: None,
                    },
                );
                self.park_current(ParkReason::HostTask { id: task_id })
            }
        }
    }

    fn poll_host_tasks_nonblocking(&mut self) -> Result<bool, Error> {
        if self.pending_host_tasks.is_empty() {
            return Ok(false);
        }
        let now_ns = self.sync_live_clock();
        let ready = self.host_services.wake_hub().drain_ready(now_ns);
        let mut woke = false;
        for task_id in ready {
            #[cfg_attr(not(feature = "vm-plugins"), allow(unused_mut))]
            let Some(mut pending) = self.pending_host_tasks.remove(&task_id) else {
                continue;
            };
            let still_parked = self.fiber_table.get(&pending.fiber).is_some_and(|rec| {
                matches!(rec.parked, Some(ParkReason::HostTask { id }) if id == task_id)
            });
            #[cfg(feature = "vm-plugins")]
            if let Some(pw) = pending.plugin_wait.take() {
                if let Some(cf) = pending.catch_fn.take() {
                    self.heap.drop_value(cf)?;
                }
                if self.poll_pending_plugin_task(task_id, pending, pw, still_parked)? {
                    woke = true;
                }
                continue;
            }
            if let Some(cf) = pending.catch_fn {
                self.heap.drop_value(cf)?;
            }
            if still_parked {
                self.wake_fiber_with_value(pending.fiber, pending.binding, Value::Unit)?;
                woke = true;
            }
        }
        Ok(woke)
    }

    fn wait_host_tasks_or_timer(&mut self) -> Result<bool, Error> {
        if self.poll_host_tasks_nonblocking()? {
            return Ok(true);
        }
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        if self.uses_live_clock() {
            use flick_vm_core::sandbox::WallDeadline;
            const HOST_WAIT_POLL_SLICE_NS: u64 = 5_000_000;

            loop {
                self.poll_external_interrupt()?;
                if !self.run_queue.is_empty() {
                    return Ok(true);
                }
                if self
                    .test_wall_deadline
                    .is_some_and(|deadline| Instant::now() >= deadline)
                {
                    self.test_wall_deadline = None;
                    self.interrupt_active_fiber()?;
                    return Ok(!self.run_queue.is_empty());
                }
                if self.sandbox.abort.is_none()
                    && self
                        .sandbox
                        .wall_deadline
                        .as_ref()
                        .is_some_and(WallDeadline::is_expired)
                {
                    return Err(Error::LimitExceeded(LimitKind::WallTime));
                }
                if self.poll_host_tasks_nonblocking()? || self.try_poll_bridge_nonblocking()? {
                    return Ok(true);
                }
                let now_ns = self.sync_live_clock();
                if kernel_scheduler::fire_due_timers(self)? {
                    return Ok(true);
                }
                if self.pending_host_tasks.is_empty() {
                    return Ok(false);
                }
                let mut wait_ns = HOST_WAIT_POLL_SLICE_NS;
                if let Some((&(deadline_ns, _), _)) = self.timers.first_key_value() {
                    wait_ns = wait_ns.min(deadline_ns.saturating_sub(now_ns));
                }
                if let Some(hub_dl) = self.host_services.wake_hub().earliest_deadline_ns() {
                    wait_ns = wait_ns.min(hub_dl.saturating_sub(now_ns));
                }
                self.host_services
                    .wake_hub()
                    .wait_timeout(Duration::from_nanos(wait_ns.max(100_000)));
            }
        }
        let next_timer_dl = self.timers.first_key_value().map(|(&(dl, _), _)| dl);
        let next_hub_dl = self.host_services.wake_hub().earliest_deadline_ns();
        if let Some(hub_dl) = next_hub_dl
            && next_timer_dl.is_none_or(|timer_dl| hub_dl <= timer_dl)
        {
            if hub_dl > self.virtual_now_ns {
                self.virtual_now_ns = hub_dl;
            }
            let woke_host = self.poll_host_tasks_nonblocking()?;
            let woke_timers = kernel_scheduler::fire_due_timers(self)?;
            return Ok(woke_host || woke_timers);
        }
        if let Some((_, entry)) = self.timers.pop_first() {
            if entry.deadline_ns > self.virtual_now_ns {
                self.virtual_now_ns = entry.deadline_ns;
            }
            if let TimerAction::WakeSleep { fiber, binding } = entry.action {
                let matches = self.fiber_table.get(&fiber).is_some_and(|r| {
                    matches!(r.parked, Some(ParkReason::Sleep { timer_id }) if timer_id == entry.id)
                });
                if matches {
                    self.wake_fiber_with_value(fiber, binding, Value::Unit)?;
                }
            } else if let TimerAction::FireTimeout { coord_id } = entry.action {
                self.on_timeout_timer(coord_id)?;
            }
            kernel_scheduler::fire_due_timers(self)?;
            return Ok(true);
        }
        Ok(false)
    }

    fn schedule_next(&mut self, active_finished: bool) -> Result<(), Error> {
        kernel_scheduler::schedule_next(self, active_finished)
    }

    fn maybe_quantum_preempt(&mut self) -> Result<(), Error> {
        if self.quantum <= 1
            && self.heap.pending_drop_count() > 0
            && let Some(budget) = self.heap.drop_budget()
            && budget > 0
        {
            self.heap.drain_drops(budget)?;
        }
        kernel_scheduler::maybe_quantum_preempt(self)
    }

    fn register_timer(&mut self, delay_ns: u64, action: TimerAction) -> usize {
        kernel_scheduler::register_timer(self, delay_ns, action)
    }

    fn cancel_timer(&mut self, timer_id: usize) {
        kernel_scheduler::cancel_timer(self, timer_id);
    }

    #[cfg_attr(
        not(all(feature = "ffi", not(target_arch = "wasm32"))),
        allow(dead_code, reason = "called by ffi foreign timer polling")
    )]
    fn fire_due_timers(&mut self) -> Result<bool, Error> {
        kernel_scheduler::fire_due_timers(self)
    }

    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    fn wait_and_fire_live_timer(&mut self) -> Result<bool, Error> {
        use std::thread;

        use flick_vm_core::sandbox::WallDeadline;

        loop {
            self.poll_external_interrupt()?;
            if !self.run_queue.is_empty() {
                return Ok(true);
            }
            if self
                .test_wall_deadline
                .is_some_and(|deadline| Instant::now() >= deadline)
            {
                self.test_wall_deadline = None;
                self.interrupt_active_fiber()?;
                return Ok(!self.run_queue.is_empty());
            }
            if self.sandbox.abort.is_none()
                && self
                    .sandbox
                    .wall_deadline
                    .as_ref()
                    .is_some_and(WallDeadline::is_expired)
            {
                return Err(Error::LimitExceeded(LimitKind::WallTime));
            }
            if self.try_poll_bridge_nonblocking()? {
                return Ok(true);
            }
            let Some((&(deadline_ns, _), _)) = self.timers.first_key_value() else {
                return Ok(false);
            };
            let now_ns = self.sync_live_clock();
            if now_ns >= deadline_ns {
                return self.fire_due_timers();
            }
            let remaining_ns = deadline_ns - now_ns;
            let sleep_ns = remaining_ns.min(LIVE_TIMER_POLL_SLICE_NS);
            thread::sleep(Duration::from_nanos(sleep_ns));
        }
    }

    #[cfg_attr(
        not(all(feature = "ffi", not(target_arch = "wasm32"))),
        allow(dead_code, reason = "called by ffi foreign child completion")
    )]
    fn record_child_fiber_completion(
        &mut self,
        fid: usize,
        outcome: FiberOutcome,
    ) -> Result<(), Error> {
        scheduler_fibers::record_child_fiber_completion(self, fid, outcome)
    }

    fn complete_child_fiber(&mut self, outcome: FiberOutcome) -> Result<(), Error> {
        scheduler_fibers::complete_child_fiber(self, outcome)
    }

    fn fiber_outcome_to_exit(&mut self, fid: usize) -> Result<Value, Error> {
        scheduler_fibers::fiber_outcome_to_exit(self, fid)
    }
}
