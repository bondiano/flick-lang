//! Engine adapters for `flick-vm-kernel` fibers, wakeups, interrupts, and fiber groups.

use std::collections::VecDeque;
use std::mem;

use flick_core::types::OpClass;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
use flick_vm_core::{DefectSpec, Error};
use flick_vm_kernel::fibers::{
    FiberOpsHost, alloc_fiber_id, duplicate_service_reps, runtime_metrics_enabled,
    snapshot_fiber_refs,
};
use flick_vm_kernel::fibers_wake::{
    FiberWakeHost, check_active_interrupt, interrupt_cause, park_current, request_interrupt,
    wake_fiber_build_failure, wake_fiber_build_value, wake_fiber_with_failure,
    wake_fiber_with_value, wake_owner_closer, yield_current,
};
use flick_vm_kernel::{HandlerPlace, InheritedFrom};

use super::machine::{
    CachedCellState, ColdEnd, End, FiberContext, FiberRecord, InstalledOperation, LayerBuildTarget,
    Machine, OwnerEvidence, OwnerState, ParkReason, Provider, TimerAction,
};
use super::machine_state::PendingProvideResult;
use flick_vm_stdlib::FIBER_QUANTUM;

impl FiberWakeHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;

    fn w_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn w_heap_and_fuel_mut(&mut self) -> (&mut FlatHeap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn w_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn w_mask_depth(&self) -> usize {
        self.mask_depth
    }

    fn w_has_failure_or_discard(&self) -> bool {
        self.attn.has_failure() || self.attn.has_discard()
    }

    fn w_active_interrupt_requested(&self) -> Option<u64> {
        self.attn.interrupt_requested()
    }

    fn w_request_active_interrupt_and_is_masked(&mut self, by: u64) -> bool {
        self.attn.request_interrupt_if_none(by);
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

    fn w_lazy_waiters_remove_fiber(&mut self, lazy_id: FlatId, target: usize) {
        if let Some(waiters) = self.lazy_waiters.get_mut(&lazy_id) {
            waiters.retain(|(f, _)| *f != target);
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

    fn w_cancel_host_task(&mut self, id: u64) -> Result<(), Error> {
        self.host_services.wake_hub().cancel(id);
        if let Some(pending) = self.pending_host_tasks.remove(&id) {
            #[cfg(feature = "vm-plugins")]
            if let (Some(pw), Some(plugins)) = (pending.plugin_wait.as_ref(), self.plugins.as_ref())
            {
                plugins.cancel_task(&pw.plugin, id);
            }
            if let Some(cf) = pending.catch_fn {
                self.heap.drop_val(cf)?;
            }
        }
        Ok(())
    }

    fn w_store_active_value(&mut self, binding: usize, val: FlatVal) -> Result<(), Error> {
        self.store_value(binding, val)
    }

    fn w_store_parked_value(
        &mut self,
        target: usize,
        binding: usize,
        val: FlatVal,
    ) -> Result<(), Error> {
        let caller = self.active_fiber;
        self.switch_to_fiber(target);
        let res = self.store_value(binding, val);
        self.switch_to_fiber(caller);
        res
    }

    fn w_set_active_top(&mut self, val: FlatVal) {
        self.attn.set_top(val);
    }

    fn w_set_parked_top(&mut self, target: usize, val: FlatVal) -> Result<(), Error> {
        let Some(ctx) = self.parked_fibers.get_mut(&target) else {
            return self.heap.drop_val(val);
        };
        ctx.top = Some(val);
        Ok(())
    }

    fn w_set_active_failure(&mut self, cause: FlatCause) -> Result<(), Error> {
        if let Some(prev) = self.attn.replace_failure(cause) {
            self.heap.drop_cause(prev)?;
        }
        self.failure_elected = true;
        Ok(())
    }

    fn w_set_parked_failure(&mut self, target: usize, cause: FlatCause) -> Result<(), Error> {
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
        self.attn.set_pending_provide_result(Some(res));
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
        self.attn.set_pending_resume_close(Some(owner));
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

    fn w_await_task_top_or_binding(&mut self, binding: usize, task: FlatVal) -> Result<(), Error> {
        self.await_task_reg(task, End::Store(binding))
    }
}

impl FiberOpsHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;

    fn f_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn f_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn f_execution(&self) -> usize {
        self.execution
    }

    fn f_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn f_owners_mut(&mut self) -> &mut [OwnerState] {
        &mut self.owners
    }

    fn f_owner_index(&self, val: &FlatVal) -> Result<usize, Error> {
        self.owner_index(val)
    }

    fn f_fiber_table(&self) -> &flick_vm_core::IdMap<FiberRecord> {
        &self.fiber_table
    }

    fn f_fiber_table_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberRecord> {
        &mut self.fiber_table
    }

    fn f_cached_cells_mut(&mut self) -> &mut flick_vm_core::IdMap<CachedCellState> {
        &mut self.cached_cells
    }

    fn f_next_cached_mut(&mut self) -> &mut usize {
        &mut self.next_cached
    }

    fn f_snapshot_active_services(&mut self) -> Result<Vec<FlatVal>, Error> {
        self.snapshot_active_services()
    }

    fn f_snapshot_fiber_refs(&mut self) -> Result<flick_vm_core::StringMap<FlatVal>, Error> {
        self.snapshot_fiber_refs()
    }

    fn f_spawn_raw_fiber(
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

    fn f_check_active_interrupt(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn f_request_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error> {
        self.request_interrupt(fiber, by)
    }

    fn f_fiber_outcome_to_exit(&mut self, fid: usize) -> Result<FlatVal, Error> {
        self.fiber_outcome_to_exit(fid)
    }

    fn f_register_timer(&mut self, delay_ns: u64, action: TimerAction) -> usize {
        self.register_timer(delay_ns, action)
    }

    fn f_park_current(&mut self, reason: ParkReason) -> Result<(), Error> {
        self.park_current(reason)
    }

    fn f_yield_current(&mut self, front_child: Option<usize>) -> Result<(), Error> {
        self.yield_current(front_child)
    }

    fn f_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error> {
        self.raise_defect(defect)
    }

    fn f_store_val(&mut self, binding: usize, val: FlatVal) -> Result<(), Error> {
        self.store_value(binding, val)
    }

    fn f_store_unit(&mut self, binding: usize) -> Result<(), Error> {
        self.store_reg(binding, FlatVal::UNIT)
    }

    fn f_set_failure_elected(&mut self, cause: FlatCause) {
        self.attn.set_failure(cause);
        self.failure_elected = true;
    }
}

impl Machine<'_, '_> {
    pub(super) fn park_current(&mut self, reason: ParkReason) -> Result<(), Error> {
        park_current(self, reason)
    }

    pub(super) fn yield_current(&mut self, front_child: Option<usize>) -> Result<(), Error> {
        yield_current(self, front_child)
    }

    pub(super) fn check_active_interrupt(&mut self) -> Result<bool, Error> {
        check_active_interrupt(self)
    }

    pub(super) fn interrupt_cause(&mut self, by: u64) -> Result<FlatCause, Error> {
        interrupt_cause(self, by)
    }

    pub(super) fn request_interrupt(&mut self, target: usize, by: u64) -> Result<(), Error> {
        request_interrupt(self, target, by)
    }

    pub(super) fn wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: usize,
        val: FlatVal,
    ) -> Result<(), Error> {
        wake_fiber_with_value(self, fiber, binding, val)
    }

    pub(super) fn wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        val: FlatVal,
    ) -> Result<(), Error> {
        wake_fiber_build_value(self, fiber, target, val)
    }

    pub(super) fn wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget,
        cause: FlatCause,
    ) -> Result<(), Error> {
        wake_fiber_build_failure(self, fiber, target, cause)
    }

    pub(super) fn wake_fiber_with_failure(
        &mut self,
        target: usize,
        cause: FlatCause,
    ) -> Result<(), Error> {
        wake_fiber_with_failure(self, target, cause)
    }

    pub(super) fn wake_owner_closer(&mut self, owner: usize) {
        wake_owner_closer(self, owner);
    }

    pub(super) fn swap_fiber_context(&mut self, ctx: &mut FiberContext) {
        self.stops_waiting(ctx);
        mem::swap(&mut self.current_owner, &mut ctx.current_owner);
        mem::swap(&mut self.current_evidence, &mut ctx.current_evidence);
        mem::swap(&mut self.frames, &mut ctx.frames);
        mem::swap(&mut self.registers, &mut ctx.registers);
        mem::swap(&mut self.scratch, &mut ctx.scratch);
        mem::swap(&mut self.pending, &mut ctx.pending);
        mem::swap(&mut self.failure_elected, &mut ctx.failure_elected);
        mem::swap(&mut self.pending_handler, &mut ctx.pending_handler);
        mem::swap(&mut self.arguments, &mut ctx.arguments);
        mem::swap(&mut self.inherited_services, &mut ctx.inherited_services);
        mem::swap(&mut self.inherited_tail_ops, &mut ctx.inherited_tail_ops);
        mem::swap(&mut self.inherited_from, &mut ctx.inherited_from);
        mem::swap(&mut self.fiber_refs, &mut ctx.fiber_refs);
        mem::swap(&mut self.mask_depth, &mut ctx.mask_depth);
        mem::swap(&mut self.seeded_random, &mut ctx.seeded_random);
        let sandbox_limits = self.sandbox_limits_active();
        self.attn.swap_fiber(ctx, sandbox_limits);
        self.bump_handler_epoch();
    }

    pub(super) fn switch_to_fiber(&mut self, next_id: usize) {
        if next_id == self.active_fiber {
            self.quantum = FIBER_QUANTUM;
            return;
        }
        let mut next_ctx = self
            .parked_fibers
            .remove(&next_id)
            .expect("scheduled fiber context exists");
        let prev_id = self.active_fiber;
        self.swap_fiber_context(&mut next_ctx);
        self.starts_waiting(&next_ctx);
        self.parked_fibers.insert(prev_id, next_ctx);
        self.active_fiber = next_id;
        self.quantum = FIBER_QUANTUM;
    }

    pub(super) fn snapshot_active_services(&mut self) -> Result<Vec<FlatVal>, Error> {
        let mut reps = Vec::new();
        for frame in self.frames.iter().rev() {
            Self::collect_end_services(&frame.end, &self.providers, &mut reps);
        }
        let inherited = self.inherited_services.iter().copied();
        reps.extend(inherited.skip(self.inherited_from.services));
        duplicate_service_reps(self.heap, reps)
    }

    fn collect_end_services(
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
                Self::collect_end_services(next, providers, reps);
            }
            End::Cold(cold) => match cold.as_ref() {
                ColdEnd::ProvideContext { context, .. } => {
                    reps.push(*context);
                }
                ColdEnd::WithServices { services, next } => {
                    reps.extend(services.iter().copied());
                    Self::collect_end_services(next, providers, reps);
                }
                ColdEnd::RestoreMask { next, .. } => {
                    Self::collect_end_services(next, providers, reps);
                }
                _ => {}
            },
            _ => {}
        }
    }

    pub(super) fn snapshot_fiber_refs(
        &mut self,
    ) -> Result<flick_vm_core::StringMap<FlatVal>, Error> {
        snapshot_fiber_refs(self.heap, &self.fiber_refs)
    }

    pub(super) fn alloc_fiber_id(&mut self) -> usize {
        alloc_fiber_id(&mut self.next_fiber)
    }

    /// The operations of the handlers around the call, the nearest first, each with its
    /// place among them and the services of [`Self::snapshot_active_services`].
    fn snapshot_active_tail_ops(&mut self) -> Result<Vec<InstalledOperation>, Error> {
        let copy = |op: &InstalledOperation, place| InstalledOperation {
            key: op.key,
            class: OpClass::Tail,
            dicts: op.dicts,
            arity: op.arity,
            record: op.record,
            function: op.function,
            scalar_arm: None,
            unit_memo: None,
            place: Some(place),
        };
        let mut ops: Vec<InstalledOperation> = Vec::new();
        let mut services = Vec::new();
        for frame in self.frames.iter().rev() {
            if let End::Handle { activation, .. } = frame.end
                && let Some(handler) = self.activations.get(&activation)
            {
                let tail = || (handler.operations.iter()).filter(|op| op.class == OpClass::Tail);
                let place = HandlerPlace {
                    activation,
                    owner: handler.owner,
                    around: InheritedFrom {
                        services: services.len(),
                        operations: ops.len() + tail().count(),
                    },
                };
                ops.extend(tail().map(|op| copy(op, place)));
            }
            Self::collect_end_services(&frame.end, &self.providers, &mut services);
        }
        let nearer = InheritedFrom {
            services: services.len(),
            operations: ops.len(),
        };
        let inherited = self.inherited_tail_ops.iter();
        for op in inherited.skip(self.inherited_from.operations) {
            let place = op.place.expect("place of an inherited operation");
            ops.push(copy(op, place.in_child(self.inherited_from, nearer)));
        }
        for at in 0..ops.len() {
            match self.dup_reg(ops[at].function) {
                Ok(function) => ops[at].function = function,
                Err(err) => {
                    let roots = ops[..at].iter().map(|op| op.function).collect();
                    self.heap.drop_values(roots)?;
                    return Err(err);
                }
            }
        }
        Ok(ops)
    }

    pub(super) fn spawn_raw_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        task: FlatVal,
        services: Vec<FlatVal>,
        fiber_refs: flick_vm_core::StringMap<FlatVal>,
        mask_depth: usize,
    ) -> Result<usize, Error> {
        let tail_ops = match self.snapshot_active_tail_ops() {
            Ok(ops) => ops,
            Err(err) => {
                self.heap.drop_val(task)?;
                self.heap.drop_values(services)?;
                self.heap.drop_values(fiber_refs.into_values().collect())?;
                return Err(err);
            }
        };
        let track_metric = runtime_metrics_enabled(self.heap, &services);
        let child_id = self.alloc_fiber_id();
        let mut ctx = FiberContext::empty(owner, evidence);
        ctx.inherited_services = services;
        ctx.inherited_tail_ops = tail_ops;
        ctx.fiber_refs = fiber_refs;
        ctx.mask_depth = mask_depth;
        ctx.seeded_random = self.seeded_random;
        let caller = self.active_fiber;
        self.parked_fibers.insert(child_id, ctx);
        self.fiber_table.insert(child_id, FiberRecord::root());
        self.switch_to_fiber(child_id);
        let res = self.await_task_reg(task, End::Top);
        self.switch_to_fiber(caller);
        if let Err(err) = res {
            self.drop_failed_spawn(child_id)?;
            return Err(err);
        }
        if track_metric {
            self.runtime_fibers_started = self.runtime_fibers_started.saturating_add(1);
        }
        self.run_queue.push_back(child_id);
        Ok(child_id)
    }

    pub(super) fn spawn_applied_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        func: FlatVal,
        arg: FlatVal,
        services: Vec<FlatVal>,
        mask_depth: usize,
    ) -> Result<usize, Error> {
        let child_id = self.alloc_fiber_id();
        let mut ctx = FiberContext::empty(owner, evidence);
        ctx.inherited_services = services;
        ctx.mask_depth = mask_depth;
        let caller = self.active_fiber;
        self.parked_fibers.insert(child_id, ctx);
        self.fiber_table.insert(child_id, FiberRecord::root());
        self.switch_to_fiber(child_id);
        let res = self.apply_reg(func, arg, End::Top, false);
        self.switch_to_fiber(caller);
        if let Err(err) = res {
            self.drop_failed_spawn(child_id)?;
            return Err(err);
        }
        self.run_queue.push_back(child_id);
        Ok(child_id)
    }

    fn drop_failed_spawn(&mut self, child_id: usize) -> Result<(), Error> {
        let mut roots = Vec::new();
        if let Some(ctx) = self.parked_fibers.remove(&child_id) {
            self.drain_fiber_ctx_roots(ctx, &mut roots);
        }
        self.fiber_table.remove(&child_id);
        self.heap.drop_values(roots)
    }
}
