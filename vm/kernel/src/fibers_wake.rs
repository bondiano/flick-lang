//! Shared fiber parking, yielding, interruption, and wakeup helpers across
//! Reference and Engine VMs.

use std::collections::VecDeque;
use std::fmt;

use flick_vm_core::{Error, IdMap};

use crate::async_types::{
    FiberOutcome, FiberRecord, LayerBuildTarget, ParkReason, PendingProvideResult,
};
use crate::kernel_heap::{KernelHeap, KernelReason};
use crate::scopes::OwnerState;
use crate::value::{KernelCause, KernelValue};

/// Outcome of delivering a wake notification directly to either the active
/// fiber or a parked fiber context.
pub trait FiberWakeHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;

    fn w_heap_mut(&mut self) -> &mut Self::Heap;
    fn w_heap_and_fuel_mut(&mut self) -> (&mut Self::Heap, &mut u64);
    fn w_active_fiber(&self) -> usize;
    fn w_mask_depth(&self) -> usize;
    fn w_has_failure_or_discard(&self) -> bool;
    fn w_active_interrupt_requested(&self) -> Option<u64>;
    fn w_request_active_interrupt_and_is_masked(&mut self, by: u64) -> bool;
    fn w_request_parked_interrupt_and_is_masked(&mut self, target: usize, by: u64) -> bool;

    fn w_run_queue_mut(&mut self) -> &mut VecDeque<usize>;
    fn w_fiber_table(&self)
    -> &IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn w_fiber_table_mut(
        &mut self,
    ) -> &mut IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn w_owners_mut(&mut self) -> &mut [OwnerState<Self::Val, Self::Cause, Self::Id>];
    fn w_lazy_waiters_remove_fiber(&mut self, lazy_id: Self::Id, target: usize);

    fn w_schedule_next(&mut self, active_finished: bool) -> Result<(), Error>;
    fn w_interrupt_coord_parent(
        &mut self,
        coord_id: usize,
        parent: usize,
        by: u64,
    ) -> Result<(), Error>;
    fn w_cancel_timer(&mut self, timer_id: usize);
    fn w_cancel_foreign_call(&mut self, _call_id: u64) -> Result<(), Error> {
        Ok(())
    }
    fn w_cancel_host_task(&mut self, _id: u64) -> Result<(), Error> {
        Ok(())
    }

    fn w_store_active_value(&mut self, binding: Self::Binding, val: Self::Val)
    -> Result<(), Error>;
    fn w_store_parked_value(
        &mut self,
        target: usize,
        binding: Self::Binding,
        val: Self::Val,
    ) -> Result<(), Error>;
    fn w_set_active_top(&mut self, val: Self::Val);
    fn w_set_parked_top(&mut self, target: usize, val: Self::Val) -> Result<(), Error>;
    fn w_set_active_failure(&mut self, cause: Self::Cause) -> Result<(), Error>;
    fn w_set_parked_failure(&mut self, target: usize, cause: Self::Cause) -> Result<(), Error>;
    fn w_set_active_provide_result(&mut self, res: PendingProvideResult<Self::Val, Self::Cause>);
    fn w_set_parked_provide_result(
        &mut self,
        target: usize,
        res: PendingProvideResult<Self::Val, Self::Cause>,
    ) -> Option<PendingProvideResult<Self::Val, Self::Cause>>;
    fn w_set_active_resume_close(&mut self, owner: usize);
    fn w_set_parked_resume_close(&mut self, target: usize, owner: usize) -> bool;
    fn w_switch_to_fiber(&mut self, target: usize);
    fn w_await_task_top_or_binding(
        &mut self,
        binding: Self::Binding,
        task: Self::Val,
    ) -> Result<(), Error>;
}

/// Parks the currently running fiber under `reason` and schedules the next fiber.
pub fn park_current<H: FiberWakeHost>(
    host: &mut H,
    reason: ParkReason<H::Binding, H::Id>,
) -> Result<(), Error> {
    let fid = host.w_active_fiber();
    if let Some(rec) = host.w_fiber_table_mut().get_mut(&fid) {
        rec.parked = Some(reason);
    }
    end_first_turn(host, fid)?;
    host.w_schedule_next(false)
}

/// Yields the active fiber back onto the scheduler queue (optionally rushing `front_child`).
pub fn yield_current<H: FiberWakeHost>(
    host: &mut H,
    front_child: Option<usize>,
) -> Result<(), Error> {
    let fid = host.w_active_fiber();
    end_first_turn(host, fid)?;
    host.w_run_queue_mut().push_back(fid);
    if let Some(child) = front_child {
        host.w_run_queue_mut().retain(|&id| id != child);
        host.w_run_queue_mut().push_front(child);
    }
    host.w_schedule_next(false)
}

/// Checks and latches any unmasked pending interrupt on the active fiber.
pub fn check_active_interrupt<H: FiberWakeHost>(host: &mut H) -> Result<bool, Error> {
    if host.w_has_failure_or_discard() || host.w_mask_depth() > 0 {
        return Ok(false);
    }
    let Some(by) = host.w_active_interrupt_requested() else {
        return Ok(false);
    };
    let cause = interrupt_cause(host, by)?;
    host.w_set_active_failure(cause)?;
    Ok(true)
}

/// Builds a `Reason::Interrupt` cause token attributed to fiber `by`.
pub fn interrupt_cause<H: FiberWakeHost>(host: &mut H, by: u64) -> Result<H::Cause, Error> {
    let fid = usize::try_from(by).ok();
    let (heap, fuel) = host.w_heap_and_fuel_mut();
    heap.k_cause(&[KernelReason::Interrupt { fiber_id: fid }], fuel)
}

/// Ends the first turn of `fiber`: an interruption held until now reaches it.
pub fn end_first_turn<H: FiberWakeHost>(host: &mut H, fiber: usize) -> Result<(), Error> {
    let turn = (host.w_fiber_table_mut().get_mut(&fiber)).and_then(|rec| rec.first_turn.take());
    match turn.and_then(|turn| turn.held) {
        Some(by) => request_interrupt(host, fiber, by),
        None => Ok(()),
    }
}

/// Requests interruption of fiber `target` attributed to `by`.
pub fn request_interrupt<H: FiberWakeHost>(
    host: &mut H,
    target: usize,
    by: u64,
) -> Result<(), Error> {
    let Some(rec) = host.w_fiber_table_mut().get_mut(&target) else {
        return Ok(());
    };
    if !matches!(rec.outcome, FiberOutcome::Running) {
        return Ok(());
    }
    if let Some(turn) = &mut rec.first_turn {
        turn.held.get_or_insert(by);
        return Ok(());
    }
    let masked = if target == host.w_active_fiber() {
        host.w_request_active_interrupt_and_is_masked(by)
    } else {
        host.w_request_parked_interrupt_and_is_masked(target, by)
    };
    if masked {
        return Ok(());
    }
    let parked = host.w_fiber_table().get(&target).and_then(|r| r.parked);
    match parked {
        Some(ParkReason::Coord { coord_id }) => {
            host.w_interrupt_coord_parent(coord_id, target, by)?;
        }
        Some(
            ParkReason::OwnerChildren { .. } | ParkReason::OwnerHook { .. } | ParkReason::TestClock,
        )
        | None => {}
        Some(ParkReason::Sleep { timer_id }) => {
            host.w_cancel_timer(timer_id);
            let cause = interrupt_cause(host, by)?;
            wake_fiber_with_failure(host, target, cause)?;
        }
        Some(ParkReason::MemoWait {
            target: build_target,
        }) => {
            let cause = interrupt_cause(host, by)?;
            wake_fiber_build_failure(host, target, build_target, cause)?;
        }
        Some(ParkReason::Lazy { lazy_id }) => {
            host.w_lazy_waiters_remove_fiber(lazy_id, target);
            let cause = interrupt_cause(host, by)?;
            wake_fiber_with_failure(host, target, cause)?;
        }
        Some(ParkReason::ForeignAsync { call_id }) => {
            host.w_cancel_foreign_call(call_id)?;
            let cause = interrupt_cause(host, by)?;
            wake_fiber_with_failure(host, target, cause)?;
        }
        Some(ParkReason::HostTask { id }) => {
            host.w_cancel_host_task(id)?;
            let cause = interrupt_cause(host, by)?;
            wake_fiber_with_failure(host, target, cause)?;
        }
        Some(
            ParkReason::Deferred { .. }
            | ParkReason::Fiber { .. }
            | ParkReason::Never
            | ParkReason::FiberGroupJoin
            | ParkReason::FiberGroupEmpty,
        ) => {
            let cause = interrupt_cause(host, by)?;
            wake_fiber_with_failure(host, target, cause)?;
        }
    }
    Ok(())
}

/// Wakes `target` with `val` written to `binding`.
pub fn wake_fiber_with_value<H: FiberWakeHost>(
    host: &mut H,
    target: usize,
    binding: H::Binding,
    val: H::Val,
) -> Result<(), Error> {
    let Some(rec) = host.w_fiber_table_mut().get_mut(&target) else {
        return host.w_heap_mut().k_drop(val);
    };
    if rec.parked.take().is_none() {
        return host.w_heap_mut().k_drop(val);
    }
    if target == host.w_active_fiber() {
        host.w_run_queue_mut().push_back(target);
        return host.w_store_active_value(binding, val);
    }
    host.w_store_parked_value(target, binding, val)?;
    host.w_run_queue_mut().push_back(target);
    Ok(())
}

/// Wakes a fiber awaiting a task/layer build with result `val`.
pub fn wake_fiber_build_value<H: FiberWakeHost>(
    host: &mut H,
    fiber: usize,
    target: LayerBuildTarget<H::Binding>,
    val: H::Val,
) -> Result<(), Error> {
    match target {
        LayerBuildTarget::Local(binding) => wake_fiber_with_value(host, fiber, binding, val),
        LayerBuildTarget::Top => {
            let Some(rec) = host.w_fiber_table_mut().get_mut(&fiber) else {
                return host.w_heap_mut().k_drop(val);
            };
            if rec.parked.take().is_none() {
                return host.w_heap_mut().k_drop(val);
            }
            if fiber == host.w_active_fiber() {
                host.w_set_active_top(val);
                host.w_run_queue_mut().push_back(fiber);
                return Ok(());
            }
            if host.w_set_parked_top(fiber, val).is_ok() {
                host.w_run_queue_mut().push_back(fiber);
            }
            Ok(())
        }
        LayerBuildTarget::Provide(pid) => {
            let Some(rec) = host.w_fiber_table_mut().get_mut(&fiber) else {
                return host.w_heap_mut().k_drop(val);
            };
            if rec.parked.take().is_none() {
                return host.w_heap_mut().k_drop(val);
            }
            if fiber == host.w_active_fiber() {
                host.w_set_active_provide_result(PendingProvideResult::Ready(pid, val));
                host.w_run_queue_mut().push_back(fiber);
                return Ok(());
            }
            if let Some(PendingProvideResult::Ready(_, rejected)) =
                host.w_set_parked_provide_result(fiber, PendingProvideResult::Ready(pid, val))
            {
                return host.w_heap_mut().k_drop(rejected);
            }
            host.w_run_queue_mut().push_back(fiber);
            Ok(())
        }
    }
}

/// Wakes a fiber awaiting a task/layer build with failure `cause`.
pub fn wake_fiber_build_failure<H: FiberWakeHost>(
    host: &mut H,
    fiber: usize,
    target: LayerBuildTarget<H::Binding>,
    cause: H::Cause,
) -> Result<(), Error> {
    match target {
        LayerBuildTarget::Local(_) | LayerBuildTarget::Top => {
            wake_fiber_with_failure(host, fiber, cause)
        }
        LayerBuildTarget::Provide(pid) => {
            let Some(rec) = host.w_fiber_table_mut().get_mut(&fiber) else {
                return host.w_heap_mut().k_drop_cause(cause);
            };
            if rec.parked.take().is_none() {
                return host.w_heap_mut().k_drop_cause(cause);
            }
            if fiber == host.w_active_fiber() {
                host.w_set_active_provide_result(PendingProvideResult::Failed(pid, cause));
                host.w_run_queue_mut().push_back(fiber);
                return Ok(());
            }
            if let Some(PendingProvideResult::Failed(_, rejected)) =
                host.w_set_parked_provide_result(fiber, PendingProvideResult::Failed(pid, cause))
            {
                return host.w_heap_mut().k_drop_cause(rejected);
            }
            host.w_run_queue_mut().push_back(fiber);
            Ok(())
        }
    }
}

/// Wakes `target` by delivering `cause` as a raised/elected failure.
pub fn wake_fiber_with_failure<H: FiberWakeHost>(
    host: &mut H,
    target: usize,
    cause: H::Cause,
) -> Result<(), Error> {
    let Some(rec) = host.w_fiber_table_mut().get_mut(&target) else {
        return host.w_heap_mut().k_drop_cause(cause);
    };
    if rec.parked.take().is_none() {
        return host.w_heap_mut().k_drop_cause(cause);
    }
    if target == host.w_active_fiber() {
        host.w_set_active_failure(cause)?;
        host.w_run_queue_mut().push_back(target);
        return Ok(());
    }
    host.w_set_parked_failure(target, cause)?;
    host.w_run_queue_mut().push_back(target);
    Ok(())
}

/// Wakes `target` and starts executing `task`, storing the result into `binding`.
pub fn wake_fiber_run_task<H: FiberWakeHost>(
    host: &mut H,
    target: usize,
    binding: H::Binding,
    task: H::Val,
) -> Result<(), Error> {
    let Some(rec) = host.w_fiber_table_mut().get_mut(&target) else {
        return host.w_heap_mut().k_drop(task);
    };
    if rec.parked.take().is_none() {
        return host.w_heap_mut().k_drop(task);
    }
    let caller = host.w_active_fiber();
    host.w_switch_to_fiber(target);
    let res = host.w_await_task_top_or_binding(binding, task);
    host.w_switch_to_fiber(caller);
    res?;
    host.w_run_queue_mut().push_back(target);
    Ok(())
}

/// Wakes a closing owner's parked closer fiber once hooks/children drain.
pub fn wake_owner_closer<H: FiberWakeHost>(host: &mut H, owner: usize) {
    let Some(closer) = host.w_owners_mut()[owner].close_waiter.take() else {
        return;
    };
    let should_wake = host
        .w_fiber_table_mut()
        .get_mut(&closer)
        .is_some_and(|rec| {
            if matches!(
                rec.parked,
                Some(ParkReason::OwnerChildren { owner: o } | ParkReason::OwnerHook { owner: o })
                    if o == owner
            ) {
                rec.parked = None;
                true
            } else {
                false
            }
        });
    if should_wake {
        if closer == host.w_active_fiber() {
            host.w_set_active_resume_close(owner);
            host.w_run_queue_mut().push_back(closer);
        } else if host.w_set_parked_resume_close(closer, owner) {
            host.w_run_queue_mut().push_back(closer);
        }
    }
}
