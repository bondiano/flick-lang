//! Shared `Lazy` cell construction, forcing (single-flight & local), completion,
//! failure caching, waiter handoff, and teardown detachment for Reference and
//! Engine VMs.

use std::fmt;
use std::mem;

use flick_vm_core::{Error, IdMap, KeyedSlab};

use crate::async_ends::is_cut_off;
use crate::async_types::{FiberRecord, ParkReason};
use crate::kernel_heap::KernelHeap;
use crate::signals::SignalHeap;
use crate::value::{KernelCause, KernelLazyStep, KernelValue};

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// shared `Lazy` cell operations and root cell/lazy teardown.
pub trait LazyHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: SignalHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;

    fn z_execution(&self) -> usize;
    fn z_active_fiber(&self) -> usize;
    fn z_heap(&self) -> &Self::Heap;
    fn z_heap_mut(&mut self) -> &mut Self::Heap;
    fn z_lazies_mut(&mut self) -> &mut Vec<Self::Val>;
    fn z_lazy_waiters_mut(&mut self) -> &mut KeyedSlab<Self::Id, Vec<(usize, Self::Binding)>>;
    fn z_fiber_table_mut(
        &mut self,
    ) -> &mut IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn z_run_queue_push_back(&mut self, fib: usize);

    fn z_take_pending(&mut self) -> Self::Val;
    fn z_materialize_val(&mut self, val: Self::Val) -> Self::Val;
    fn z_failure_ref(&self) -> Option<&Self::Cause>;
    fn z_replace_failure_elected(&mut self, cause: Self::Cause) -> Option<Self::Cause>;

    fn z_has_local_reset_frame(&self) -> bool;
    fn z_park_lazy(&mut self, reason: ParkReason<Self::Binding, Self::Id>) -> Result<(), Error>;
    fn z_store_value(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;
    fn z_await_lazy_start(
        &mut self,
        task: Self::Val,
        lazy_id: Self::Id,
        lazy_exec: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn z_await_lazy_handoff(
        &mut self,
        fib: usize,
        task: Self::Val,
        lazy_id: Self::Id,
        lazy_exec: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn z_wake_fiber_with_value(
        &mut self,
        fib: usize,
        binding: Self::Binding,
        val: Self::Val,
    ) -> Result<(), Error>;
    fn z_wake_fiber_with_failure(&mut self, fib: usize, cause: Self::Cause) -> Result<(), Error>;
    fn z_record_detached_cell(heap: &mut Self::Heap);
}

/// Allocates a `Lazy` cell, roots it in `lazies`, and stores its handle.
pub fn make_lazy<H: LazyHost>(
    host: &mut H,
    binding: H::Binding,
    task: H::Val,
    local: bool,
) -> Result<(), Error> {
    let local_owner = local.then_some(host.z_active_fiber());
    let execution = host.z_execution();
    let (handle, root) = host.z_heap_mut().k_alloc_lazy(execution, local_owner, task);
    host.z_lazies_mut().push(root);
    host.z_store_value(binding, handle)
}

/// Forces `handle_val`, returning a cached result/cause, parking on an in-flight
/// evaluation, or starting evaluation on the lazy cell.
pub fn force_lazy<H: LazyHost>(
    host: &mut H,
    binding: H::Binding,
    handle_val: &H::Val,
) -> Result<(), Error> {
    let active = host.z_active_fiber();
    let execution = host.z_execution();
    let has_reset_frame = host.z_has_local_reset_frame();
    let (lazy_id, lazy_exec, step) =
        host.z_heap_mut()
            .k_force_lazy_step(execution, handle_val, active, has_reset_frame)?;
    match step {
        KernelLazyStep::Return(value) => host.z_store_value(binding, value),
        KernelLazyStep::FailCause(cause) => {
            if let Some(prev) = host.z_replace_failure_elected(cause) {
                host.z_heap_mut().k_drop_cause(prev)?;
            }
            Ok(())
        }
        KernelLazyStep::Wait => {
            host.z_lazy_waiters_mut()
                .get_or_insert_default(lazy_id)
                .push((active, binding));
            host.z_park_lazy(ParkReason::Lazy { lazy_id })
        }
        KernelLazyStep::Start(task) => host.z_await_lazy_start(task, lazy_id, lazy_exec, binding),
    }
}

/// Completes a running `Lazy` thunk on normal return, caches the value, and wakes
/// any parked waiters.
pub fn complete_lazy_ok<H: LazyHost>(
    host: &mut H,
    lazy_id: H::Id,
    binding: H::Binding,
) -> Result<(), Error> {
    let reg = host.z_take_pending();
    let value = host.z_materialize_val(reg);
    let cached = match host.z_heap_mut().k_dup(&value) {
        Ok(dup) => dup,
        Err(err) => {
            host.z_heap_mut().k_drop(value)?;
            return Err(err);
        }
    };
    let rep = cached.clone_rep();
    let execution = host.z_execution();
    if let Some(prev_task) = host
        .z_heap_mut()
        .k_complete_lazy_ok(execution, lazy_id, cached)?
    {
        host.z_heap_mut().k_drop(prev_task)?;
    }
    host.z_store_value(binding, value)?;
    if let Some(waiters) = host.z_lazy_waiters_mut().remove(&lazy_id) {
        for (wfib, wbind) in waiters {
            let dup = host.z_heap_mut().k_dup(&rep)?;
            host.z_wake_fiber_with_value(wfib, wbind, dup)?;
        }
    }
    Ok(())
}

/// Completes or hands off an unwinding `LazyComplete` frame depending on whether
/// the failure contains an `Interrupt` reason or is on its way to a handler.
pub fn unwind_lazy<H: LazyHost>(
    host: &mut H,
    lazy_id: H::Id,
    lazy_exec: usize,
) -> Result<(), Error> {
    let cacheable_id = if let Some(cause) = host.z_failure_ref() {
        if is_cut_off(host.z_heap(), cause)? {
            None
        } else {
            Some(cause.object_id())
        }
    } else {
        None
    };
    if let Some(cause_id) = cacheable_id {
        let cached = host.z_heap_mut().k_dup_cause_id(cause_id)?;
        let execution = host.z_execution();
        if let Some(prev_task) = host
            .z_heap_mut()
            .k_complete_lazy_cause(execution, lazy_id, cached)?
        {
            host.z_heap_mut().k_drop(prev_task)?;
        }
        if let Some(waiters) = host.z_lazy_waiters_mut().remove(&lazy_id) {
            for (wfib, _) in waiters {
                let dup = host.z_heap_mut().k_dup_cause_id(cause_id)?;
                host.z_wake_fiber_with_failure(wfib, dup)?;
            }
        }
        Ok(())
    } else {
        reset_lazy_or_handoff(host, lazy_id, lazy_exec)
    }
}

/// Resets `lazy` to `Pending` on cancellation/interrupt, or hands the thunk to
/// the next still-parked waiter fiber.
pub fn reset_lazy_or_handoff<H: LazyHost>(
    host: &mut H,
    lazy_id: H::Id,
    lazy_exec: usize,
) -> Result<(), Error> {
    let mut next_waiter = None;
    let candidate = {
        let waiters_map = host.z_lazy_waiters_mut();
        waiters_map.get_mut(&lazy_id).map(mem::take)
    };
    if let Some(mut waiters) = candidate {
        while !waiters.is_empty() {
            let (wfib, wbind) = waiters.remove(0);
            let still_parked = host.z_fiber_table_mut().get(&wfib).is_some_and(
                |r| matches!(r.parked, Some(ParkReason::Lazy { lazy_id: lid }) if lid == lazy_id),
            );
            if still_parked {
                next_waiter = Some((wfib, wbind));
                break;
            }
        }
        if !waiters.is_empty() {
            host.z_lazy_waiters_mut().insert(lazy_id, waiters);
        }
    }
    if let Some((wfib, wbind)) = next_waiter {
        let execution = host.z_execution();
        if let Some((_prev_owner, task_dup)) =
            host.z_heap_mut().k_handoff_lazy(execution, lazy_id, wfib)?
        {
            if let Some(rec) = host.z_fiber_table_mut().get_mut(&wfib) {
                rec.parked = None;
            }
            host.z_await_lazy_handoff(wfib, task_dup, lazy_id, lazy_exec, wbind)?;
            host.z_run_queue_push_back(wfib);
            return Ok(());
        }
    }
    let execution = host.z_execution();
    host.z_heap_mut().k_reset_lazy_pending(execution, lazy_id)
}

/// Detaches every `Cell` and `Lazy` slot owned by `cells` and `lazies` into
/// `detached` before releasing any values on execution teardown.
pub fn detach_root_cells_and_lazies<H: LazyHost>(
    heap: &mut H::Heap,
    cells: &mut Vec<H::Val>,
    lazies: &mut Vec<H::Val>,
    detached: &mut Vec<H::Val>,
    failure: &mut Option<Error>,
) {
    for root in cells.iter() {
        match heap.k_detach_cell(root, detached) {
            Ok(true) => H::z_record_detached_cell(heap),
            Ok(false) => {}
            Err(error) => {
                failure.get_or_insert(error);
            }
        }
    }
    for root in lazies.iter() {
        if let Err(error) = heap.k_detach_lazy(root, detached) {
            failure.get_or_insert(error);
        }
    }
    detached.extend(mem::take(cells));
    detached.extend(mem::take(lazies));
}
