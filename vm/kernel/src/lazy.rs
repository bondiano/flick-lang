//! Shared `Lazy` cell construction, forcing (single-flight & local), completion,
//! failure caching, waiter handoff, and teardown detachment for Reference and
//! Engine VMs.

use std::collections::BTreeMap;
use std::mem;

use flick_vm_core::{
    CauseToken, Data, Error, Heap, LazyHandle, LazyState, ObjectId, Reason, Value,
};

use crate::async_types::{FiberRecord, ParkReason};
use crate::value::{KernelHeap, KernelValue};

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// shared `Lazy` cell operations and root cell/lazy teardown.
pub trait LazyHost {
    type Val: KernelValue;
    type Binding: Copy;

    fn z_execution(&self) -> usize;
    fn z_active_fiber(&self) -> usize;
    fn z_heap(&self) -> &Heap;
    fn z_heap_mut(&mut self) -> &mut Heap;
    fn z_lazies_mut(&mut self) -> &mut Vec<Value>;
    fn z_lazy_waiters_mut(&mut self) -> &mut BTreeMap<ObjectId, Vec<(usize, Self::Binding)>>;
    fn z_fiber_table_mut(&mut self) -> &mut BTreeMap<usize, FiberRecord<Self::Binding>>;
    fn z_run_queue_push_back(&mut self, fib: usize);

    fn z_take_pending(&mut self) -> Self::Val;
    fn z_materialize_val(&mut self, val: Self::Val) -> Value;
    fn z_failure_ref(&self) -> Option<&CauseToken>;
    fn z_replace_failure_elected(&mut self, cause: CauseToken) -> Option<CauseToken>;

    fn z_has_local_reset_frame(&self) -> bool;
    fn z_park_lazy(&mut self, reason: ParkReason<Self::Binding>) -> Result<(), Error>;
    fn z_store_value(&mut self, binding: Self::Binding, val: Value) -> Result<(), Error>;
    fn z_await_lazy_start(
        &mut self,
        task: Value,
        lazy: LazyHandle,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn z_await_lazy_handoff(
        &mut self,
        fib: usize,
        task: Value,
        lazy: LazyHandle,
        binding: Self::Binding,
    ) -> Result<(), Error>;
    fn z_wake_fiber_with_value(
        &mut self,
        fib: usize,
        binding: Self::Binding,
        val: Value,
    ) -> Result<(), Error>;
    fn z_wake_fiber_with_failure(&mut self, fib: usize, cause: CauseToken) -> Result<(), Error>;
    fn z_record_detached_cell(heap: &mut Heap);
}

enum LazyAction {
    Return(Value),
    FailCause(CauseToken),
    Wait,
    Start(Value),
}

/// Allocates a `Data::Lazy` cell, roots it in `lazies`, and stores its handle.
pub fn make_lazy<H: LazyHost>(
    host: &mut H,
    binding: H::Binding,
    task: Value,
    local: bool,
) -> Result<(), Error> {
    let local_owner = local.then_some(host.z_active_fiber());
    let execution = host.z_execution();
    let root = host.z_heap_mut().allocate(Data::Lazy {
        execution,
        local_owner,
        state: Some(LazyState::Pending(task)),
    });
    let id = root.object_id().expect("lazy allocation");
    host.z_lazies_mut().push(root);
    host.z_store_value(binding, Value::Lazy(LazyHandle::from_raw(id, execution)))
}

/// Forces `handle`, returning a cached result/cause, parking on an in-flight
/// evaluation, or starting evaluation on `handle`.
pub fn force_lazy<H: LazyHost>(
    host: &mut H,
    binding: H::Binding,
    handle: LazyHandle,
) -> Result<(), Error> {
    let active = host.z_active_fiber();
    let execution = host.z_execution();
    let has_reset_frame = host.z_has_local_reset_frame();
    let action = {
        let (slot, local_owner) = host.z_heap_mut().lazy_slot_mut(execution, &handle)?;
        match slot {
            Some(LazyState::DoneOk(value)) => {
                let rep = value.representation();
                LazyAction::Return(host.z_heap_mut().dup(&rep)?)
            }
            Some(LazyState::DoneCause(cause)) => {
                let id = cause.object_id();
                LazyAction::FailCause(host.z_heap_mut().dup_cause_id(id)?)
            }
            Some(LazyState::Running { owner, .. }) => {
                if *owner == active {
                    return Err(Error::LazyCycle);
                }
                LazyAction::Wait
            }
            Some(LazyState::RunningLocal { .. }) => return Err(Error::LazyCycle),
            Some(LazyState::Pending(_)) => {
                let Some(LazyState::Pending(task)) = slot.take() else {
                    unreachable!();
                };
                if let Some(creator) = local_owner {
                    if active != creator || has_reset_frame {
                        let rep = task.representation();
                        *slot = Some(LazyState::RunningLocal { task: Some(task) });
                        LazyAction::Start(host.z_heap_mut().dup(&rep)?)
                    } else {
                        // O3 Perceus: move uniquely when no local reset boundary sits below.
                        *slot = Some(LazyState::RunningLocal { task: None });
                        LazyAction::Start(task)
                    }
                } else {
                    let rep = task.representation();
                    *slot = Some(LazyState::Running {
                        task,
                        owner: active,
                    });
                    LazyAction::Start(host.z_heap_mut().dup(&rep)?)
                }
            }
            None => return Err(Error::ClosedLazy),
        }
    };
    match action {
        LazyAction::Return(value) => host.z_store_value(binding, value),
        LazyAction::FailCause(cause) => {
            if let Some(prev) = host.z_replace_failure_elected(cause) {
                host.z_heap_mut().drop_cause(prev)?;
            }
            Ok(())
        }
        LazyAction::Wait => {
            host.z_lazy_waiters_mut()
                .entry(handle.id())
                .or_default()
                .push((active, binding));
            host.z_park_lazy(ParkReason::Lazy {
                lazy_id: handle.id(),
            })
        }
        LazyAction::Start(task) => host.z_await_lazy_start(task, handle, binding),
    }
}

/// Completes a running `Lazy` thunk on normal return, caches the value, and wakes
/// any parked waiters.
pub fn complete_lazy_ok<H: LazyHost>(
    host: &mut H,
    lazy: &LazyHandle,
    binding: H::Binding,
) -> Result<(), Error> {
    let reg = host.z_take_pending();
    let value = host.z_materialize_val(reg);
    let cached = match host.z_heap_mut().dup(&value) {
        Ok(dup) => dup,
        Err(err) => {
            host.z_heap_mut().drop_value(value)?;
            return Err(err);
        }
    };
    let rep = cached.representation();
    let execution = host.z_execution();
    let slot = host.z_heap_mut().lazy_state_mut(execution, lazy)?;
    let prev = slot.replace(LazyState::DoneOk(cached));
    if let Some(LazyState::Running { task, .. } | LazyState::RunningLocal { task: Some(task) }) =
        prev
    {
        host.z_heap_mut().drop_value(task)?;
    }
    host.z_store_value(binding, value)?;
    if let Some(waiters) = host.z_lazy_waiters_mut().remove(&lazy.id()) {
        for (wfib, wbind) in waiters {
            let dup = host.z_heap_mut().dup(&rep)?;
            host.z_wake_fiber_with_value(wfib, wbind, dup)?;
        }
    }
    Ok(())
}

/// Completes or hands off an unwinding `LazyComplete` frame depending on whether
/// the failure contains an `Interrupt` reason.
pub fn unwind_lazy<H: LazyHost>(host: &mut H, lazy: &LazyHandle) -> Result<(), Error> {
    let cacheable_id = if let Some(cause) = host.z_failure_ref() {
        let has_int = host
            .z_heap()
            .cause_reasons(cause)?
            .any(|r| matches!(r, Reason::Interrupt { .. }));
        if has_int {
            None
        } else {
            Some(cause.object_id())
        }
    } else {
        None
    };
    if let Some(cause_id) = cacheable_id {
        let cached = host.z_heap_mut().dup_cause_id(cause_id)?;
        let execution = host.z_execution();
        let slot = host.z_heap_mut().lazy_state_mut(execution, lazy)?;
        let prev = slot.replace(LazyState::DoneCause(cached));
        if let Some(
            LazyState::Running { task, .. } | LazyState::RunningLocal { task: Some(task) },
        ) = prev
        {
            host.z_heap_mut().drop_value(task)?;
        }
        if let Some(waiters) = host.z_lazy_waiters_mut().remove(&lazy.id()) {
            for (wfib, _) in waiters {
                let dup = host.z_heap_mut().dup_cause_id(cause_id)?;
                host.z_wake_fiber_with_failure(wfib, dup)?;
            }
        }
        Ok(())
    } else {
        reset_lazy_or_handoff(host, lazy)
    }
}

/// Resets `lazy` to `Pending` on cancellation/interrupt, or hands the thunk to
/// the next still-parked waiter fiber.
pub fn reset_lazy_or_handoff<H: LazyHost>(host: &mut H, lazy: &LazyHandle) -> Result<(), Error> {
    let lazy_id = lazy.id();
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
        let task_dup = {
            let slot = host.z_heap_mut().lazy_state_mut(execution, lazy)?;
            if let Some(LazyState::Running { task, owner }) = slot {
                *owner = wfib;
                let rep = task.representation();
                Some(host.z_heap_mut().dup(&rep)?)
            } else {
                None
            }
        };
        if let Some(task_dup) = task_dup {
            if let Some(rec) = host.z_fiber_table_mut().get_mut(&wfib) {
                rec.parked = None;
            }
            let handle = LazyHandle::from_raw(lazy_id, lazy.execution());
            host.z_await_lazy_handoff(wfib, task_dup, handle, wbind)?;
            host.z_run_queue_push_back(wfib);
            return Ok(());
        }
    }
    let execution = host.z_execution();
    let slot = host.z_heap_mut().lazy_state_mut(execution, lazy)?;
    if let Some(LazyState::Running { task, .. } | LazyState::RunningLocal { task: Some(task) }) =
        slot.take()
    {
        *slot = Some(LazyState::Pending(task));
    }
    Ok(())
}

/// Detaches every `Cell` and `Lazy` slot owned by `cells` and `lazies` into
/// `detached` before releasing any values on execution teardown.
pub fn detach_root_cells_and_lazies<H: LazyHost>(
    heap: &mut Heap,
    cells: &mut Vec<Value>,
    lazies: &mut Vec<Value>,
    detached: &mut Vec<Value>,
    failure: &mut Option<Error>,
) {
    for root in cells.iter() {
        let Value::Object(token) = root else {
            failure.get_or_insert(Error::ExpectedCell);
            continue;
        };
        match heap.k_detach_mutable_root(token.id(), detached) {
            Ok(true) => H::z_record_detached_cell(heap),
            Ok(false) => {}
            Err(error) => {
                failure.get_or_insert(error);
            }
        }
    }
    for root in lazies.iter() {
        let Value::Object(token) = root else {
            failure.get_or_insert(Error::ExpectedLazy);
            continue;
        };
        match heap.object_mut(token.id()).map(|obj| &mut obj.data) {
            Ok(Data::Lazy { state, .. }) => {
                if let Some(prev) = state.take() {
                    match prev {
                        LazyState::Pending(v)
                        | LazyState::Running { task: v, .. }
                        | LazyState::RunningLocal { task: Some(v) }
                        | LazyState::DoneOk(v) => detached.push(v),
                        LazyState::DoneCause(c) => detached.push(c.into_value()),
                        LazyState::RunningLocal { task: None } => {}
                    }
                }
            }
            Ok(_) => {
                failure.get_or_insert(Error::ExpectedLazy);
            }
            Err(error) => {
                failure.get_or_insert(error);
            }
        }
    }
    detached.extend(mem::take(cells));
    detached.extend(mem::take(lazies));
}
