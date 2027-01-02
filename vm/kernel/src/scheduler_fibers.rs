//! Shared child-fiber completion, supervisor spawning, waiter wakeup, exit
//! formatting, and root defect combining across Reference and Engine VMs.

use std::mem;

use flick_vm_core::Error;

use crate::async_types::{FiberOutcome, FiberWaitKind, FiberWaiter, ParkReason, SupervisorHook};
use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::scheduler::{SchedulerHost, schedule_next};
use crate::signals::ended_wait;
use crate::value::{KernelCause, KernelValue};

/// Joins any pending supervisor/root defects onto `base`.
pub fn combine_root_defects<H: SchedulerHost>(
    host: &mut H,
    base: Option<H::Cause>,
) -> Result<Option<H::Cause>, Error> {
    let mut acc = base;
    while !host.s_root_defects_mut().is_empty() {
        let defect = host.s_root_defects_mut().remove(0);
        acc = Some(match acc {
            None => defect,
            Some(prev) => {
                let res = {
                    let (heap, fuel) = host.s_heap_and_fuel_mut();
                    heap.k_join_causes(&prev, &defect, fuel)
                };
                host.s_heap_mut().k_drop_cause(prev)?;
                host.s_heap_mut().k_drop_cause(defect)?;
                res?
            }
        });
    }
    Ok(acc)
}

/// Records `fid`'s completion outcome, runs any supervisor hook or decrements
/// owner watcher counts, and notifies coordinator/group/fiber waiters.
pub fn record_child_fiber_completion<H: SchedulerHost>(
    host: &mut H,
    fid: usize,
    outcome: FiberOutcome<H::Val, H::Cause>,
) -> Result<(), Error> {
    host.s_debug_fiber_ended(fid);
    let Some(rec) = host.s_fiber_table_mut().get_mut(&fid) else {
        return drop_fiber_outcome(host, outcome);
    };
    let waiters = mem::take(&mut rec.waiters);
    let supervisor = rec.supervisor.take();
    let coord_parent = rec.coord_parent.take();
    let group_watchers = mem::take(&mut rec.group_watchers);
    let sup_owner = rec.is_supervisor_of.take();
    let child_owner = rec.owner.take();
    rec.outcome = outcome;

    if let Some(owner) = sup_owner {
        record_supervisor_finish(host, fid, owner)?;
    }
    notify_child_owner_and_supervisor(host, fid, child_owner, supervisor)?;

    for (group_id, entry_key) in group_watchers {
        host.s_on_group_child_done(group_id, entry_key, fid)?;
    }
    if let Some((coord_id, idx)) = coord_parent {
        host.s_on_coord_child_done(coord_id, idx, fid)?;
    }
    for waiter in waiters {
        notify_fiber_waiter(host, fid, waiter)?;
    }
    host.s_on_pending_host_cb(fid)
}

fn record_supervisor_finish<H: SchedulerHost>(
    host: &mut H,
    fid: usize,
    owner: usize,
) -> Result<(), Error> {
    if let FiberOutcome::Failure(cause) = &host.s_fiber_table()[&fid].outcome {
        let id = cause.object_id();
        let dup = host.s_heap_mut().k_dup_cause_id(id)?;
        host.s_root_defects_mut().push(dup);
    }
    decrement_owner_watchers(host, owner);
    Ok(())
}

fn notify_child_owner_and_supervisor<H: SchedulerHost>(
    host: &mut H,
    fid: usize,
    child_owner: Option<usize>,
    supervisor: Option<SupervisorHook<H::Val>>,
) -> Result<(), Error> {
    if let Some(owner) = child_owner {
        host.s_owners_mut()[owner].children.remove(&fid);
        if let Some(sup) = supervisor {
            if let FiberOutcome::Failure(cause) = &host.s_fiber_table()[&fid].outcome {
                let id = cause.object_id();
                let dup = host.s_heap_mut().k_dup_cause_id(id)?;
                let cause_val = host.s_heap_mut().k_cause_to_val(dup);
                let ev = host.s_owner_evidence(sup.owner);
                let sup_id = host.s_spawn_supervisor_fiber(
                    sup.owner,
                    ev,
                    sup.callback,
                    cause_val,
                    sup.services,
                )?;
                if let Some(srec) = host.s_fiber_table_mut().get_mut(&sup_id) {
                    srec.is_supervisor_of = Some(owner);
                }
            } else {
                host.s_heap_mut().k_drop(sup.callback)?;
                host.s_heap_mut().k_drop_values(sup.services)?;
                decrement_owner_watchers(host, owner);
            }
        } else {
            decrement_owner_watchers(host, owner);
        }
    } else if let Some(sup) = supervisor {
        host.s_heap_mut().k_drop(sup.callback)?;
        host.s_heap_mut().k_drop_values(sup.services)?;
    }
    Ok(())
}

fn decrement_owner_watchers<H: SchedulerHost>(host: &mut H, owner: usize) {
    let owners = host.s_owners_mut();
    owners[owner].watchers = owners[owner].watchers.saturating_sub(1);
    if owners[owner].watchers == 0 {
        host.s_wake_owner_closer(owner);
    }
}

/// Completes the active child fiber and advances the scheduler.
pub fn complete_child_fiber<H: SchedulerHost>(
    host: &mut H,
    outcome: FiberOutcome<H::Val, H::Cause>,
) -> Result<(), Error> {
    let fid = host.s_active_fiber();
    record_child_fiber_completion(host, fid, outcome)?;
    schedule_next(host, true)
}

fn notify_fiber_waiter<H: SchedulerHost>(
    host: &mut H,
    child_id: usize,
    waiter: FiberWaiter<H::Binding>,
) -> Result<(), Error> {
    if let FiberWaitKind::CoordDone { coord_id, index } = waiter.kind {
        return host.s_on_coord_child_done(coord_id, index, child_id);
    }
    let is_waiting = host.s_fiber_table().get(&waiter.fiber).is_some_and(
        |r| matches!(r.parked, Some(ParkReason::Fiber { target }) if target == child_id),
    );
    if !is_waiting {
        return Ok(());
    }
    let outcome = &host.s_fiber_table()[&child_id].outcome;
    match ended_wait(host.s_heap(), outcome, waiter.kind)? {
        FiberWaitKind::Interrupt(binding) => {
            host.s_wake_fiber_with_value(waiter.fiber, binding, H::Val::unit())
        }
        FiberWaitKind::Join(binding) => {
            enum JoinNext<V, C> {
                Success(V),
                Failure(C),
                Running,
            }
            let next = match &host.s_fiber_table()[&child_id].outcome {
                FiberOutcome::Success(v) => {
                    let rep = v.clone_rep();
                    JoinNext::Success(host.s_heap_mut().k_dup(&rep)?)
                }
                FiberOutcome::Failure(c) => {
                    let id = c.object_id();
                    JoinNext::Failure(host.s_heap_mut().k_dup_cause_id(id)?)
                }
                FiberOutcome::Running => JoinNext::Running,
            };
            match next {
                JoinNext::Success(dup) => host.s_wake_fiber_with_value(waiter.fiber, binding, dup),
                JoinNext::Failure(dup) => host.s_wake_fiber_with_failure(waiter.fiber, dup),
                JoinNext::Running => Ok(()),
            }
        }
        FiberWaitKind::Await(binding) => {
            let exit = fiber_outcome_to_exit(host, child_id)?;
            host.s_wake_fiber_with_value(waiter.fiber, binding, exit)
        }
        FiberWaitKind::CoordDone { .. } => unreachable!(),
    }
}

/// Wraps fiber `fid`'s completion outcome into `Exit.Success` / `Exit.Failure`.
pub fn fiber_outcome_to_exit<H: SchedulerHost>(host: &mut H, fid: usize) -> Result<H::Val, Error> {
    // Call sites with KernelRuntimeHeap should call fiber_outcome_to_exit; if called
    // via Await waiter notify, extract via KernelHeap by wrapping failure/success.
    enum ExitNext<V, C> {
        Success(V),
        Failure(C),
    }
    let next = match &host.s_fiber_table()[&fid].outcome {
        FiberOutcome::Success(v) => {
            let rep = v.clone_rep();
            ExitNext::Success(host.s_heap_mut().k_dup(&rep)?)
        }
        FiberOutcome::Failure(c) => {
            let id = c.object_id();
            ExitNext::Failure(host.s_heap_mut().k_dup_cause_id(id)?)
        }
        FiberOutcome::Running => return Err(Error::ExpectedFiber),
    };
    let heap = host.s_heap_mut();
    match next {
        ExitNext::Success(dup) => Ok(heap.k_alloc_exit(true, dup)),
        ExitNext::Failure(dup) => {
            let v = heap.k_cause_to_val(dup);
            Ok(heap.k_alloc_exit(false, v))
        }
    }
}

fn drop_fiber_outcome<H: SchedulerHost>(
    host: &mut H,
    outcome: FiberOutcome<H::Val, H::Cause>,
) -> Result<(), Error> {
    match outcome {
        FiberOutcome::Running => Ok(()),
        FiberOutcome::Success(v) => host.s_heap_mut().k_drop(v),
        FiberOutcome::Failure(c) => host.s_heap_mut().k_drop_cause(c),
    }
}
