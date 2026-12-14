//! Shared `FiberGroup` shutdown, joining, await-empty, and child-completion
//! handling across Reference and Engine VMs.

use std::mem;

use flick_vm_core::causes::StoredReason;
use flick_vm_core::{CauseToken, Data, Error, Value};

use crate::async_types::{
    CoordKind, CoordState, FiberOutcome, FiberWaitKind, FiberWaiter, LayerBuildTarget, ParkReason,
};
use crate::fiber_groups::{FiberGroupHost, fiber_group_id_of};

/// Drains entries, interrupts active children, and wakes join/empty waiters for
/// group `id`.
pub fn drain_group_for_stop<H: FiberGroupHost>(
    host: &mut H,
    id: usize,
    mark_closed: bool,
) -> Result<Vec<usize>, Error> {
    let Some(g) = host.g_groups_mut().get_mut(&id) else {
        return Ok(Vec::new());
    };
    if mark_closed {
        g.closed = true;
    }
    let entries = mem::take(&mut g.entries);
    let join_waiters = if mark_closed {
        mem::take(&mut g.join_waiters)
    } else {
        Vec::new()
    };
    let empty_waiters = mem::take(&mut g.empty_waiters);
    let mut fids = Vec::with_capacity(entries.len());
    let mut keys = Vec::new();
    for entry in entries.into_values() {
        fids.push(entry.fiber_id);
        if let Some(k) = entry.key {
            keys.push(k);
        }
    }
    host.g_heap_mut().drop_values(keys)?;
    let me = host.g_active_fiber();
    for &fid in &fids {
        host.g_request_interrupt(fid, me as u64)?;
    }
    for (wf, wb) in join_waiters {
        host.g_wake_fiber_with_value(wf, wb, Value::Unit)?;
    }
    for (wf, wb) in empty_waiters {
        host.g_wake_fiber_with_value(wf, wb, Value::Unit)?;
    }
    Ok(fids)
}

/// Stops/clears group `id` and parks until all running group children finish.
pub fn stop_fiber_group<H: FiberGroupHost>(
    host: &mut H,
    id: usize,
    mark_closed: bool,
    binding: H::Binding,
) -> Result<(), Error> {
    let fids = drain_group_for_stop(host, id, mark_closed)?;
    let coord_id = host.g_alloc_coord_id();
    let me = host.g_active_fiber();
    let mut pending = 0;
    for (idx, fid) in fids.into_iter().enumerate() {
        if host
            .g_fiber_table()
            .get(&fid)
            .is_some_and(|r| matches!(r.outcome, FiberOutcome::Running))
        {
            if let Some(rec) = host.g_fiber_table_mut().get_mut(&fid) {
                rec.waiters.push(FiberWaiter {
                    fiber: me,
                    kind: FiberWaitKind::CoordDone {
                        coord_id,
                        index: idx,
                    },
                });
            }
            pending += 1;
        }
    }
    if pending == 0 {
        return host.g_store_unit(binding);
    }
    host.g_coords_mut().insert(
        coord_id,
        CoordState {
            parent_fiber: me,
            target: LayerBuildTarget::Local(binding),
            kind: CoordKind::WaitAll {
                pending,
                done_value: Value::Unit,
            },
        },
    );
    host.g_park_current(ParkReason::Coord { coord_id })
}

/// Runs a C1/C3 `StopFiberGroup` owner hook, returning `Some(coord_id)` if
/// closing `owner` must wait for group children.
pub fn stop_fiber_group_for_close<H: FiberGroupHost>(
    host: &mut H,
    group_id: usize,
    owner: usize,
) -> Result<Option<usize>, Error> {
    let fids = drain_group_for_stop(host, group_id, true)?;
    let coord_id = host.g_alloc_coord_id();
    let me = host.g_active_fiber();
    let mut pending = 0;
    for (idx, fid) in fids.into_iter().enumerate() {
        if host
            .g_fiber_table()
            .get(&fid)
            .is_some_and(|r| matches!(r.outcome, FiberOutcome::Running))
        {
            if let Some(rec) = host.g_fiber_table_mut().get_mut(&fid) {
                rec.waiters.push(FiberWaiter {
                    fiber: me,
                    kind: FiberWaitKind::CoordDone {
                        coord_id,
                        index: idx,
                    },
                });
            }
            pending += 1;
        }
    }
    if pending == 0 {
        return Ok(None);
    }
    host.g_coords_mut().insert(
        coord_id,
        CoordState {
            parent_fiber: me,
            target: LayerBuildTarget::Top,
            kind: CoordKind::OwnerHookWait { owner, pending },
        },
    );
    Ok(Some(coord_id))
}

/// Joins a `FiberGroup`, failing immediately if any child previously failed.
pub fn exec_group_join<H: FiberGroupHost>(
    host: &mut H,
    grp_val: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let id = fiber_group_id_of(host.g_heap(), host.g_execution(), &grp_val)?;
    host.g_heap_mut().drop_value(grp_val)?;
    let first_id = host.g_groups()[&id]
        .first_failure
        .as_ref()
        .map(CauseToken::object_id);
    if let Some(cid) = first_id {
        let dup = host.g_heap_mut().dup_cause_id(cid)?;
        host.g_set_failure_elected(dup);
        return Ok(());
    }
    if host.g_groups()[&id].closed {
        return host.g_store_unit(binding);
    }
    let me = host.g_active_fiber();
    host.g_groups_mut()
        .get_mut(&id)
        .expect("group")
        .join_waiters
        .push((me, binding));
    host.g_park_current(ParkReason::FiberGroupJoin)
}

/// Parks until `FiberGroup` becomes empty.
pub fn exec_group_await_empty<H: FiberGroupHost>(
    host: &mut H,
    grp_val: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let id = fiber_group_id_of(host.g_heap(), host.g_execution(), &grp_val)?;
    host.g_heap_mut().drop_value(grp_val)?;
    if host.g_groups()[&id].entries.is_empty() {
        return host.g_store_unit(binding);
    }
    let me = host.g_active_fiber();
    host.g_groups_mut()
        .get_mut(&id)
        .expect("group")
        .empty_waiters
        .push((me, binding));
    host.g_park_current(ParkReason::FiberGroupEmpty)
}

/// Removes a finished group entry and notifies join/empty waiters as needed.
pub fn on_group_child_done<H: FiberGroupHost>(
    host: &mut H,
    group_id: usize,
    entry_id: usize,
    child_id: usize,
) -> Result<(), Error> {
    let removed = host
        .g_groups_mut()
        .get_mut(&group_id)
        .and_then(|g| g.entries.remove(&entry_id));
    let prop_int = if let Some(entry) = removed {
        if let Some(k) = entry.key {
            host.g_heap_mut().drop_value(k)?;
        }
        entry.propagate_interruption
    } else {
        return Ok(());
    };
    record_group_child_failure(host, group_id, child_id, prop_int)?;
    if host
        .g_groups()
        .get(&group_id)
        .is_some_and(|g| g.entries.is_empty())
    {
        let waiters = mem::take(
            &mut host
                .g_groups_mut()
                .get_mut(&group_id)
                .expect("group")
                .empty_waiters,
        );
        for (wf, wb) in waiters {
            host.g_wake_fiber_with_value(wf, wb, Value::Unit)?;
        }
    }
    Ok(())
}

/// Records the first non-ignored child failure onto `group_id` and wakes any
/// blocked `join` waiters with that cause.
pub fn record_group_child_failure<H: FiberGroupHost>(
    host: &mut H,
    group_id: usize,
    child_id: usize,
    prop_int: bool,
) -> Result<(), Error> {
    let FiberOutcome::Failure(c) = &host.g_fiber_table()[&child_id].outcome else {
        return Ok(());
    };
    let cid = c.object_id();
    let int_only = {
        let token = host.g_heap().object(cid)?;
        let Data::Cause(cause_data) = &token.data else {
            return Err(Error::ExpectedCause);
        };
        !cause_data.reasons.is_empty()
            && cause_data
                .reasons
                .iter()
                .all(|r| matches!(r, StoredReason::Interrupt { .. }))
    };
    if int_only && !prop_int {
        return Ok(());
    }
    if host.g_groups()[&group_id].first_failure.is_some() {
        return Ok(());
    }
    let dup = host.g_heap_mut().dup_cause_id(cid)?;
    let waiters = {
        let g = host.g_groups_mut().get_mut(&group_id).expect("group");
        g.first_failure = Some(dup);
        mem::take(&mut g.join_waiters)
    };
    let failure_id = host.g_groups()[&group_id]
        .first_failure
        .as_ref()
        .expect("fail")
        .object_id();
    for (wf, _wb) in waiters {
        let c_dup = host.g_heap_mut().dup_cause_id(failure_id)?;
        host.g_wake_fiber_with_failure(wf, c_dup)?;
    }
    Ok(())
}
