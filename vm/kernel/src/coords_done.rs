//! Shared structured concurrency coordinator completion (`All`, `WaitAll`,
//! `OwnerHookWait`) and teardown cleanup across Reference and Engine VMs.

use std::collections::{BTreeMap, VecDeque};
use std::mem;

use flick_vm_core::{CauseToken, Error, ExitData, ObjectId, Reason, Value};
use flick_vm_stdlib::runtime::context as std_context;
use flick_vm_stdlib::{FuelCounter, primitives};

use crate::async_types::{
    AllMode, CachedCellState, CachedEntry, CoordKind, CoordState, DeferredOutcome, DeferredState,
    FiberGroupState, FiberOutcome, LayerBuildTarget, TimeoutKind,
};
use crate::coords::CoordHost;
use crate::race::{finish_coord_timeout, on_coord_race_done};

/// Dispatches completion when child fiber `child_id` finishes under `coord_id`.
pub fn on_coord_child_done<H: CoordHost>(
    host: &mut H,
    coord_id: usize,
    index: usize,
    child_id: usize,
) -> Result<(), Error> {
    let Some(mut coord) = host.c_coords_mut().remove(&coord_id) else {
        return Ok(());
    };
    match &mut coord.kind {
        CoordKind::All { .. } => on_coord_all_done(host, coord_id, coord, index, child_id),
        CoordKind::Race { .. } => on_coord_race_done(host, coord_id, coord, child_id),
        CoordKind::Timeout { .. } => {
            let LayerBuildTarget::Local(binding) = coord.target else {
                unreachable!("timeout target is local");
            };
            let CoordKind::Timeout {
                child,
                timer_id,
                kind,
                timed_out,
                interrupted_by,
            } = coord.kind
            else {
                unreachable!()
            };
            finish_coord_timeout(
                host,
                coord.parent_fiber,
                binding,
                child,
                timer_id,
                kind,
                timed_out,
                interrupted_by,
            )
        }
        CoordKind::WaitAll { pending, .. } => {
            *pending = pending.saturating_sub(1);
            if *pending == 0 {
                let CoordKind::WaitAll { done_value, .. } = coord.kind else {
                    unreachable!()
                };
                host.c_wake_fiber_build_value(coord.parent_fiber, coord.target, done_value)
            } else {
                host.c_coords_mut().insert(coord_id, coord);
                Ok(())
            }
        }
        CoordKind::OwnerHookWait { owner, pending } => {
            *pending = pending.saturating_sub(1);
            let owner = *owner;
            if *pending == 0 {
                host.c_wake_owner_closer(owner);
            } else {
                host.c_coords_mut().insert(coord_id, coord);
            }
            Ok(())
        }
    }
}

fn on_coord_all_done<H: CoordHost>(
    host: &mut H,
    coord_id: usize,
    mut coord: CoordState<H::Binding>,
    index: usize,
    child_id: usize,
) -> Result<(), Error> {
    let done = match step_coord_all_mut(host, coord_id, &mut coord, index, child_id) {
        Ok(done) => done,
        Err(err) => {
            host.c_coords_mut().insert(coord_id, coord);
            return Err(err);
        }
    };
    if !done {
        host.c_coords_mut().insert(coord_id, coord);
        return Ok(());
    }
    let CoordKind::All {
        mode,
        results,
        first_failure,
        ..
    } = coord.kind
    else {
        unreachable!()
    };
    finish_coord_all(
        host,
        coord.parent_fiber,
        coord.target,
        mode,
        results,
        first_failure,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "disjoint mutable fields of CoordKind::All"
)]
fn step_all_results_child<H: CoordHost>(
    host: &mut H,
    parent: usize,
    child_id: usize,
    slot: &mut Option<Value>,
    first_failure: &mut Option<CauseToken>,
    stopping: &mut bool,
    queued: &mut VecDeque<(usize, Value)>,
    children: &[usize],
) -> Result<(), Error> {
    enum ResOut {
        Ok(Value),
        Fail(ObjectId),
        Running,
    }
    let out = match &host.c_fiber_table()[&child_id].outcome {
        FiberOutcome::Success(v) => ResOut::Ok(v.representation()),
        FiberOutcome::Failure(c) => ResOut::Fail(c.object_id()),
        FiberOutcome::Running => ResOut::Running,
    };
    match out {
        ResOut::Ok(rep) => {
            let dup = host.c_heap_mut().dup(&rep)?;
            *slot = Some(
                host.c_heap_mut()
                    .construct("Prelude.Result.Ok", vec![dup])?,
            );
        }
        ResOut::Fail(cid) => {
            let tmp = host.c_heap_mut().dup_cause_id(cid)?;
            let first_err_rep = {
                let has_die = host
                    .c_heap()
                    .cause_reasons(&tmp)?
                    .any(|r| matches!(r, Reason::Die(_)));
                if has_die {
                    None
                } else {
                    let (heap, fuel) = host.c_heap_and_fuel_mut();
                    heap.first_fail(&tmp, fuel)?
                }
            };
            let dup_err = match first_err_rep {
                Some(rep) => Some(host.c_heap_mut().dup(&rep)?),
                None => None,
            };
            host.c_heap_mut().drop_cause(tmp)?;
            if let Some(dup) = dup_err {
                *slot = Some(
                    host.c_heap_mut()
                        .construct("Prelude.Result.Err", vec![dup])?,
                );
            } else {
                record_coord_failure(
                    host,
                    parent,
                    child_id,
                    first_failure,
                    stopping,
                    queued,
                    children,
                )?;
            }
        }
        ResOut::Running => {}
    }
    Ok(())
}

fn step_coord_all_mut<H: CoordHost>(
    host: &mut H,
    coord_id: usize,
    coord: &mut CoordState<H::Binding>,
    index: usize,
    child_id: usize,
) -> Result<bool, Error> {
    let parent = coord.parent_fiber;
    let CoordKind::All {
        mode,
        queued,
        children,
        results,
        first_failure,
        stopping,
        pending,
        owner,
    } = &mut coord.kind
    else {
        unreachable!()
    };
    *pending = pending.saturating_sub(1);
    match mode {
        AllMode::Exits | AllMode::AwaitAll => {
            let exit = host.c_fiber_outcome_to_exit(child_id)?;
            results[index] = Some(exit);
        }
        AllMode::Results => {
            step_all_results_child(
                host,
                parent,
                child_id,
                &mut results[index],
                first_failure,
                stopping,
                queued,
                children,
            )?;
        }
        _ => {
            let ok_rep = match &host.c_fiber_table()[&child_id].outcome {
                FiberOutcome::Success(v) => Some(Some(v.representation())),
                FiberOutcome::Failure(_) => Some(None),
                FiberOutcome::Running => None,
            };
            match ok_rep {
                Some(Some(rep)) => {
                    if !*stopping {
                        results[index] = Some(host.c_heap_mut().dup(&rep)?);
                    }
                }
                Some(None) => {
                    record_coord_failure(
                        host,
                        parent,
                        child_id,
                        first_failure,
                        stopping,
                        queued,
                        children,
                    )?;
                }
                None => {}
            }
        }
    }
    if !*stopping && let Some((next_idx, next_task)) = queued.pop_front() {
        let services = host.c_fiber_services_for_spawn(parent)?;
        let refs = host.c_fiber_refs_for_spawn(parent)?;
        let ev = host.c_fiber_evidence(parent);
        let next_child = host.c_spawn_raw_fiber(*owner, ev, next_task, services, refs, 0)?;
        if let Some(rec) = host.c_fiber_table_mut().get_mut(&next_child) {
            rec.coord_parent = Some((coord_id, next_idx));
        }
        children.push(next_child);
        *pending += 1;
    }
    Ok(*pending == 0)
}

fn record_coord_failure<H: CoordHost>(
    host: &mut H,
    parent: usize,
    child_id: usize,
    first_failure: &mut Option<CauseToken>,
    stopping: &mut bool,
    queued: &mut VecDeque<(usize, Value)>,
    children: &[usize],
) -> Result<(), Error> {
    let FiberOutcome::Failure(c) = &host.c_fiber_table()[&child_id].outcome else {
        return Ok(());
    };
    let cid = c.object_id();
    let dup = host.c_heap_mut().dup_cause_id(cid)?;
    if *stopping {
        let without = {
            let (heap, fuel) = host.c_heap_and_fuel_mut();
            primitives::without_interrupts_cause(heap, &dup, &mut FuelCounter(fuel))
        };
        host.c_heap_mut().drop_cause(dup)?;
        if let Some(rest) = without? {
            if let Some(prev) = first_failure.take() {
                let joined = {
                    let (heap, fuel) = host.c_heap_and_fuel_mut();
                    primitives::join_causes(heap, &prev, &rest, &mut FuelCounter(fuel))
                };
                host.c_heap_mut().drop_cause(prev)?;
                host.c_heap_mut().drop_cause(rest)?;
                let joined = joined?;
                let elected = {
                    let (heap, fuel) = host.c_heap_and_fuel_mut();
                    heap.elect_failure(&joined, fuel)
                };
                let elected = match elected {
                    Ok(Some(e)) => {
                        host.c_heap_mut().drop_cause(joined)?;
                        e
                    }
                    Ok(None) => joined,
                    Err(err) => {
                        host.c_heap_mut().drop_cause(joined)?;
                        return Err(err);
                    }
                };
                *first_failure = Some(elected);
            } else {
                *first_failure = Some(rest);
            }
        }
    } else {
        *stopping = true;
        *first_failure = Some(dup);
        let dropped: Vec<Value> = queued.drain(..).map(|(_, t)| t).collect();
        host.c_heap_mut().drop_values(dropped)?;
        for &other in children {
            if other != child_id {
                host.c_request_interrupt(other, parent as u64)?;
            }
        }
    }
    Ok(())
}

fn finish_coord_all<H: CoordHost>(
    host: &mut H,
    parent: usize,
    target: LayerBuildTarget<H::Binding>,
    mode: AllMode,
    results: Vec<Option<Value>>,
    first_failure: Option<CauseToken>,
) -> Result<(), Error> {
    if let Some(mut cause) = first_failure {
        let vals: Vec<Value> = results.into_iter().flatten().collect();
        host.c_heap_mut().drop_values(vals)?;
        if let AllMode::MergeLayers {
            scopes,
            parent_owner,
            or_die,
        } = mode
        {
            for sub_owner in scopes {
                host.c_owners_add_finalizer_close_child(parent_owner, sub_owner);
            }
            if or_die {
                let converted = {
                    let (heap, fuel) = host.c_heap_and_fuel_mut();
                    primitives::fails_to_dies_cause(heap, &cause, &mut FuelCounter(fuel))
                };
                host.c_heap_mut().drop_cause(cause)?;
                cause = converted?;
            }
        }
        return host.c_wake_fiber_build_failure(parent, target, cause);
    }
    let items: Vec<Value> = results
        .into_iter()
        .map(|o| o.unwrap_or(Value::Unit))
        .collect();
    let value = match mode {
        AllMode::Pair => host.c_heap_mut().construct("$tuple", items)?,
        AllMode::List
        | AllMode::Results
        | AllMode::Exits
        | AllMode::JoinAll
        | AllMode::AwaitAll => host.c_heap_mut().construct("$list", items)?,
        AllMode::MergeLayers {
            scopes,
            parent_owner,
            ..
        } => {
            for sub_owner in scopes {
                host.c_owners_add_finalizer_close_child(parent_owner, sub_owner);
            }
            std_context::merge_context_values(host.c_heap_mut(), items)?
        }
    };
    host.c_wake_fiber_build_value(parent, target, value)
}

/// Drains every retained heap root across deferreds, cached cells, coordinators,
/// and fiber groups on machine teardown.
pub fn cleanup_coords_and_groups<B>(
    deferreds: &mut BTreeMap<usize, DeferredState<B>>,
    cached_cells: &mut BTreeMap<usize, CachedCellState>,
    coords: &mut BTreeMap<usize, CoordState<B>>,
    fiber_groups: &mut BTreeMap<usize, FiberGroupState<B>>,
    roots: &mut Vec<Value>,
) {
    for def in mem::take(deferreds).into_values() {
        if let Some(outcome) = def.outcome {
            match outcome {
                DeferredOutcome::Exit(ExitData::Success(v) | ExitData::Failure(v))
                | DeferredOutcome::Task(v) => roots.push(v),
            }
        }
    }
    for cell in mem::take(cached_cells).into_values() {
        roots.push(cell.task);
        if let CachedEntry::Ready { value, .. } = cell.entry {
            roots.push(value);
        }
    }
    for coord in mem::take(coords).into_values() {
        match coord.kind {
            CoordKind::All {
                queued,
                results,
                first_failure,
                ..
            } => {
                roots.extend(queued.into_iter().map(|(_, t)| t));
                roots.extend(results.into_iter().flatten());
                if let Some(c) = first_failure {
                    roots.push(c.into_value());
                }
            }
            CoordKind::Race {
                winner, failures, ..
            } => {
                if let Some(w) = winner {
                    match w {
                        FiberOutcome::Success(v) => roots.push(v),
                        FiberOutcome::Failure(c) => roots.push(c.into_value()),
                        FiberOutcome::Running => {}
                    }
                }
                if let Some(f) = failures {
                    roots.push(f.into_value());
                }
            }
            CoordKind::Timeout { kind, .. } => {
                if let TimeoutKind::OrElse(fb) = kind {
                    roots.push(fb);
                }
            }
            CoordKind::WaitAll { done_value, .. } => roots.push(done_value),
            CoordKind::OwnerHookWait { .. } => {}
        }
    }
    for grp in mem::take(fiber_groups).into_values() {
        roots.extend(grp.entries.into_values().filter_map(|e| e.key));
        if let Some(f) = grp.first_failure {
            roots.push(f.into_value());
        }
    }
}
