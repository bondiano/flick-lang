//! Dynamic `Layer` parallel merge-all, build completion/discard, and `MemoMap`
//! teardown/observer release shared across Reference and Engine VMs.

use std::collections::{BTreeMap, VecDeque};
use std::mem;

use flick_vm_core::{Data, Error, Heap, ObjectId, Value};
use flick_vm_stdlib::FuelCounter;
use flick_vm_stdlib::primitives;
use flick_vm_stdlib::runtime::coop::MEMO_REF_KEY;

use crate::async_types::{
    AllMode, CoordKind, CoordState, FiberRecord, LayerBuildTarget, MemoEntryState, MemoMapState,
    ParkReason,
};
use crate::evidence::{OwnerEvidence, owner_handle};
use crate::layer_build::deliver_layer_build_ok;
use crate::layers::{LayerBuildFinishArgs, LayerHost, ParkedLayerBuildSpec};
use crate::scopes::{Finalizer, OwnerState, ScopeOutcome};

/// Installs `memo_id` as the active fiber's `MEMO_REF_KEY`, returning any previous value.
pub fn set_fiber_memo<H: LayerHost>(host: &mut H, memo_id: usize) -> Option<Value> {
    let execution = host.l_execution();
    let val = host.l_heap_mut().allocate(Data::MemoMap {
        execution,
        id: memo_id,
    });
    host.l_fiber_refs_mut().insert(MEMO_REF_KEY.to_owned(), val)
}

/// Restores `MEMO_REF_KEY` on the active fiber, dropping the displaced value.
pub fn restore_fiber_memo<H: LayerHost>(host: &mut H, prev: Option<Value>) -> Result<(), Error> {
    let replaced = match prev {
        Some(v) => host.l_fiber_refs_mut().insert(MEMO_REF_KEY.to_owned(), v),
        None => host.l_fiber_refs_mut().remove(MEMO_REF_KEY),
    };
    if let Some(old) = replaced {
        host.l_heap_mut().drop_value(old)?;
    }
    Ok(())
}

/// Launches concurrent child fibers to build each layer in `layers` and merge
/// their built contexts in order.
pub fn start_layer_merge_all<H: LayerHost>(
    host: &mut H,
    layers: Vec<Value>,
    memo_id: usize,
    parent_owner: usize,
    or_die: bool,
    target: LayerBuildTarget<H::Binding>,
) -> Result<(), Error> {
    let total = layers.len();
    let mut scopes = Vec::with_capacity(total);
    for _ in 0..total {
        let scope = host.l_owners_mut().len();
        host.l_owners_mut().push(OwnerState::default());
        scopes.push(scope);
    }
    let coord_id = host.l_alloc_coord_id();
    let parent = host.l_active_fiber();
    let execution = host.l_execution();
    let mut children = Vec::with_capacity(total);
    for (idx, (layer, sub_owner)) in layers.into_iter().zip(scopes.iter().copied()).enumerate() {
        let services = host.l_snapshot_services_for_merge()?;
        let mut refs = host.l_snapshot_refs_for_merge()?;
        let memo_val = host.l_heap_mut().allocate(Data::MemoMap {
            execution,
            id: memo_id,
        });
        if let Some(old) = refs.insert(MEMO_REF_KEY.to_owned(), memo_val) {
            host.l_heap_mut().drop_value(old)?;
        }
        let child_id = host.l_alloc_fiber_id();
        let ev = Some(OwnerEvidence::from_owner(&owner_handle(
            host.l_heap(),
            execution,
            sub_owner,
        )));
        host.l_insert_parked_layer_build(ParkedLayerBuildSpec {
            fiber: child_id,
            owner: sub_owner,
            ev,
            services,
            refs,
            layer,
            memo_id,
        });
        let mut rec = FiberRecord::root();
        rec.coord_parent = Some((coord_id, idx));
        host.l_fiber_table_mut().insert(child_id, rec);
        host.l_run_queue_push_back(child_id);
        children.push(child_id);
    }
    host.l_coords_mut().insert(
        coord_id,
        CoordState {
            parent_fiber: parent,
            target,
            kind: CoordKind::All {
                mode: AllMode::MergeLayers {
                    scopes,
                    parent_owner,
                    or_die,
                },
                queued: VecDeque::new(),
                children,
                results: (0..total).map(|_| None).collect(),
                first_failure: None,
                stopping: false,
                pending: total,
                owner: parent_owner,
            },
        },
    );
    host.l_park_current(ParkReason::Coord { coord_id })
}

/// Completes a successful dynamic layer build frame and wakes any memo waiters.
pub fn complete_layer_build_ok<H: LayerHost>(
    host: &mut H,
    args: LayerBuildFinishArgs<H::Binding>,
) -> Result<(), Error> {
    let ctx = host.l_take_pending_value()?;
    host.l_set_current_owner(args.prev_owner);
    host.l_set_current_evidence(args.prev_ev);
    restore_fiber_memo(host, args.prev_memo)?;
    if let Some((mid, lid)) = args.memo_entry {
        let cached = host.l_heap_mut().dup(&ctx)?;
        let waiters = if let Some(entry) = host
            .l_memo_maps_mut()
            .get_mut(&mid)
            .and_then(|m| m.entries.get_mut(&lid))
            .filter(|e| e.scope_owner == args.inner_owner)
        {
            let old = mem::replace(&mut entry.state, MemoEntryState::Ready(cached));
            if let MemoEntryState::Building { waiters } = old {
                waiters
            } else {
                Vec::new()
            }
        } else {
            host.l_heap_mut().drop_value(cached)?;
            Vec::new()
        };
        for (wf, _or_die, wt) in waiters {
            let dup = host.l_heap_mut().dup(&ctx)?;
            host.l_wake_fiber_build_value(wf, wt, dup)?;
        }
    } else {
        host.l_owners_mut()[args.parent_scope]
            .finalizers
            .push(Finalizer::CloseChildOwner(args.inner_owner));
    }
    deliver_layer_build_ok(host, args.target, ctx)
}

/// Completes a failed dynamic layer build frame, caches failure for memo waiters,
/// and initiates scope closing/defect election.
pub fn complete_layer_build_err<H: LayerHost>(
    host: &mut H,
    args: LayerBuildFinishArgs<H::Binding>,
) -> Result<(), Error> {
    host.l_set_current_owner(args.prev_owner);
    host.l_set_current_evidence(args.prev_ev);
    restore_fiber_memo(host, args.prev_memo)?;
    let mut cause = host.l_take_failure();
    if let Some((mid, lid)) = args.memo_entry {
        let cached = host.l_heap_mut().dup_cause(&cause)?;
        let waiters = if let Some(entry) = host
            .l_memo_maps_mut()
            .get_mut(&mid)
            .and_then(|m| m.entries.get_mut(&lid))
            .filter(|e| e.scope_owner == args.inner_owner)
        {
            let old = mem::replace(&mut entry.state, MemoEntryState::Failed(cached));
            if let MemoEntryState::Building { waiters } = old {
                waiters
            } else {
                Vec::new()
            }
        } else {
            host.l_heap_mut().drop_cause(cached)?;
            Vec::new()
        };
        for (wf, w_or_die, wt) in waiters {
            let mut dup = host.l_heap_mut().dup_cause(&cause)?;
            if w_or_die {
                let conv = {
                    let (heap, fuel) = host.l_heap_and_fuel_mut();
                    primitives::fails_to_dies_cause(heap, &dup, &mut FuelCounter(fuel))
                };
                host.l_heap_mut().drop_cause(dup)?;
                dup = match conv {
                    Ok(c) => c,
                    Err(err) => {
                        host.l_heap_mut().drop_cause(cause)?;
                        return Err(err);
                    }
                };
            }
            host.l_wake_fiber_build_failure(wf, wt, dup)?;
        }
    }
    if args.or_die {
        let conv = {
            let (heap, fuel) = host.l_heap_and_fuel_mut();
            primitives::fails_to_dies_cause(heap, &cause, &mut FuelCounter(fuel))
        };
        host.l_heap_mut().drop_cause(cause)?;
        cause = conv?;
    }
    if let LayerBuildTarget::Provide(pid) = args.target
        && let Some(pp) = host.l_pending_provides_mut().remove(&pid)
    {
        host.l_heap_mut().drop_value(pp.body_thunk)?;
        restore_fiber_memo(host, pp.prev_memo)?;
        host.l_set_current_evidence(pp.saved_evidence);
        host.l_owners_mut()[pp.owner]
            .finalizers
            .push(Finalizer::CloseChildOwner(args.inner_owner));
        return host.l_begin_close_scope_elect(
            pp.owner,
            pp.previous,
            ScopeOutcome::Failure(cause),
            true,
        );
    }
    host.l_begin_close_scope_elect(
        args.inner_owner,
        args.prev_owner,
        ScopeOutcome::Failure(cause),
        true,
    )
}

/// Discards an in-flight `LayerBuildFinish` frame when interrupted/abandoned.
pub fn discard_layer_build_finish<H: LayerHost>(
    host: &mut H,
    args: LayerBuildFinishArgs<H::Binding>,
    roots: Vec<Value>,
) -> Result<(), Error> {
    host.l_set_current_owner(args.prev_owner);
    host.l_set_current_evidence(args.prev_ev);
    restore_fiber_memo(host, args.prev_memo)?;
    host.l_heap_mut().drop_values(roots)?;
    if let Some((mid, lid)) = args.memo_entry {
        let removed_entry = host
            .l_memo_maps_mut()
            .get_mut(&mid)
            .filter(|memo| {
                memo.entries
                    .get(&lid)
                    .is_some_and(|e| e.scope_owner == args.inner_owner)
            })
            .and_then(|memo| memo.entries.remove(&lid));
        if let Some(entry) = removed_entry {
            match entry.state {
                MemoEntryState::Building { waiters } => {
                    if !waiters.is_empty() {
                        let by = host.l_active_fiber() as u64;
                        let base = host.l_interrupt_cause(by)?;
                        for (wf, w_or_die, wt) in waiters {
                            let mut dup = host.l_heap_mut().dup_cause(&base)?;
                            if w_or_die {
                                let conv = {
                                    let (heap, fuel) = host.l_heap_and_fuel_mut();
                                    primitives::fails_to_dies_cause(
                                        heap,
                                        &dup,
                                        &mut FuelCounter(fuel),
                                    )
                                };
                                host.l_heap_mut().drop_cause(dup)?;
                                dup = match conv {
                                    Ok(c) => c,
                                    Err(err) => {
                                        host.l_heap_mut().drop_cause(base)?;
                                        return Err(err);
                                    }
                                };
                            }
                            host.l_wake_fiber_build_failure(wf, wt, dup)?;
                        }
                        host.l_heap_mut().drop_cause(base)?;
                    }
                }
                MemoEntryState::Ready(v) => host.l_heap_mut().drop_value(v)?,
                MemoEntryState::Failed(c) => host.l_heap_mut().drop_cause(c)?,
            }
        }
    }
    if let LayerBuildTarget::Provide(pid) = args.target
        && let Some(pp) = host.l_pending_provides_mut().remove(&pid)
    {
        host.l_heap_mut().drop_value(pp.body_thunk)?;
        restore_fiber_memo(host, pp.prev_memo)?;
        host.l_set_current_evidence(pp.saved_evidence);
        if !host.l_owners_mut()[args.inner_owner].is_closed() {
            host.l_owners_mut()[pp.owner]
                .finalizers
                .push(Finalizer::CloseChildOwner(args.inner_owner));
        }
        if host.l_owner_needs_async_close(pp.owner) {
            let paused = host.l_take_discard();
            return host.l_begin_close_scope_elect(
                pp.owner,
                pp.previous,
                ScopeOutcome::Discard(Box::new(paused)),
                false,
            );
        }
        host.l_close_extra_owner(pp.owner)?;
        host.l_close_owner_sync(pp.owner)?;
        host.l_set_current_owner(pp.previous);
        return Ok(());
    }
    if host.l_owner_needs_async_close(args.inner_owner) {
        let paused = host.l_take_discard();
        return host.l_begin_close_scope_elect(
            args.inner_owner,
            args.prev_owner,
            ScopeOutcome::Discard(Box::new(paused)),
            false,
        );
    }
    host.l_close_extra_owner(args.inner_owner)?;
    host.l_close_owner_sync(args.inner_owner)
}

/// Decrements a memo entry's observer count and frees the cached layer value
/// (returning its scope owner to close) when observers reach zero.
pub fn release_memo_observer<B>(
    heap: &mut Heap,
    memo_maps: &mut BTreeMap<usize, MemoMapState<B>>,
    memo_id: usize,
    layer_id: ObjectId,
    entry_owner: usize,
) -> Option<usize> {
    let memo = memo_maps.get_mut(&memo_id)?;
    let entry = memo.entries.get_mut(&layer_id)?;
    if entry.scope_owner != entry_owner {
        return None;
    }
    entry.observers = entry.observers.saturating_sub(1);
    if entry.observers == 0 {
        let scope_owner = entry.scope_owner;
        if let Some(removed) = memo.entries.remove(&layer_id) {
            match removed.state {
                MemoEntryState::Building { .. } => {}
                MemoEntryState::Ready(v) => {
                    let _ = heap.drop_value(v);
                }
                MemoEntryState::Failed(c) => {
                    let _ = heap.drop_cause(c);
                }
            }
        }
        Some(scope_owner)
    } else {
        None
    }
}

/// Drains all cached ready/failed layer values from `memo_maps` on teardown.
pub fn cleanup_memo_maps<B>(
    memo_maps: &mut BTreeMap<usize, MemoMapState<B>>,
    roots: &mut Vec<Value>,
) {
    for m in mem::take(memo_maps).into_values() {
        for entry in m.entries.into_values() {
            match entry.state {
                MemoEntryState::Building { .. } => {}
                MemoEntryState::Ready(v) => roots.push(v),
                MemoEntryState::Failed(c) => roots.push(c.into_value()),
            }
        }
    }
}
