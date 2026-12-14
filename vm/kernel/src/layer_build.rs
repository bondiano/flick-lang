//! Dynamic `Layer` build phase, memo map management, and `Layer.provide` staging.

use std::collections::BTreeMap;
use std::mem;

use flick_core::ir::memory::LayerIntrinsic;
use flick_vm_core::{CauseToken, Data, Error, LayerData, ObjectId, Value};
use flick_vm_stdlib::FuelCounter;
use flick_vm_stdlib::primitives;
use flick_vm_stdlib::runtime::coop::MEMO_REF_KEY;
use flick_vm_stdlib::runtime::layers::{eval_static_layer_to_context, layer_is_static};

use crate::async_types::{
    LayerBuildTarget, MemoEntry, MemoEntryState, MemoMapState, MemoRestore, ParkReason,
    PendingProvide, Provider,
};
use crate::evidence::{OwnerEvidence, owner_handle};
use crate::layer_merge::{restore_fiber_memo, set_fiber_memo, start_layer_merge_all};
use crate::layers::{LayerBuildFinishArgs, LayerHost};
use crate::scopes::{Finalizer, OwnerState, ScopeOutcome};

enum LayerBuildKind {
    Dynamic { memo: bool, build_rep: Value },
    Fresh(Value),
    OrDie(Value),
    MergeAll(Vec<Value>),
    ForeignHandle { execution: usize, host_id: u64 },
}

/// Allocates a new hierarchical memo map optionally inheriting entries from `parent`.
pub fn alloc_memo_map<H: LayerHost>(host: &mut H, parent: Option<usize>) -> usize {
    let id = *host.l_next_memo_mut();
    *host.l_next_memo_mut() = id.checked_add(1).expect("memo id overflow");
    host.l_memo_maps_mut().insert(
        id,
        MemoMapState {
            parent,
            entries: BTreeMap::new(),
        },
    );
    id
}

/// Validates and extracts a `MemoMap` id owned by the current VM execution.
pub fn memo_map_id_of<H: LayerHost>(host: &H, val: &Value) -> Result<usize, Error> {
    let Value::Object(tok) = val else {
        return Err(Error::ExpectedMemoMap);
    };
    let Data::MemoMap { execution, id } = &host.l_heap().object(tok.id())?.data else {
        return Err(Error::ExpectedMemoMap);
    };
    if *execution != host.l_execution() {
        return Err(Error::ExpectedMemoMap);
    }
    Ok(*id)
}

/// Returns a fresh child `MemoMap` inheriting from the fiber's active `MEMO_REF_KEY`
/// if one is set.
pub fn current_or_forked_memo_id<H: LayerHost>(host: &mut H) -> Result<usize, Error> {
    let parent = match host.l_fiber_refs().get(MEMO_REF_KEY) {
        Some(v) => Some(memo_map_id_of(host, v)?),
        None => None,
    };
    Ok(alloc_memo_map(host, parent))
}

/// Handles memo-related `LayerIntrinsic` operations.
pub fn layer_memo_intrinsic<H: LayerHost>(
    host: &mut H,
    op: LayerIntrinsic,
    binding: H::Binding,
) -> Result<(), Error> {
    match op {
        LayerIntrinsic::LayerMakeMemoMap => {
            let dropped = mem::take(host.l_scratch_mut());
            host.l_heap_mut().drop_values(dropped)?;
            let id = alloc_memo_map(host, None);
            let execution = host.l_execution();
            let val = host.l_heap_mut().allocate(Data::MemoMap { execution, id });
            host.l_store_value(binding, val)
        }
        LayerIntrinsic::LayerForkMemoMap => {
            let parent_val = host.l_scratch_mut().pop().expect("parent memo");
            let parent_id = match memo_map_id_of(host, &parent_val) {
                Ok(id) => id,
                Err(err) => {
                    host.l_heap_mut().drop_value(parent_val)?;
                    return Err(err);
                }
            };
            host.l_heap_mut().drop_value(parent_val)?;
            let id = alloc_memo_map(host, Some(parent_id));
            let execution = host.l_execution();
            let val = host.l_heap_mut().allocate(Data::MemoMap { execution, id });
            host.l_store_value(binding, val)
        }
        LayerIntrinsic::LayerCurrentMemoMap => {
            let dropped = mem::take(host.l_scratch_mut());
            host.l_heap_mut().drop_values(dropped)?;
            let id = current_or_forked_memo_id(host)?;
            let execution = host.l_execution();
            let val = host.l_heap_mut().allocate(Data::MemoMap { execution, id });
            host.l_store_value(binding, val)
        }
        LayerIntrinsic::LayerBuild => {
            let layer = host.l_scratch_mut().pop().expect("layer");
            let memo_id = match current_or_forked_memo_id(host) {
                Ok(id) => id,
                Err(err) => {
                    host.l_heap_mut().drop_value(layer)?;
                    return Err(err);
                }
            };
            let owner = host.l_current_owner();
            begin_build_layer(
                host,
                layer,
                memo_id,
                owner,
                false,
                LayerBuildTarget::Local(binding),
            )
        }
        LayerIntrinsic::LayerBuildWithMemoMap => {
            let layer = host.l_scratch_mut().pop().expect("layer");
            let memo_val = host.l_scratch_mut().pop().expect("memo");
            let memo_id = match memo_map_id_of(host, &memo_val) {
                Ok(id) => id,
                Err(err) => {
                    host.l_heap_mut().drop_values(vec![memo_val, layer])?;
                    return Err(err);
                }
            };
            host.l_heap_mut().drop_value(memo_val)?;
            let owner = host.l_current_owner();
            begin_build_layer(
                host,
                layer,
                memo_id,
                owner,
                false,
                LayerBuildTarget::Local(binding),
            )
        }
        _ => unreachable!("non-memo layer intrinsic"),
    }
}

/// Starts a dynamic `Layer.provide(layer, body_thunk)` by building `layer`
/// inside a dedicated owner scope first.
pub fn begin_dynamic_layer_run<H: LayerHost>(
    host: &mut H,
    layer: Value,
    body_thunk: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let previous = host.l_current_owner();
    let saved_evidence = host.l_current_evidence();
    let owner = host.l_owners_mut().len();
    host.l_owners_mut().push(OwnerState::default());
    let memo_id = current_or_forked_memo_id(host)?;
    let prev_memo = set_fiber_memo(host, memo_id);
    host.l_set_current_owner(owner);
    let ev = OwnerEvidence::from_owner(&owner_handle(host.l_heap(), host.l_execution(), owner));
    host.l_set_current_evidence(Some(ev));
    let pid = *host.l_next_provide_mut();
    *host.l_next_provide_mut() = pid.checked_add(1).expect("provide id overflow");
    host.l_pending_provides_mut().insert(
        pid,
        PendingProvide {
            owner,
            previous,
            body_thunk,
            saved_evidence,
            prev_memo,
            binding,
        },
    );
    begin_build_layer(
        host,
        layer,
        memo_id,
        owner,
        false,
        LayerBuildTarget::Provide(pid),
    )
}

/// Delivers a successfully built context `ctx` to `target`.
pub fn deliver_layer_build_ok<H: LayerHost>(
    host: &mut H,
    target: LayerBuildTarget<H::Binding>,
    ctx: Value,
) -> Result<(), Error> {
    match target {
        LayerBuildTarget::Local(binding) => host.l_store_value(binding, ctx),
        LayerBuildTarget::Top => {
            host.l_set_top_value(ctx);
            Ok(())
        }
        LayerBuildTarget::Provide(pid) => complete_dynamic_provide_ok(host, pid, ctx),
    }
}

/// Delivers a failed layer build cause `cause` to `target`.
pub fn deliver_layer_build_err<H: LayerHost>(
    host: &mut H,
    target: LayerBuildTarget<H::Binding>,
    cause: CauseToken,
) -> Result<(), Error> {
    match target {
        LayerBuildTarget::Local(_) | LayerBuildTarget::Top => {
            host.l_set_failure_elected(cause);
            Ok(())
        }
        LayerBuildTarget::Provide(pid) => complete_dynamic_provide_err(host, pid, cause),
    }
}

/// Installs the dynamically built `built_ctx` as a `Provider` and runs the
/// deferred `provide` body thunk.
pub fn complete_dynamic_provide_ok<H: LayerHost>(
    host: &mut H,
    pid: usize,
    built_ctx: Value,
) -> Result<(), Error> {
    let pp = host
        .l_pending_provides_mut()
        .remove(&pid)
        .expect("pending dynamic provide");
    let id = host.l_alloc_provider_id()?;
    host.l_providers_mut().insert(
        id,
        Provider {
            layer: built_ctx,
            owner: pp.owner,
            previous: pp.previous,
            restore_memo: MemoRestore::Restore(pp.prev_memo),
        },
    );
    host.l_bump_handler_epoch();
    host.l_set_current_owner(pp.owner);
    host.l_set_current_evidence(pp.saved_evidence);
    host.l_apply_layer_run(pp.body_thunk, id, pp.binding)
}

/// Tears down a failed dynamic `provide` scope after layer building fails.
pub fn complete_dynamic_provide_err<H: LayerHost>(
    host: &mut H,
    pid: usize,
    cause: CauseToken,
) -> Result<(), Error> {
    let pp = host
        .l_pending_provides_mut()
        .remove(&pid)
        .expect("pending dynamic provide");
    host.l_heap_mut().drop_value(pp.body_thunk)?;
    restore_fiber_memo(host, pp.prev_memo)?;
    host.l_set_current_evidence(pp.saved_evidence);
    host.l_begin_close_scope_elect(pp.owner, pp.previous, ScopeOutcome::Failure(cause), true)
}

/// Evaluates or initiates building of `layer` under `memo_id` and `scope_owner`.
pub fn begin_build_layer<H: LayerHost>(
    host: &mut H,
    layer: Value,
    memo_id: usize,
    scope_owner: usize,
    or_die: bool,
    target: LayerBuildTarget<H::Binding>,
) -> Result<(), Error> {
    if layer_is_static(host.l_heap(), &layer)? {
        let ctx = eval_static_layer_to_context(host.l_heap_mut(), layer)?;
        return deliver_layer_build_ok(host, target, ctx);
    }
    let Value::Object(tok) = &layer else {
        host.l_heap_mut().drop_value(layer)?;
        return Err(Error::ExpectedLayer);
    };
    let layer_id = tok.id();
    let kind = match &host.l_heap().object(layer_id)?.data {
        Data::Layer(LayerData::Dynamic { memo, build }) => LayerBuildKind::Dynamic {
            memo: *memo,
            build_rep: build.representation(),
        },
        Data::Layer(LayerData::Fresh(inner)) => LayerBuildKind::Fresh(inner.representation()),
        Data::Layer(LayerData::OrDie(inner)) => LayerBuildKind::OrDie(inner.representation()),
        Data::Layer(LayerData::Merge { left, right }) => {
            LayerBuildKind::MergeAll(vec![left.representation(), right.representation()])
        }
        Data::Layer(LayerData::MergeAll(ls)) => {
            LayerBuildKind::MergeAll(ls.iter().map(Value::representation).collect())
        }
        Data::ForeignHandle { execution, host_id } => LayerBuildKind::ForeignHandle {
            execution: *execution,
            host_id: *host_id,
        },
        _ => unreachable!("static layers handled above"),
    };
    match kind {
        LayerBuildKind::ForeignHandle { execution, host_id } => {
            host.l_handle_foreign_build(layer, execution, host_id, scope_owner, or_die, target)
        }
        LayerBuildKind::Fresh(inner_rep) => {
            let inner = host.l_heap_mut().dup(&inner_rep)?;
            host.l_heap_mut().drop_value(layer)?;
            let fresh_memo = alloc_memo_map(host, None);
            begin_build_layer(host, inner, fresh_memo, scope_owner, or_die, target)
        }
        LayerBuildKind::OrDie(inner_rep) => {
            let inner = host.l_heap_mut().dup(&inner_rep)?;
            host.l_heap_mut().drop_value(layer)?;
            begin_build_layer(host, inner, memo_id, scope_owner, true, target)
        }
        LayerBuildKind::MergeAll(reps) => {
            let mut layers = Vec::with_capacity(reps.len());
            for rep in reps {
                layers.push(host.l_heap_mut().dup(&rep)?);
            }
            host.l_heap_mut().drop_value(layer)?;
            start_layer_merge_all(host, layers, memo_id, scope_owner, or_die, target)
        }
        LayerBuildKind::Dynamic { memo, build_rep } => {
            let build_fn = host.l_heap_mut().dup(&build_rep)?;
            host.l_heap_mut().drop_value(layer)?;
            if memo {
                build_memoized_layer(
                    host,
                    layer_id,
                    build_fn,
                    memo_id,
                    scope_owner,
                    or_die,
                    target,
                )
            } else {
                build_unmemoized_layer(host, build_fn, memo_id, scope_owner, or_die, target)
            }
        }
    }
}

fn build_unmemoized_layer<H: LayerHost>(
    host: &mut H,
    build_fn: Value,
    memo_id: usize,
    parent_scope: usize,
    or_die: bool,
    target: LayerBuildTarget<H::Binding>,
) -> Result<(), Error> {
    let inner_owner = host.l_owners_mut().len();
    host.l_owners_mut().push(OwnerState::default());
    let prev_owner = host.l_current_owner();
    let prev_ev = host.l_current_evidence();
    let prev_memo = set_fiber_memo(host, memo_id);
    let execution = host.l_execution();
    let memo_arg = host.l_heap_mut().allocate(Data::MemoMap {
        execution,
        id: memo_id,
    });
    host.l_set_current_owner(inner_owner);
    let ev = OwnerEvidence::from_owner(&owner_handle(host.l_heap(), execution, inner_owner));
    host.l_set_current_evidence(Some(ev));
    host.l_apply_layer_build_finish(
        build_fn,
        memo_arg,
        LayerBuildFinishArgs {
            inner_owner,
            parent_scope,
            prev_owner,
            prev_ev,
            prev_memo,
            memo_entry: None,
            or_die,
            target,
        },
    )
}

fn lookup_memo_entry<H: LayerHost>(host: &H, memo_id: usize, layer_id: ObjectId) -> Option<usize> {
    let mut cur = Some(memo_id);
    while let Some(mid) = cur {
        let state = host.l_memo_maps().get(&mid)?;
        if state.entries.contains_key(&layer_id) {
            return Some(mid);
        }
        cur = state.parent;
    }
    None
}

enum MemoMatchState {
    Ready(Value),
    Failed(ObjectId),
    Building,
}

fn reuse_existing_memo_entry<H: LayerHost>(
    host: &mut H,
    holder_id: usize,
    layer_id: ObjectId,
    parent_scope: usize,
    or_die: bool,
    target: LayerBuildTarget<H::Binding>,
) -> Result<(), Error> {
    if !host.l_owners_mut()[parent_scope].is_finalizing_or_closed() {
        let entry = host
            .l_memo_maps_mut()
            .get_mut(&holder_id)
            .expect("memo")
            .entries
            .get_mut(&layer_id)
            .expect("entry");
        entry.observers += 1;
        let entry_owner = entry.scope_owner;
        host.l_owners_mut()[parent_scope]
            .finalizers
            .push(Finalizer::ReleaseMemo {
                memo_id: holder_id,
                layer_id,
                entry_owner,
            });
    }
    let found = match &host.l_memo_maps()[&holder_id].entries[&layer_id].state {
        MemoEntryState::Ready(ctx) => MemoMatchState::Ready(ctx.representation()),
        MemoEntryState::Failed(c) => MemoMatchState::Failed(c.object_id()),
        MemoEntryState::Building { .. } => MemoMatchState::Building,
    };
    match found {
        MemoMatchState::Ready(rep) => {
            let dup = host.l_heap_mut().dup(&rep)?;
            deliver_layer_build_ok(host, target, dup)
        }
        MemoMatchState::Failed(cid) => {
            let mut cause = host.l_heap_mut().dup_cause_id(cid)?;
            if or_die {
                let conv = {
                    let (heap, fuel) = host.l_heap_and_fuel_mut();
                    primitives::fails_to_dies_cause(heap, &cause, &mut FuelCounter(fuel))
                };
                host.l_heap_mut().drop_cause(cause)?;
                cause = conv?;
            }
            deliver_layer_build_err(host, target, cause)
        }
        MemoMatchState::Building => {
            let me = host.l_active_fiber();
            if let MemoEntryState::Building { waiters } = &mut host
                .l_memo_maps_mut()
                .get_mut(&holder_id)
                .expect("memo")
                .entries
                .get_mut(&layer_id)
                .expect("entry")
                .state
            {
                waiters.push((me, or_die, target));
            }
            host.l_park_current(ParkReason::MemoWait { target })
        }
    }
}

fn build_memoized_layer<H: LayerHost>(
    host: &mut H,
    layer_id: ObjectId,
    build_fn: Value,
    memo_id: usize,
    parent_scope: usize,
    or_die: bool,
    target: LayerBuildTarget<H::Binding>,
) -> Result<(), Error> {
    if let Some(holder_id) = lookup_memo_entry(host, memo_id, layer_id) {
        host.l_heap_mut().drop_value(build_fn)?;
        return reuse_existing_memo_entry(host, holder_id, layer_id, parent_scope, or_die, target);
    }
    if host.l_owners_mut()[parent_scope].is_finalizing_or_closed() {
        return build_unmemoized_layer(host, build_fn, memo_id, parent_scope, or_die, target);
    }
    let entry_owner = host.l_owners_mut().len();
    host.l_owners_mut().push(OwnerState::default());
    host.l_memo_maps_mut()
        .get_mut(&memo_id)
        .expect("memo")
        .entries
        .insert(
            layer_id,
            MemoEntry {
                observers: 1,
                scope_owner: entry_owner,
                state: MemoEntryState::Building {
                    waiters: Vec::new(),
                },
            },
        );
    host.l_owners_mut()[parent_scope]
        .finalizers
        .push(Finalizer::ReleaseMemo {
            memo_id,
            layer_id,
            entry_owner,
        });
    let prev_owner = host.l_current_owner();
    let prev_ev = host.l_current_evidence();
    let prev_memo = set_fiber_memo(host, memo_id);
    let execution = host.l_execution();
    let memo_arg = host.l_heap_mut().allocate(Data::MemoMap {
        execution,
        id: memo_id,
    });
    host.l_set_current_owner(entry_owner);
    let ev = OwnerEvidence::from_owner(&owner_handle(host.l_heap(), execution, entry_owner));
    host.l_set_current_evidence(Some(ev));
    host.l_apply_layer_build_finish(
        build_fn,
        memo_arg,
        LayerBuildFinishArgs {
            inner_owner: entry_owner,
            parent_scope,
            prev_owner,
            prev_ev,
            prev_memo,
            memo_entry: Some((memo_id, layer_id)),
            or_die,
            target,
        },
    )
}
