//! Shared `FiberSet`, `FiberMap`, and `FiberHandle` creation, membership,
//! lookup, and removal semantics across Reference and Engine VMs.

use std::collections::BTreeMap;

use flick_core::ir::memory::AsyncIntrinsic;
use flick_vm_core::{CauseToken, Data, Error, Heap, Value};
use flick_vm_stdlib::runtime::coop as std_coop;
use flick_vm_stdlib::{FuelCounter, primitives};

use crate::async_types::{
    CoordState, FiberGroupEntry, FiberGroupKind, FiberGroupState, FiberOutcome, FiberRecord,
    FiberWaitKind, FiberWaiter, ParkReason,
};
use crate::evidence::{OwnerEvidence, owner_handle};
use crate::fiber_groups_stop::{
    exec_group_await_empty, exec_group_join, record_group_child_failure, stop_fiber_group,
};
use crate::scopes::{OwnerHook, OwnerState};
use crate::value::KernelValue;

/// Validates and extracts a `FiberGroup` handle belonging to `execution`.
pub fn fiber_group_id_of(heap: &Heap, execution: usize, val: &Value) -> Result<usize, Error> {
    let Value::Object(tok) = val else {
        return Err(Error::ExpectedFiberGroup);
    };
    let Data::FiberGroup { execution: ex, id } = &heap.object(tok.id())?.data else {
        return Err(Error::ExpectedFiberGroup);
    };
    if *ex != execution {
        return Err(Error::ExpectedFiberGroup);
    }
    Ok(*id)
}

/// Host interface connecting Reference and Engine `Machine`s to structured
/// `FiberGroup` operations.
pub trait FiberGroupHost {
    type Val: KernelValue;
    type Binding: Copy;

    fn g_heap(&self) -> &Heap;
    fn g_heap_mut(&mut self) -> &mut Heap;
    fn g_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64);
    fn g_execution(&self) -> usize;
    fn g_active_fiber(&self) -> usize;
    fn g_current_owner(&self) -> usize;
    fn g_owners(&self) -> &[OwnerState<Self::Val>];
    fn g_owners_mut(&mut self) -> &mut [OwnerState<Self::Val>];
    fn g_groups(&self) -> &BTreeMap<usize, FiberGroupState<Self::Binding>>;
    fn g_groups_mut(&mut self) -> &mut BTreeMap<usize, FiberGroupState<Self::Binding>>;
    fn g_next_group_mut(&mut self) -> &mut usize;
    fn g_fiber_table(&self) -> &BTreeMap<usize, FiberRecord<Self::Binding>>;
    fn g_fiber_table_mut(&mut self) -> &mut BTreeMap<usize, FiberRecord<Self::Binding>>;
    fn g_coords_mut(&mut self) -> &mut BTreeMap<usize, CoordState<Self::Binding>>;

    fn g_alloc_fiber_id(&mut self) -> usize;
    fn g_alloc_coord_id(&mut self) -> usize;
    fn g_fiber_id_of(&self, val: &Value) -> Result<usize, Error>;
    fn g_interrupt_cause(&mut self, by: u64) -> Result<CauseToken, Error>;
    fn g_request_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error>;
    fn g_snapshot_active_services(&mut self) -> Result<Vec<Value>, Error>;
    fn g_snapshot_fiber_refs(&mut self) -> Result<BTreeMap<String, Value>, Error>;
    fn g_spawn_raw_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        task: Value,
        services: Vec<Value>,
        refs: BTreeMap<String, Value>,
        parent_mask: usize,
    ) -> Result<usize, Error>;
    fn g_park_current(&mut self, reason: ParkReason<Self::Binding>) -> Result<(), Error>;
    fn g_yield_current(&mut self, preferred: Option<usize>) -> Result<(), Error>;
    fn g_store_val(&mut self, binding: Self::Binding, val: Value) -> Result<(), Error>;
    fn g_store_bool(&mut self, binding: Self::Binding, b: bool) -> Result<(), Error>;
    fn g_store_int(&mut self, binding: Self::Binding, n: i32) -> Result<(), Error>;
    fn g_store_unit(&mut self, binding: Self::Binding) -> Result<(), Error>;
    fn g_set_failure_elected(&mut self, cause: CauseToken);
    fn g_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: Self::Binding,
        val: Value,
    ) -> Result<(), Error>;
    fn g_wake_fiber_with_failure(&mut self, fiber: usize, cause: CauseToken) -> Result<(), Error>;
}

/// Finds an existing entry in `group_id` whose key compares equal to `key`.
pub fn find_group_entry_by_key<H: FiberGroupHost>(
    host: &mut H,
    group_id: usize,
    key: &Value,
) -> Result<Option<usize>, Error> {
    let pairs: Vec<(usize, Value)> = host.g_groups()[&group_id]
        .entries
        .iter()
        .filter_map(|(&eid, e)| e.key.as_ref().map(|k| (eid, k.representation())))
        .collect();
    for (eid, krep) in pairs {
        let eq = {
            let (heap, fuel) = host.g_heap_and_fuel_mut();
            primitives::values_equal(heap, &krep, key, &mut FuelCounter(fuel))?
        };
        if eq {
            return Ok(Some(eid));
        }
    }
    Ok(None)
}

fn make_interrupted_fiber_handle<H: FiberGroupHost>(host: &mut H) -> Result<Value, Error> {
    let id = host.g_alloc_fiber_id();
    let active = host.g_active_fiber() as u64;
    let cause = host.g_interrupt_cause(active)?;
    let mut rec = FiberRecord::root();
    rec.outcome = FiberOutcome::Failure(cause);
    host.g_fiber_table_mut().insert(id, rec);
    let execution = host.g_execution();
    Ok(host
        .g_heap_mut()
        .allocate(Data::FiberHandle { execution, id }))
}

/// Dispatches all `FiberGroup*` intrinsics given popped scratch operands.
pub fn exec_fiber_group_intrinsic<H: FiberGroupHost>(
    host: &mut H,
    op: AsyncIntrinsic,
    operands: &mut Vec<Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    match op {
        AsyncIntrinsic::FiberGroupMake => {
            let Value::Int(tag) = operands.pop().expect("group tag") else {
                return Err(Error::ExpectedInt);
            };
            let kind = match tag {
                0 => FiberGroupKind::Set,
                1 => FiberGroupKind::Map,
                _ => FiberGroupKind::Handle,
            };
            let owner = host.g_current_owner();
            let id = *host.g_next_group_mut();
            *host.g_next_group_mut() = id.checked_add(1).expect("group id overflow");
            let closed = host.g_owners()[owner].is_finalizing_or_closed();
            host.g_groups_mut().insert(
                id,
                FiberGroupState {
                    kind,
                    owner,
                    closed,
                    entries: BTreeMap::new(),
                    next_entry: 0,
                    first_failure: None,
                    join_waiters: Vec::new(),
                    empty_waiters: Vec::new(),
                },
            );
            if !closed {
                host.g_owners_mut()[owner]
                    .hooks
                    .push_back(OwnerHook::StopFiberGroup(id));
            }
            let execution = host.g_execution();
            let val = host
                .g_heap_mut()
                .allocate(Data::FiberGroup { execution, id });
            host.g_store_val(binding, val)
        }
        AsyncIntrinsic::FiberGroupRun => exec_group_run(host, operands, binding),
        AsyncIntrinsic::FiberGroupAdd => exec_group_add(host, operands, binding),
        AsyncIntrinsic::FiberGroupGet => exec_group_get(host, operands, binding),
        AsyncIntrinsic::FiberGroupHas => exec_group_has(host, operands, binding),
        AsyncIntrinsic::FiberGroupRemove => exec_group_remove(host, operands, binding),
        AsyncIntrinsic::FiberGroupClear => {
            let grp_val = operands.pop().expect("group");
            let id = fiber_group_id_of(host.g_heap(), host.g_execution(), &grp_val)?;
            host.g_heap_mut().drop_value(grp_val)?;
            stop_fiber_group(host, id, false, binding)
        }
        AsyncIntrinsic::FiberGroupSize => {
            let grp_val = operands.pop().expect("group");
            let id = fiber_group_id_of(host.g_heap(), host.g_execution(), &grp_val)?;
            host.g_heap_mut().drop_value(grp_val)?;
            let len = i32::try_from(host.g_groups()[&id].entries.len()).unwrap_or(i32::MAX);
            host.g_store_int(binding, len)
        }
        AsyncIntrinsic::FiberGroupJoin => {
            let grp_val = operands.pop().expect("group");
            exec_group_join(host, grp_val, binding)
        }
        AsyncIntrinsic::FiberGroupAwaitEmpty => {
            let grp_val = operands.pop().expect("group");
            exec_group_await_empty(host, grp_val, binding)
        }
        _ => unreachable!("non-group intrinsic"),
    }
}

fn find_existing_group_entry<H: FiberGroupHost>(
    host: &mut H,
    id: usize,
    key: Option<&Value>,
) -> Result<Option<usize>, Error> {
    match host.g_groups()[&id].kind {
        FiberGroupKind::Set => Ok(None),
        FiberGroupKind::Handle => Ok(host.g_groups()[&id].entries.keys().next().copied()),
        FiberGroupKind::Map => match key {
            Some(k) => find_group_entry_by_key(host, id, k),
            None => Ok(None),
        },
    }
}

fn evict_group_entry<H: FiberGroupHost>(
    host: &mut H,
    id: usize,
    prev_eid: usize,
) -> Result<(), Error> {
    if let Some(prev) = host
        .g_groups_mut()
        .get_mut(&id)
        .and_then(|g| g.entries.remove(&prev_eid))
    {
        if let Some(k) = prev.key {
            host.g_heap_mut().drop_value(k)?;
        }
        let active = host.g_active_fiber() as u64;
        host.g_request_interrupt(prev.fiber_id, active)?;
    }
    Ok(())
}

fn insert_group_entry<H: FiberGroupHost>(
    host: &mut H,
    id: usize,
    fiber_id: usize,
    key: Option<Value>,
    prop_int: bool,
) {
    let eid = {
        let g = host.g_groups_mut().get_mut(&id).expect("group");
        let eid = g.next_entry;
        g.next_entry += 1;
        g.entries.insert(
            eid,
            FiberGroupEntry {
                fiber_id,
                key,
                propagate_interruption: prop_int,
            },
        );
        eid
    };
    if let Some(rec) = host.g_fiber_table_mut().get_mut(&fiber_id) {
        rec.group_watchers.push((id, eid));
    }
}

fn exec_group_run<H: FiberGroupHost>(
    host: &mut H,
    operands: &mut Vec<Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    let grp_val = operands.pop().expect("group");
    let task = operands.pop().expect("task");
    let key_opt_val = operands.pop().expect("key opt");
    let opts = operands.pop().expect("opts");
    let id = fiber_group_id_of(host.g_heap(), host.g_execution(), &grp_val)?;
    host.g_heap_mut().drop_value(grp_val)?;
    let only_if_missing = std_coop::record_bool_field(host.g_heap(), &opts, "onlyIfMissing");
    let prop_int = std_coop::record_bool_field(host.g_heap(), &opts, "propagateInterruption");
    let start_now = std_coop::record_bool_field(host.g_heap(), &opts, "startImmediately");
    host.g_heap_mut().drop_value(opts)?;
    let key = std_coop::extract_opt_value(host.g_heap_mut(), key_opt_val)?;

    if host.g_groups()[&id].closed {
        host.g_heap_mut().drop_value(task)?;
        if let Some(k) = key {
            host.g_heap_mut().drop_value(k)?;
        }
        let dead = make_interrupted_fiber_handle(host)?;
        return host.g_store_val(binding, dead);
    }

    let existing = match find_existing_group_entry(host, id, key.as_ref()) {
        Ok(v) => v,
        Err(err) => {
            host.g_heap_mut().drop_value(task)?;
            if let Some(k) = key {
                host.g_heap_mut().drop_value(k)?;
            }
            return Err(err);
        }
    };
    if let Some(prev_eid) = existing {
        if only_if_missing {
            let prev_fid = host.g_groups()[&id].entries[&prev_eid].fiber_id;
            host.g_heap_mut().drop_value(task)?;
            if let Some(k) = key {
                host.g_heap_mut().drop_value(k)?;
            }
            let execution = host.g_execution();
            let h = host.g_heap_mut().allocate(Data::FiberHandle {
                execution,
                id: prev_fid,
            });
            return host.g_store_val(binding, h);
        }
        if let Err(err) = evict_group_entry(host, id, prev_eid) {
            host.g_heap_mut().drop_value(task)?;
            if let Some(k) = key {
                host.g_heap_mut().drop_value(k)?;
            }
            return Err(err);
        }
    }

    let owner = host.g_groups()[&id].owner;
    let services = host.g_snapshot_active_services()?;
    let refs = host.g_snapshot_fiber_refs()?;
    let ev = Some(OwnerEvidence::from_owner(&owner_handle(
        host.g_heap(),
        host.g_execution(),
        owner,
    )));
    let child_id = host.g_spawn_raw_fiber(owner, ev, task, services, refs, 0)?;
    insert_group_entry(host, id, child_id, key, prop_int);
    let execution = host.g_execution();
    let handle = host.g_heap_mut().allocate(Data::FiberHandle {
        execution,
        id: child_id,
    });
    host.g_store_val(binding, handle)?;
    if start_now {
        host.g_yield_current(Some(child_id))?;
    }
    Ok(())
}

fn exec_group_add<H: FiberGroupHost>(
    host: &mut H,
    operands: &mut Vec<Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    let grp_val = operands.pop().expect("group");
    let fib_val = operands.pop().expect("fiber");
    let key_opt_val = operands.pop().expect("key opt");
    let opts = operands.pop().expect("opts");
    let id = fiber_group_id_of(host.g_heap(), host.g_execution(), &grp_val)?;
    let child_id = host.g_fiber_id_of(&fib_val)?;
    host.g_heap_mut().drop_values(vec![grp_val, fib_val])?;
    let only_if_missing = std_coop::record_bool_field(host.g_heap(), &opts, "onlyIfMissing");
    let prop_int = std_coop::record_bool_field(host.g_heap(), &opts, "propagateInterruption");
    host.g_heap_mut().drop_value(opts)?;
    let key = std_coop::extract_opt_value(host.g_heap_mut(), key_opt_val)?;

    if host.g_groups()[&id].closed {
        if let Some(k) = key {
            host.g_heap_mut().drop_value(k)?;
        }
        let active = host.g_active_fiber() as u64;
        host.g_request_interrupt(child_id, active)?;
        return host.g_store_unit(binding);
    }
    let existing = match find_existing_group_entry(host, id, key.as_ref()) {
        Ok(v) => v,
        Err(err) => {
            if let Some(k) = key {
                host.g_heap_mut().drop_value(k)?;
            }
            return Err(err);
        }
    };
    if let Some(prev_eid) = existing {
        if only_if_missing {
            if let Some(k) = key {
                host.g_heap_mut().drop_value(k)?;
            }
            return host.g_store_unit(binding);
        }
        if let Err(err) = evict_group_entry(host, id, prev_eid) {
            if let Some(k) = key {
                host.g_heap_mut().drop_value(k)?;
            }
            return Err(err);
        }
    }
    let running = host
        .g_fiber_table()
        .get(&child_id)
        .is_some_and(|r| matches!(r.outcome, FiberOutcome::Running));
    if running {
        insert_group_entry(host, id, child_id, key, prop_int);
    } else {
        if let Some(k) = key {
            host.g_heap_mut().drop_value(k)?;
        }
        record_group_child_failure(host, id, child_id, prop_int)?;
    }
    host.g_store_unit(binding)
}

fn exec_group_get<H: FiberGroupHost>(
    host: &mut H,
    operands: &mut Vec<Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    let grp_val = operands.pop().expect("group");
    let key_opt_val = operands.pop().expect("key opt");
    let id = fiber_group_id_of(host.g_heap(), host.g_execution(), &grp_val)?;
    host.g_heap_mut().drop_value(grp_val)?;
    let key = std_coop::extract_opt_value(host.g_heap_mut(), key_opt_val)?;
    let found = match (&key, host.g_groups()[&id].kind) {
        (Some(k), FiberGroupKind::Map) => match find_group_entry_by_key(host, id, k) {
            Ok(opt) => opt.map(|eid| host.g_groups()[&id].entries[&eid].fiber_id),
            Err(err) => {
                if let Some(k) = key {
                    host.g_heap_mut().drop_value(k)?;
                }
                return Err(err);
            }
        },
        (None, FiberGroupKind::Handle) => host.g_groups()[&id]
            .entries
            .values()
            .next()
            .map(|e| e.fiber_id),
        _ => None,
    };
    if let Some(k) = key {
        host.g_heap_mut().drop_value(k)?;
    }
    let out = match found {
        Some(fid) => {
            let execution = host.g_execution();
            let h = host
                .g_heap_mut()
                .allocate(Data::FiberHandle { execution, id: fid });
            host.g_heap_mut()
                .construct("Prelude.Option.Some", vec![h])?
        }
        None => host.g_heap_mut().construct("Prelude.Option.None", vec![])?,
    };
    host.g_store_val(binding, out)
}

fn exec_group_has<H: FiberGroupHost>(
    host: &mut H,
    operands: &mut Vec<Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    let grp_val = operands.pop().expect("group");
    let key = operands.pop().expect("key");
    let id = fiber_group_id_of(host.g_heap(), host.g_execution(), &grp_val)?;
    host.g_heap_mut().drop_value(grp_val)?;
    let res = find_group_entry_by_key(host, id, &key);
    host.g_heap_mut().drop_value(key)?;
    host.g_store_bool(binding, res?.is_some())
}

fn exec_group_remove<H: FiberGroupHost>(
    host: &mut H,
    operands: &mut Vec<Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    let grp_val = operands.pop().expect("group");
    let key = operands.pop().expect("key");
    let id = fiber_group_id_of(host.g_heap(), host.g_execution(), &grp_val)?;
    host.g_heap_mut().drop_value(grp_val)?;
    let found = find_group_entry_by_key(host, id, &key);
    host.g_heap_mut().drop_value(key)?;
    let found = found?;
    if let Some(eid) = found
        && let Some(entry) = host
            .g_groups_mut()
            .get_mut(&id)
            .and_then(|g| g.entries.remove(&eid))
    {
        if let Some(k) = entry.key {
            host.g_heap_mut().drop_value(k)?;
        }
        let target = entry.fiber_id;
        let active = host.g_active_fiber() as u64;
        host.g_request_interrupt(target, active)?;
        let running = host
            .g_fiber_table()
            .get(&target)
            .is_some_and(|r| matches!(r.outcome, FiberOutcome::Running));
        if running {
            let me = host.g_active_fiber();
            let kind = FiberWaitKind::Interrupt(binding);
            if let Some(rec) = host.g_fiber_table_mut().get_mut(&target) {
                rec.waiters.push(FiberWaiter { fiber: me, kind });
            }
            return host.g_park_current(ParkReason::Fiber { target });
        }
    }
    host.g_store_unit(binding)
}
