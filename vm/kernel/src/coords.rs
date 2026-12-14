//! Shared structured concurrency coordinator launching (`parallel*`, `Effect.all`,
//! `Fiber.*_all`, `race*`, `timeout*`) and parent-interrupt propagation across
//! Reference and Engine VMs.

use std::collections::{BTreeMap, VecDeque};

use flick_core::ir::memory::AsyncIntrinsic;
use flick_vm_core::{CauseToken, Data, DefectSpec, Error, Heap, Value};
use flick_vm_stdlib::runtime::coop as std_coop;

use crate::async_types::{
    AllMode, CoordKind, CoordState, FiberOutcome, FiberRecord, FiberWaitKind, FiberWaiter,
    LayerBuildTarget, ParkReason, TimeoutKind, TimerAction,
};
use crate::evidence::OwnerEvidence;
use crate::race::{exec_timeout, start_race_tasks};

/// Host interface connecting Reference and Engine `Machine`s to structured
/// concurrency coordinator launching, completion, and interruption.
pub trait CoordHost {
    type Binding: Copy;

    fn c_heap(&self) -> &Heap;
    fn c_heap_mut(&mut self) -> &mut Heap;
    fn c_heap_and_fuel_mut(&mut self) -> (&mut Heap, &mut u64);
    fn c_active_fiber(&self) -> usize;
    fn c_current_owner(&self) -> usize;
    fn c_current_evidence(&self) -> Option<OwnerEvidence>;
    fn c_owners_add_finalizer_close_child(&mut self, parent_owner: usize, child_owner: usize);
    fn c_coords_mut(&mut self) -> &mut BTreeMap<usize, CoordState<Self::Binding>>;
    fn c_next_coord_mut(&mut self) -> &mut usize;
    fn c_fiber_table(&self) -> &BTreeMap<usize, FiberRecord<Self::Binding>>;
    fn c_fiber_table_mut(&mut self) -> &mut BTreeMap<usize, FiberRecord<Self::Binding>>;

    fn c_fiber_id_of(&self, val: &Value) -> Result<usize, Error>;
    fn c_fiber_outcome_to_exit(&mut self, fid: usize) -> Result<Value, Error>;
    fn c_check_active_interrupt(&mut self) -> Result<bool, Error>;
    fn c_snapshot_active_services(&mut self) -> Result<Vec<Value>, Error>;
    fn c_snapshot_fiber_refs(&mut self) -> Result<BTreeMap<String, Value>, Error>;
    fn c_fiber_services_for_spawn(&mut self, fid: usize) -> Result<Vec<Value>, Error>;
    fn c_fiber_refs_for_spawn(&mut self, fid: usize) -> Result<BTreeMap<String, Value>, Error>;
    fn c_fiber_evidence(&self, fid: usize) -> Option<OwnerEvidence>;
    fn c_spawn_raw_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        task: Value,
        services: Vec<Value>,
        refs: BTreeMap<String, Value>,
        parent_mask: usize,
    ) -> Result<usize, Error>;
    fn c_request_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error>;
    fn c_interrupt_cause(&mut self, by: u64) -> Result<CauseToken, Error>;
    fn c_register_timer(&mut self, delay_ns: u64, action: TimerAction<Self::Binding>) -> usize;
    fn c_cancel_timer(&mut self, timer_id: usize);
    fn c_park_current(&mut self, reason: ParkReason<Self::Binding>) -> Result<(), Error>;
    fn c_store_val(&mut self, binding: Self::Binding, val: Value) -> Result<(), Error>;
    fn c_store_unit(&mut self, binding: Self::Binding) -> Result<(), Error>;
    fn c_set_failure_elected(&mut self, cause: CauseToken);
    fn c_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error>;
    fn c_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: Self::Binding,
        val: Value,
    ) -> Result<(), Error>;
    fn c_wake_fiber_with_failure(&mut self, fiber: usize, cause: CauseToken) -> Result<(), Error>;
    fn c_wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget<Self::Binding>,
        val: Value,
    ) -> Result<(), Error>;
    fn c_wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget<Self::Binding>,
        cause: CauseToken,
    ) -> Result<(), Error>;
    fn c_wake_fiber_run_task(
        &mut self,
        fiber: usize,
        binding: Self::Binding,
        task: Value,
    ) -> Result<(), Error>;
    fn c_wake_owner_closer(&mut self, owner: usize);
}

/// Allocates a fresh coordinator ID.
pub fn alloc_coord_id<H: CoordHost>(host: &mut H) -> usize {
    let id = *host.c_next_coord_mut();
    *host.c_next_coord_mut() = id.checked_add(1).expect("coord id overflow");
    id
}

/// Decodes a `Concurrency` ADT (`Sequential`, `Unbounded`, `Bounded(n)`).
pub fn decode_concurrency(heap: &Heap, val: &Value) -> Result<usize, Error> {
    let Value::Object(tok) = val else {
        return Ok(1);
    };
    let Data::Tagged { tag, fields, .. } = &heap.object(tok.id())?.data else {
        return Ok(1);
    };
    if tag.ends_with(".Sequential") {
        Ok(1)
    } else if tag.ends_with(".Unbounded") {
        Ok(0)
    } else if tag.ends_with(".Bounded") {
        match fields.first() {
            Some(Value::Int(n)) if *n > 0 =>
            {
                #[expect(clippy::cast_sign_loss, reason = "checked > 0")]
                Ok(*n as usize)
            }
            _ => Ok(1),
        }
    } else {
        Ok(1)
    }
}

/// Extracts fiber IDs from a Flick list of fiber handles.
pub fn extract_fiber_list<H: CoordHost>(
    host: &mut H,
    list_val: Value,
) -> Result<Vec<usize>, Error> {
    let (backing_id, offset, len) = host.c_heap().list_view(&list_val)?;
    let mut ids = Vec::with_capacity(len);
    for i in offset..offset + len {
        let Data::Tagged { fields, .. } = &host.c_heap().object(backing_id)?.data else {
            unreachable!("list_view verified tagged list")
        };
        ids.push(host.c_fiber_id_of(&fields[i])?);
    }
    host.c_heap_mut().drop_value(list_val)?;
    Ok(ids)
}

/// Dispatches `parallel*`, `Effect.all`, `race*`, and `timeout*` intrinsics.
pub fn exec_parallel_race_intrinsic<H: CoordHost>(
    host: &mut H,
    op: AsyncIntrinsic,
    operands: &mut Vec<Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    match op {
        AsyncIntrinsic::Parallel => {
            let b = operands.pop().expect("parallel b");
            let a = operands.pop().expect("parallel a");
            start_parallel_tasks(host, vec![a, b], AllMode::Pair, 0, binding)
        }
        AsyncIntrinsic::ParallelAll => {
            let list_val = operands.pop().expect("parallel_all tasks");
            let limit_val = operands.pop().expect("parallel_all limit");
            let Value::Int(limit) = limit_val else {
                host.c_heap_mut().drop_value(list_val)?;
                return Err(Error::ExpectedInt);
            };
            if limit <= 0 {
                host.c_heap_mut().drop_value(list_val)?;
                return host.c_raise_defect(DefectSpec::custom(format!(
                    "RangeError: parallel_all needs a positive finite integer limit, not {limit}"
                )));
            }
            let tasks = std_coop::clone_list_values(host.c_heap_mut(), &list_val)?;
            host.c_heap_mut().drop_value(list_val)?;
            #[expect(clippy::cast_sign_loss, reason = "checked limit > 0")]
            start_parallel_tasks(host, tasks, AllMode::List, limit as usize, binding)
        }
        AsyncIntrinsic::ParallelResults => {
            let list_val = operands.pop().expect("parallel tasks");
            let tasks = std_coop::clone_list_values(host.c_heap_mut(), &list_val)?;
            host.c_heap_mut().drop_value(list_val)?;
            start_parallel_tasks(host, tasks, AllMode::Results, 0, binding)
        }
        AsyncIntrinsic::ParallelExits => {
            let list_val = operands.pop().expect("parallel tasks");
            let tasks = std_coop::clone_list_values(host.c_heap_mut(), &list_val)?;
            host.c_heap_mut().drop_value(list_val)?;
            start_parallel_tasks(host, tasks, AllMode::Exits, 0, binding)
        }
        AsyncIntrinsic::EffectAll => {
            let list_val = operands.pop().expect("effect all tasks");
            let conc_val = operands.pop().expect("concurrency");
            let limit = decode_concurrency(host.c_heap(), &conc_val)?;
            host.c_heap_mut().drop_value(conc_val)?;
            let tasks = std_coop::clone_list_values(host.c_heap_mut(), &list_val)?;
            host.c_heap_mut().drop_value(list_val)?;
            start_parallel_tasks(host, tasks, AllMode::List, limit, binding)
        }
        AsyncIntrinsic::RaceSuccess => {
            let b = operands.pop().expect("race b");
            let a = operands.pop().expect("race a");
            start_race_tasks(host, vec![a, b], true, binding)
        }
        AsyncIntrinsic::RaceFirst => {
            let b = operands.pop().expect("race b");
            let a = operands.pop().expect("race a");
            start_race_tasks(host, vec![a, b], false, binding)
        }
        AsyncIntrinsic::RaceAll => {
            let list_val = operands.pop().expect("race tasks");
            let tasks = std_coop::clone_list_values(host.c_heap_mut(), &list_val)?;
            host.c_heap_mut().drop_value(list_val)?;
            start_race_tasks(host, tasks, true, binding)
        }
        AsyncIntrinsic::RaceAllFirst => {
            let list_val = operands.pop().expect("race tasks");
            let tasks = std_coop::clone_list_values(host.c_heap_mut(), &list_val)?;
            host.c_heap_mut().drop_value(list_val)?;
            start_race_tasks(host, tasks, false, binding)
        }
        AsyncIntrinsic::Timeout => {
            let task = operands.pop().expect("timeout task");
            let dur_or_ms = operands.pop().expect("timeout duration");
            exec_timeout(
                host,
                TimeoutKind::ThrowError,
                false,
                dur_or_ms,
                task,
                binding,
            )
        }
        AsyncIntrinsic::TimeoutOption => {
            let task = operands.pop().expect("timeout task");
            let dur_or_ms = operands.pop().expect("timeout duration");
            exec_timeout(host, TimeoutKind::Option, false, dur_or_ms, task, binding)
        }
        AsyncIntrinsic::TimeoutOrElse => {
            let task = operands.pop().expect("task");
            let fb = operands.pop().expect("fallback");
            let dur = operands.pop().expect("dur");
            exec_timeout(host, TimeoutKind::OrElse(fb), true, dur, task, binding)
        }
        _ => unreachable!("non parallel/race/timeout intrinsic"),
    }
}

pub fn exec_fiber_all<H: CoordHost>(
    host: &mut H,
    mode: AllMode,
    list_val: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let ids = extract_fiber_list(host, list_val)?;
    if ids.is_empty() {
        let empty = host.c_heap_mut().construct("$list", vec![])?;
        return host.c_store_val(binding, empty);
    }
    let coord_id = alloc_coord_id(host);
    let parent = host.c_active_fiber();
    let mut pending = 0;
    let mut results: Vec<Option<Value>> = (0..ids.len()).map(|_| None).collect();
    let mut first_failure: Option<CauseToken> = None;
    for (idx, fid) in ids.iter().copied().enumerate() {
        let running = host
            .c_fiber_table()
            .get(&fid)
            .is_some_and(|r| matches!(r.outcome, FiberOutcome::Running));
        if running {
            if let Some(rec) = host.c_fiber_table_mut().get_mut(&fid) {
                rec.waiters.push(FiberWaiter {
                    fiber: parent,
                    kind: FiberWaitKind::CoordDone {
                        coord_id,
                        index: idx,
                    },
                });
            }
            pending += 1;
        } else if matches!(mode, AllMode::AwaitAll) {
            results[idx] = Some(host.c_fiber_outcome_to_exit(fid)?);
        } else {
            enum OutcomeCopy {
                Ok(Value),
                Fail(flick_vm_core::ObjectId),
                None,
            }
            let copy = match &host.c_fiber_table()[&fid].outcome {
                FiberOutcome::Success(v) => OutcomeCopy::Ok(v.representation()),
                FiberOutcome::Failure(c) if first_failure.is_none() => {
                    OutcomeCopy::Fail(c.object_id())
                }
                _ => OutcomeCopy::None,
            };
            match copy {
                OutcomeCopy::Ok(rep) => {
                    results[idx] = Some(host.c_heap_mut().dup(&rep)?);
                }
                OutcomeCopy::Fail(cid) => {
                    first_failure = Some(host.c_heap_mut().dup_cause_id(cid)?);
                }
                OutcomeCopy::None => {}
            }
        }
    }
    if pending == 0 {
        if let Some(cause) = first_failure {
            host.c_heap_mut()
                .drop_values(results.into_iter().flatten().collect())?;
            host.c_set_failure_elected(cause);
            return Ok(());
        }
        let items: Vec<Value> = results
            .into_iter()
            .map(|o| o.unwrap_or(Value::Unit))
            .collect();
        let list = host.c_heap_mut().construct("$list", items)?;
        return host.c_store_val(binding, list);
    }
    let stopping = first_failure.is_some();
    let owner = host.c_current_owner();
    host.c_coords_mut().insert(
        coord_id,
        CoordState {
            parent_fiber: parent,
            target: LayerBuildTarget::Local(binding),
            kind: CoordKind::All {
                mode,
                queued: VecDeque::new(),
                children: ids,
                results,
                first_failure,
                stopping,
                pending,
                owner,
            },
        },
    );
    host.c_park_current(ParkReason::Coord { coord_id })
}

pub fn exec_fiber_interrupt_all<H: CoordHost>(
    host: &mut H,
    list_val: Value,
    by: Option<u64>,
    binding: H::Binding,
) -> Result<(), Error> {
    let ids = extract_fiber_list(host, list_val)?;
    let interruptor = by.unwrap_or(host.c_active_fiber() as u64);
    for &fid in &ids {
        host.c_request_interrupt(fid, interruptor)?;
    }
    let coord_id = alloc_coord_id(host);
    let parent = host.c_active_fiber();
    let mut pending = 0;
    for (idx, fid) in ids.into_iter().enumerate() {
        if host
            .c_fiber_table()
            .get(&fid)
            .is_some_and(|r| matches!(r.outcome, FiberOutcome::Running))
        {
            if let Some(rec) = host.c_fiber_table_mut().get_mut(&fid) {
                rec.waiters.push(FiberWaiter {
                    fiber: parent,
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
        return host.c_store_unit(binding);
    }
    host.c_coords_mut().insert(
        coord_id,
        CoordState {
            parent_fiber: parent,
            target: LayerBuildTarget::Local(binding),
            kind: CoordKind::WaitAll {
                pending,
                done_value: Value::Unit,
            },
        },
    );
    host.c_park_current(ParkReason::Coord { coord_id })
}

pub fn start_parallel_tasks<H: CoordHost>(
    host: &mut H,
    tasks: Vec<Value>,
    mode: AllMode,
    limit: usize,
    binding: H::Binding,
) -> Result<(), Error> {
    if tasks.is_empty() {
        let empty = host.c_heap_mut().construct("$list", vec![])?;
        return host.c_store_val(binding, empty);
    }
    match host.c_check_active_interrupt() {
        Ok(true) => {
            host.c_heap_mut().drop_values(tasks)?;
            return Ok(());
        }
        Ok(false) => {}
        Err(err) => {
            host.c_heap_mut().drop_values(tasks)?;
            return Err(err);
        }
    }
    let total = tasks.len();
    let initial = if limit == 0 { total } else { limit.min(total) };
    let coord_id = alloc_coord_id(host);
    let parent = host.c_active_fiber();
    let owner = host.c_current_owner();
    let ev = host.c_current_evidence();
    let mut iter = tasks.into_iter().enumerate();
    let mut children = Vec::with_capacity(initial);
    for _ in 0..initial {
        let (idx, t) = iter.next().expect("initial task");
        let services = host.c_snapshot_active_services()?;
        let refs = host.c_snapshot_fiber_refs()?;
        let cid = host.c_spawn_raw_fiber(owner, ev, t, services, refs, 0)?;
        if let Some(rec) = host.c_fiber_table_mut().get_mut(&cid) {
            rec.coord_parent = Some((coord_id, idx));
        }
        children.push(cid);
    }
    let queued: VecDeque<(usize, Value)> = iter.collect();
    host.c_coords_mut().insert(
        coord_id,
        CoordState {
            parent_fiber: parent,
            target: LayerBuildTarget::Local(binding),
            kind: CoordKind::All {
                mode,
                queued,
                children,
                results: (0..total).map(|_| None).collect(),
                first_failure: None,
                stopping: false,
                pending: initial,
                owner,
            },
        },
    );
    host.c_park_current(ParkReason::Coord { coord_id })
}
