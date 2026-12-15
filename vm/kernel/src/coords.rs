//! Shared structured concurrency coordinator launching (`parallel*`, `Effect.all`,
//! `Fiber.*_all`, `race*`, `timeout*`) and parent-interrupt propagation across
//! Reference and Engine VMs.

use std::collections::VecDeque;
use std::fmt;

use flick_core::ir::memory::AsyncIntrinsic;
use flick_vm_core::{DefectSpec, Error};

use crate::async_types::{
    AllMode, CoordKind, CoordState, FiberOutcome, FiberRecord, FiberWaitKind, FiberWaiter,
    LayerBuildTarget, ParkReason, TimeoutKind, TimerAction,
};
use crate::evidence::OwnerEvidence;
use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::race::{exec_timeout, start_race_tasks};
use crate::value::{KernelCause, KernelValue};

/// Host interface connecting Reference and Engine `Machine`s to structured
/// concurrency coordinator launching, completion, and interruption.
pub trait CoordHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;

    fn c_execution(&self) -> usize;
    fn c_heap(&self) -> &Self::Heap;
    fn c_heap_mut(&mut self) -> &mut Self::Heap;
    fn c_heap_and_fuel_mut(&mut self) -> (&mut Self::Heap, &mut u64);
    fn c_active_fiber(&self) -> usize;
    fn c_current_owner(&self) -> usize;
    fn c_current_evidence(&self) -> Option<OwnerEvidence>;
    fn c_owners_add_finalizer_close_child(&mut self, parent_owner: usize, child_owner: usize);
    fn c_coords_mut(
        &mut self,
    ) -> &mut flick_vm_core::IdMap<CoordState<Self::Binding, Self::Val, Self::Cause>>;
    fn c_next_coord_mut(&mut self) -> &mut usize;
    fn c_fiber_table(
        &self,
    ) -> &flick_vm_core::IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn c_fiber_table_mut(
        &mut self,
    ) -> &mut flick_vm_core::IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;

    fn c_fiber_id_of(&self, val: &Self::Val) -> Result<usize, Error>;
    fn c_fiber_outcome_to_exit(&mut self, fid: usize) -> Result<Self::Val, Error>;
    fn c_check_active_interrupt(&mut self) -> Result<bool, Error>;
    fn c_snapshot_active_services(&mut self) -> Result<Vec<Self::Val>, Error>;
    fn c_snapshot_fiber_refs(&mut self) -> Result<flick_vm_core::StringMap<Self::Val>, Error>;
    fn c_fiber_services_for_spawn(&mut self, fid: usize) -> Result<Vec<Self::Val>, Error>;
    fn c_fiber_refs_for_spawn(
        &mut self,
        fid: usize,
    ) -> Result<flick_vm_core::StringMap<Self::Val>, Error>;
    fn c_fiber_evidence(&self, fid: usize) -> Option<OwnerEvidence>;
    fn c_spawn_raw_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        task: Self::Val,
        services: Vec<Self::Val>,
        refs: flick_vm_core::StringMap<Self::Val>,
        parent_mask: usize,
    ) -> Result<usize, Error>;
    fn c_request_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error>;
    fn c_interrupt_cause(&mut self, by: u64) -> Result<Self::Cause, Error>;
    fn c_register_timer(&mut self, delay_ns: u64, action: TimerAction<Self::Binding>) -> usize;
    fn c_cancel_timer(&mut self, timer_id: usize);
    fn c_park_current(&mut self, reason: ParkReason<Self::Binding, Self::Id>) -> Result<(), Error>;
    fn c_store_val(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;
    fn c_store_unit(&mut self, binding: Self::Binding) -> Result<(), Error>;
    fn c_set_failure_elected(&mut self, cause: Self::Cause);
    fn c_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error>;
    fn c_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: Self::Binding,
        val: Self::Val,
    ) -> Result<(), Error>;
    fn c_wake_fiber_with_failure(&mut self, fiber: usize, cause: Self::Cause) -> Result<(), Error>;
    fn c_wake_fiber_build_value(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget<Self::Binding>,
        val: Self::Val,
    ) -> Result<(), Error>;
    fn c_wake_fiber_build_failure(
        &mut self,
        fiber: usize,
        target: LayerBuildTarget<Self::Binding>,
        cause: Self::Cause,
    ) -> Result<(), Error>;
    fn c_wake_fiber_run_task(
        &mut self,
        fiber: usize,
        binding: Self::Binding,
        task: Self::Val,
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
pub fn decode_concurrency<H: KernelRuntimeHeap>(heap: &H, val: &H::Val) -> Result<usize, Error> {
    heap.k_decode_concurrency(val)
}

/// Extracts fiber IDs from a Flick list of fiber handles.
pub fn extract_fiber_list<H: CoordHost>(
    host: &mut H,
    list_val: H::Val,
) -> Result<Vec<usize>, Error> {
    let exec = host.c_execution();
    let ids = host.c_heap().k_extract_fiber_list(exec, &list_val)?;
    host.c_heap_mut().k_drop(list_val)?;
    Ok(ids)
}

/// Dispatches `parallel*`, `Effect.all`, `race*`, and `timeout*` intrinsics.
pub fn exec_parallel_race_intrinsic<H: CoordHost>(
    host: &mut H,
    op: AsyncIntrinsic,
    operands: &mut Vec<H::Val>,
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
            let Some(limit) = limit_val.as_int() else {
                host.c_heap_mut().k_drop_values(vec![limit_val, list_val])?;
                return Err(Error::ExpectedInt);
            };
            if limit <= 0 {
                host.c_heap_mut().k_drop(list_val)?;
                return host.c_raise_defect(DefectSpec::custom(format!(
                    "RangeError: parallel_all needs a positive finite integer limit, not {limit}"
                )));
            }
            let tasks = host.c_heap_mut().k_clone_list(&list_val)?;
            host.c_heap_mut().k_drop(list_val)?;
            #[expect(clippy::cast_sign_loss, reason = "checked limit > 0")]
            start_parallel_tasks(host, tasks, AllMode::List, limit as usize, binding)
        }
        AsyncIntrinsic::ParallelResults => {
            let list_val = operands.pop().expect("parallel tasks");
            let tasks = host.c_heap_mut().k_clone_list(&list_val)?;
            host.c_heap_mut().k_drop(list_val)?;
            start_parallel_tasks(host, tasks, AllMode::Results, 0, binding)
        }
        AsyncIntrinsic::ParallelExits => {
            let list_val = operands.pop().expect("parallel tasks");
            let tasks = host.c_heap_mut().k_clone_list(&list_val)?;
            host.c_heap_mut().k_drop(list_val)?;
            start_parallel_tasks(host, tasks, AllMode::Exits, 0, binding)
        }
        AsyncIntrinsic::EffectAll => {
            let list_val = operands.pop().expect("effect all tasks");
            let conc_val = operands.pop().expect("concurrency");
            let limit = decode_concurrency(host.c_heap(), &conc_val)?;
            host.c_heap_mut().k_drop(conc_val)?;
            let tasks = host.c_heap_mut().k_clone_list(&list_val)?;
            host.c_heap_mut().k_drop(list_val)?;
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
            let tasks = host.c_heap_mut().k_clone_list(&list_val)?;
            host.c_heap_mut().k_drop(list_val)?;
            start_race_tasks(host, tasks, true, binding)
        }
        AsyncIntrinsic::RaceAllFirst => {
            let list_val = operands.pop().expect("race tasks");
            let tasks = host.c_heap_mut().k_clone_list(&list_val)?;
            host.c_heap_mut().k_drop(list_val)?;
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
    list_val: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let ids = extract_fiber_list(host, list_val)?;
    if ids.is_empty() {
        let empty = host.c_heap_mut().k_alloc_list(vec![])?;
        return host.c_store_val(binding, empty);
    }
    let coord_id = alloc_coord_id(host);
    let parent = host.c_active_fiber();
    let mut pending = 0;
    let mut results: Vec<Option<H::Val>> = (0..ids.len()).map(|_| None).collect();
    let mut first_failure: Option<H::Cause> = None;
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
            enum OutcomeCopy<V, Id> {
                Ok(V),
                Fail(Id),
                None,
            }
            let copy = match &host.c_fiber_table()[&fid].outcome {
                FiberOutcome::Success(v) => OutcomeCopy::Ok(v.clone_rep()),
                FiberOutcome::Failure(c) if first_failure.is_none() => {
                    OutcomeCopy::Fail(c.object_id())
                }
                _ => OutcomeCopy::None,
            };
            match copy {
                OutcomeCopy::Ok(rep) => {
                    results[idx] = Some(host.c_heap_mut().k_dup(&rep)?);
                }
                OutcomeCopy::Fail(cid) => {
                    first_failure = Some(host.c_heap_mut().k_dup_cause_id(cid)?);
                }
                OutcomeCopy::None => {}
            }
        }
    }
    if pending == 0 {
        if let Some(cause) = first_failure {
            host.c_heap_mut()
                .k_drop_values(results.into_iter().flatten().collect())?;
            host.c_set_failure_elected(cause);
            return Ok(());
        }
        let items: Vec<H::Val> = results
            .into_iter()
            .map(|o| o.unwrap_or_else(H::Val::unit))
            .collect();
        let list = host.c_heap_mut().k_alloc_list(items)?;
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
    list_val: H::Val,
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
                done_value: H::Val::unit(),
            },
        },
    );
    host.c_park_current(ParkReason::Coord { coord_id })
}

pub fn start_parallel_tasks<H: CoordHost>(
    host: &mut H,
    tasks: Vec<H::Val>,
    mode: AllMode,
    limit: usize,
    binding: H::Binding,
) -> Result<(), Error> {
    if tasks.is_empty() {
        let empty = host.c_heap_mut().k_alloc_list(vec![])?;
        return host.c_store_val(binding, empty);
    }
    match host.c_check_active_interrupt() {
        Ok(true) => {
            host.c_heap_mut().k_drop_values(tasks)?;
            return Ok(());
        }
        Ok(false) => {}
        Err(err) => {
            host.c_heap_mut().k_drop_values(tasks)?;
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
    let queued: VecDeque<(usize, H::Val)> = iter.collect();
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
