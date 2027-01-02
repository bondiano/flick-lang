//! Shared cooperative fiber context, spawn, wait, interrupt, sleep, cached
//! cell, and service/ref snapshot helpers across Reference and Engine VMs.

use std::collections::VecDeque;
use std::fmt;

use flick_vm_core::{CauseToken, DefectSpec, Error};

use crate::async_types::{
    CachedCellState, CachedEntry, FiberOutcome, FiberRecord, FiberWaitKind, FiberWaiter, FirstTurn,
    ParkReason, PendingProvideResult, SupervisorHook, TimerAction,
};
use crate::evidence::OwnerEvidence;
use crate::inherited::InheritedFrom;
use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::scopes::OwnerState;
use crate::signals::ended_wait;
use crate::value::{KernelCause, KernelValue};

/// Suspended or staged execution state of a cooperative fiber.
pub struct FiberContext<V, Frame, Discard, Op, Extra, C = CauseToken> {
    pub current_owner: usize,
    pub current_evidence: Option<OwnerEvidence>,
    pub frames: Vec<Frame>,
    pub registers: Extra,
    pub discard: Option<Discard>,
    pub ready: Option<usize>,
    pub scratch: Vec<V>,
    pub pending: Option<V>,
    pub failure: Option<C>,
    pub failure_elected: bool,
    pub pending_handler: Option<V>,
    pub top: Option<V>,
    pub arguments: VecDeque<V>,
    pub inherited_services: Vec<V>,
    pub inherited_tail_ops: Vec<Op>,
    pub inherited_from: InheritedFrom,
    pub fiber_refs: flick_vm_core::StringMap<V>,
    pub mask_depth: usize,
    pub interrupt_requested: Option<u64>,
    pub seeded_random: Option<usize>,
    pub pending_resume_close: Option<usize>,
    pub pending_provide_result: Option<PendingProvideResult<V, C>>,
    pub pending_layer_build: Option<(V, usize, usize)>,
}

impl<V, Frame, Discard, Op, Extra: Default, C> FiberContext<V, Frame, Discard, Op, Extra, C> {
    /// Creates an empty parked fiber context bound to `owner` and `evidence`.
    pub fn empty(owner: usize, evidence: Option<OwnerEvidence>) -> Self {
        Self {
            current_owner: owner,
            current_evidence: evidence,
            frames: Vec::new(),
            registers: Extra::default(),
            discard: None,
            ready: None,
            scratch: Vec::new(),
            pending: None,
            failure: None,
            failure_elected: false,
            pending_handler: None,
            top: None,
            arguments: VecDeque::new(),
            inherited_services: Vec::new(),
            inherited_tail_ops: Vec::new(),
            inherited_from: InheritedFrom::default(),
            fiber_refs: flick_vm_core::StringMap::new(),
            mask_depth: 0,
            interrupt_requested: None,
            seeded_random: None,
            pending_resume_close: None,
            pending_provide_result: None,
            pending_layer_build: None,
        }
    }
}

/// Validates and extracts a fiber ID from a `FiberHandle` value.
pub fn fiber_id_of<H: KernelRuntimeHeap>(
    heap: &H,
    execution: usize,
    val: &H::Val,
) -> Result<usize, Error> {
    heap.k_fiber_id_of(execution, val)
}

/// Returns whether runtime fiber metrics tracking is enabled in `services`.
pub fn runtime_metrics_enabled<H: KernelRuntimeHeap>(heap: &mut H, services: &[H::Val]) -> bool {
    let mut budget = 64u64;
    for s in services {
        if let Ok(Some(val)) =
            heap.k_lookup_layer_service(s, "effect/Metric/RuntimeEnabled", &mut budget)
        {
            let res = val.as_bool() == Some(true);
            let _ = heap.k_drop(val);
            return res;
        }
    }
    false
}

/// Duplicates borrowed service representations (`reps`) cleanly, releasing
/// partially duplicated values if an error occurs.
pub fn duplicate_service_reps<H: KernelHeap>(
    heap: &mut H,
    reps: Vec<H::Val>,
) -> Result<Vec<H::Val>, Error> {
    let mut owned = Vec::with_capacity(reps.len());
    for rep in reps {
        match heap.k_dup(&rep) {
            Ok(v) => owned.push(v),
            Err(err) => {
                heap.k_drop_values(owned)?;
                return Err(err);
            }
        }
    }
    Ok(owned)
}

/// Duplicates the current fiber's `fiber_refs` map cleanly.
pub fn snapshot_fiber_refs<H: KernelHeap>(
    heap: &mut H,
    fiber_refs: &flick_vm_core::StringMap<H::Val>,
) -> Result<flick_vm_core::StringMap<H::Val>, Error> {
    let mut out = flick_vm_core::StringMap::new();
    let pairs: Vec<(String, H::Val)> = fiber_refs
        .iter()
        .map(|(k, v)| (k.clone(), v.clone_rep()))
        .collect();
    for (k, rep) in pairs {
        match heap.k_dup(&rep) {
            Ok(v) => {
                out.insert(k, v);
            }
            Err(err) => {
                heap.k_drop_values(out.into_values().collect())?;
                return Err(err);
            }
        }
    }
    Ok(out)
}

/// Host interface connecting Reference and Engine `Machine`s to fiber spawn,
/// join/await, interrupt, sleep, and cached cell operations.
pub trait FiberOpsHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;

    fn f_heap(&self) -> &Self::Heap;
    fn f_heap_mut(&mut self) -> &mut Self::Heap;
    fn f_execution(&self) -> usize;
    fn f_active_fiber(&self) -> usize;
    fn f_owners_mut(&mut self) -> &mut [OwnerState<Self::Val, Self::Cause, Self::Id>];
    fn f_owner_index(&self, val: &Self::Val) -> Result<usize, Error>;
    fn f_fiber_table(
        &self,
    ) -> &flick_vm_core::IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn f_fiber_table_mut(
        &mut self,
    ) -> &mut flick_vm_core::IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn f_cached_cells_mut(&mut self) -> &mut flick_vm_core::IdMap<CachedCellState<Self::Val>>;
    fn f_next_cached_mut(&mut self) -> &mut usize;

    fn f_snapshot_active_services(&mut self) -> Result<Vec<Self::Val>, Error>;
    fn f_snapshot_fiber_refs(&mut self) -> Result<flick_vm_core::StringMap<Self::Val>, Error>;
    fn f_spawn_raw_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        task: Self::Val,
        services: Vec<Self::Val>,
        refs: flick_vm_core::StringMap<Self::Val>,
        parent_mask: usize,
    ) -> Result<usize, Error>;
    fn f_check_active_interrupt(&mut self) -> Result<bool, Error>;
    fn f_request_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error>;
    fn f_fiber_outcome_to_exit(&mut self, fid: usize) -> Result<Self::Val, Error>;
    fn f_register_timer(&mut self, delay_ns: u64, action: TimerAction<Self::Binding>) -> usize;
    fn f_park_current(&mut self, reason: ParkReason<Self::Binding, Self::Id>) -> Result<(), Error>;
    fn f_yield_current(&mut self, front_child: Option<usize>) -> Result<(), Error>;
    fn f_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error>;
    fn f_store_val(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;
    fn f_store_unit(&mut self, binding: Self::Binding) -> Result<(), Error>;
    fn f_set_failure_elected(&mut self, cause: Self::Cause);
}

/// Allocates a fresh unique fiber ID.
pub fn alloc_fiber_id(next_fiber: &mut usize) -> usize {
    let id = *next_fiber;
    *next_fiber = next_fiber.checked_add(1).expect("fiber id overflow");
    id
}

/// Spawns a supervised child fiber inside `owner` from popped operands
/// `(owner_val, supervisor, task)`.
pub fn exec_fiber_spawn<H: FiberOpsHost>(
    host: &mut H,
    owner_val: &H::Val,
    supervisor: H::Val,
    task: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let owner = host.f_owner_index(owner_val)?;
    if !host.f_owners_mut()[owner].is_open() {
        host.f_heap_mut().k_drop_values(vec![supervisor, task])?;
        return host.f_raise_defect(DefectSpec::custom(
            "Error: the owner is closing: it admits no new children",
        ));
    }
    let services = host.f_snapshot_active_services()?;
    let sup_services = host.f_snapshot_active_services()?;
    let refs = host.f_snapshot_fiber_refs()?;
    let ev = Some(OwnerEvidence {
        heap: host.f_heap().k_identity(),
        execution: host.f_execution(),
        index: owner,
    });
    let child_id = host.f_spawn_raw_fiber(owner, ev, task, services, refs, 0)?;
    host.f_owners_mut()[owner].children.insert(child_id);
    host.f_owners_mut()[owner].watchers += 1;
    if let Some(rec) = host.f_fiber_table_mut().get_mut(&child_id) {
        rec.owner = Some(owner);
        rec.first_turn = Some(FirstTurn::NEW);
        rec.supervisor = Some(SupervisorHook {
            owner,
            callback: supervisor,
            services: sup_services,
        });
    }
    let execution = host.f_execution();
    let handle = host.f_heap_mut().k_alloc_fiber_handle(execution, child_id);
    host.f_store_val(binding, handle)
}

/// Waits for `fib_val` to complete under `kind` (`Join`, `Await`, or `Interrupt`).
pub fn exec_fiber_wait<H: FiberOpsHost>(
    host: &mut H,
    fib_val: H::Val,
    kind: FiberWaitKind<H::Binding>,
) -> Result<(), Error> {
    enum DoneOut<V, Id> {
        Ok(V),
        Fail(Id),
        Running,
    }
    let target = fiber_id_of(host.f_heap(), host.f_execution(), &fib_val)?;
    host.f_heap_mut().k_drop(fib_val)?;
    if host.f_check_active_interrupt()? {
        return Ok(());
    }
    let done = host
        .f_fiber_table()
        .get(&target)
        .is_some_and(|r| !matches!(r.outcome, FiberOutcome::Running));
    if done {
        let outcome = &host.f_fiber_table()[&target].outcome;
        return match ended_wait(host.f_heap(), outcome, kind)? {
            FiberWaitKind::Interrupt(b) => host.f_store_unit(b),
            FiberWaitKind::Join(b) => {
                let out = match &host.f_fiber_table()[&target].outcome {
                    FiberOutcome::Success(v) => DoneOut::Ok(v.clone_rep()),
                    FiberOutcome::Failure(c) => DoneOut::Fail(c.object_id()),
                    FiberOutcome::Running => DoneOut::Running,
                };
                match out {
                    DoneOut::Ok(rep) => {
                        let dup = host.f_heap_mut().k_dup(&rep)?;
                        host.f_store_val(b, dup)
                    }
                    DoneOut::Fail(cid) => {
                        let dup = host.f_heap_mut().k_dup_cause_id(cid)?;
                        host.f_set_failure_elected(dup);
                        Ok(())
                    }
                    DoneOut::Running => Ok(()),
                }
            }
            FiberWaitKind::Await(b) => {
                let exit = host.f_fiber_outcome_to_exit(target)?;
                host.f_store_val(b, exit)
            }
            FiberWaitKind::CoordDone { .. } => Ok(()),
        };
    }
    let me = host.f_active_fiber();
    if let Some(rec) = host.f_fiber_table_mut().get_mut(&target) {
        rec.waiters.push(FiberWaiter { fiber: me, kind });
    }
    host.f_park_current(ParkReason::Fiber { target })
}

/// Sends an interrupt signal to `fib_val` and parks until it finishes.
pub fn exec_fiber_interrupt<H: FiberOpsHost>(
    host: &mut H,
    fib_val: H::Val,
    by: Option<u64>,
    binding: H::Binding,
) -> Result<(), Error> {
    let target = fiber_id_of(host.f_heap(), host.f_execution(), &fib_val)?;
    host.f_heap_mut().k_drop(fib_val)?;
    let interruptor = by.unwrap_or(host.f_active_fiber() as u64);
    host.f_request_interrupt(target, interruptor)?;
    let done = host
        .f_fiber_table()
        .get(&target)
        .is_some_and(|r| !matches!(r.outcome, FiberOutcome::Running));
    if done {
        return host.f_store_unit(binding);
    }
    let me = host.f_active_fiber();
    let kind = FiberWaitKind::Interrupt(binding);
    if let Some(rec) = host.f_fiber_table_mut().get_mut(&target) {
        rec.waiters.push(FiberWaiter { fiber: me, kind });
    }
    host.f_park_current(ParkReason::Fiber { target })
}

/// Sleeps the active fiber for `dur_val`, parks indefinitely if infinite, or
/// yields once if 0ns.
pub fn exec_effect_sleep<H: FiberOpsHost>(
    host: &mut H,
    dur_val: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let ns = host.f_heap().k_duration_sleep_nanos(&dur_val)?;
    host.f_heap_mut().k_drop(dur_val)?;
    if host.f_check_active_interrupt()? {
        return Ok(());
    }
    match ns {
        Some(0) => {
            host.f_store_unit(binding)?;
            host.f_yield_current(None)
        }
        None => host.f_park_current(ParkReason::Never),
        Some(delay_ns) => {
            let fiber = host.f_active_fiber();
            let timer_id =
                host.f_register_timer(delay_ns, TimerAction::WakeSleep { fiber, binding });
            host.f_park_current(ParkReason::Sleep { timer_id })
        }
    }
}

/// Allocates a cached effect cell with optional TTL and optional invalidation handle.
pub fn exec_cached_cell<H: FiberOpsHost>(
    host: &mut H,
    task: H::Val,
    ttl_ns: Option<u64>,
    with_invalidate: bool,
    binding: H::Binding,
) -> Result<(), Error> {
    let id = *host.f_next_cached_mut();
    *host.f_next_cached_mut() = id.checked_add(1).expect("cached id overflow");
    host.f_cached_cells_mut().insert(
        id,
        CachedCellState {
            task,
            ttl_ns,
            entry: CachedEntry::Empty,
        },
    );
    let execution = host.f_execution();
    let run_task = host.f_heap_mut().k_alloc_cached_run_task(execution, id);
    if with_invalidate {
        let inv_task = host
            .f_heap_mut()
            .k_alloc_cached_invalidate_task(execution, id);
        let pair = host
            .f_heap_mut()
            .k_construct_tuple(vec![run_task, inv_task])?;
        host.f_store_val(binding, pair)
    } else {
        host.f_store_val(binding, run_task)
    }
}
