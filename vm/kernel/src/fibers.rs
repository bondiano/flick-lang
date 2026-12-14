//! Shared cooperative fiber context, spawn, wait, interrupt, sleep, cached
//! cell, and service/ref snapshot helpers across Reference and Engine VMs.

use std::collections::{BTreeMap, VecDeque};

use flick_vm_core::{CauseToken, Data, DefectSpec, Error, Heap, ObjectId, Value};
use flick_vm_stdlib::runtime::layers as std_layers;
use flick_vm_stdlib::{self as stdlib, primitives};

use crate::async_types::{
    CachedCellState, CachedEntry, FiberOutcome, FiberRecord, FiberWaitKind, FiberWaiter,
    ParkReason, PendingProvideResult, SupervisorHook, TimerAction,
};
use crate::evidence::{OwnerEvidence, owner_handle};
use crate::scopes::OwnerState;

/// Suspended or staged execution state of a cooperative fiber.
pub struct FiberContext<V, Frame, Discard, Op, Extra> {
    pub current_owner: usize,
    pub current_evidence: Option<OwnerEvidence>,
    pub frames: Vec<Frame>,
    pub registers: Extra,
    pub discard: Option<Discard>,
    pub ready: Option<usize>,
    pub scratch: Vec<Value>,
    pub pending: Option<V>,
    pub failure: Option<CauseToken>,
    pub failure_elected: bool,
    pub pending_handler: Option<V>,
    pub top: Option<V>,
    pub arguments: VecDeque<Value>,
    pub inherited_services: Vec<Value>,
    pub inherited_tail_ops: Vec<Op>,
    pub fiber_refs: BTreeMap<String, Value>,
    pub mask_depth: usize,
    pub interrupt_requested: Option<u64>,
    pub seeded_random: Option<usize>,
    pub pending_resume_close: Option<usize>,
    pub pending_provide_result: Option<PendingProvideResult>,
    pub pending_layer_build: Option<(Value, usize, usize)>,
}

impl<V, Frame, Discard, Op, Extra: Default> FiberContext<V, Frame, Discard, Op, Extra> {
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
            fiber_refs: BTreeMap::new(),
            mask_depth: 0,
            interrupt_requested: None,
            seeded_random: None,
            pending_resume_close: None,
            pending_provide_result: None,
            pending_layer_build: None,
        }
    }
}

/// Validates and extracts a fiber ID from a `Data::FiberHandle` value.
pub fn fiber_id_of(heap: &Heap, execution: usize, val: &Value) -> Result<usize, Error> {
    let Value::Object(tok) = val else {
        return Err(Error::ExpectedFiber);
    };
    let Data::FiberHandle { execution: ex, id } = &heap.object(tok.id())?.data else {
        return Err(Error::ExpectedFiber);
    };
    if *ex != execution {
        return Err(Error::ExpectedFiber);
    }
    Ok(*id)
}

/// Returns whether runtime fiber metrics tracking is enabled in `services`.
pub fn runtime_metrics_enabled(heap: &Heap, services: &[Value]) -> bool {
    let mut budget = 64u64;
    for s in services {
        if let Ok(Some(val)) = std_layers::lookup_layer_service(
            heap,
            s,
            "effect/Metric/RuntimeEnabled",
            &mut stdlib::FuelCounter(&mut budget),
        ) {
            return matches!(val, Value::Bool(true));
        }
    }
    false
}

/// Duplicates borrowed service representations (`reps`) cleanly, releasing
/// partially duplicated values if an error occurs.
pub fn duplicate_service_reps(heap: &mut Heap, reps: Vec<Value>) -> Result<Vec<Value>, Error> {
    let mut owned = Vec::with_capacity(reps.len());
    for rep in reps {
        match heap.dup(&rep) {
            Ok(v) => owned.push(v),
            Err(err) => {
                heap.drop_values(owned)?;
                return Err(err);
            }
        }
    }
    Ok(owned)
}

/// Duplicates the current fiber's `fiber_refs` map cleanly.
pub fn snapshot_fiber_refs(
    heap: &mut Heap,
    fiber_refs: &BTreeMap<String, Value>,
) -> Result<BTreeMap<String, Value>, Error> {
    let mut out = BTreeMap::new();
    let pairs: Vec<(String, Value)> = fiber_refs
        .iter()
        .map(|(k, v)| (k.clone(), v.representation()))
        .collect();
    for (k, rep) in pairs {
        match heap.dup(&rep) {
            Ok(v) => {
                out.insert(k, v);
            }
            Err(err) => {
                heap.drop_values(out.into_values().collect())?;
                return Err(err);
            }
        }
    }
    Ok(out)
}

/// Host interface connecting Reference and Engine `Machine`s to fiber spawn,
/// join/await, interrupt, sleep, and cached cell operations.
pub trait FiberOpsHost {
    type Val;
    type Binding: Copy;

    fn f_heap(&self) -> &Heap;
    fn f_heap_mut(&mut self) -> &mut Heap;
    fn f_execution(&self) -> usize;
    fn f_active_fiber(&self) -> usize;
    fn f_owners_mut(&mut self) -> &mut [OwnerState<Self::Val>];
    fn f_owner_index(&self, val: &Value) -> Result<usize, Error>;
    fn f_fiber_table(&self) -> &BTreeMap<usize, FiberRecord<Self::Binding>>;
    fn f_fiber_table_mut(&mut self) -> &mut BTreeMap<usize, FiberRecord<Self::Binding>>;
    fn f_cached_cells_mut(&mut self) -> &mut BTreeMap<usize, CachedCellState>;
    fn f_next_cached_mut(&mut self) -> &mut usize;

    fn f_snapshot_active_services(&mut self) -> Result<Vec<Value>, Error>;
    fn f_snapshot_fiber_refs(&mut self) -> Result<BTreeMap<String, Value>, Error>;
    fn f_spawn_raw_fiber(
        &mut self,
        owner: usize,
        evidence: Option<OwnerEvidence>,
        task: Value,
        services: Vec<Value>,
        refs: BTreeMap<String, Value>,
        parent_mask: usize,
    ) -> Result<usize, Error>;
    fn f_check_active_interrupt(&mut self) -> Result<bool, Error>;
    fn f_request_interrupt(&mut self, fiber: usize, by: u64) -> Result<(), Error>;
    fn f_fiber_outcome_to_exit(&mut self, fid: usize) -> Result<Value, Error>;
    fn f_register_timer(&mut self, delay_ns: u64, action: TimerAction<Self::Binding>) -> usize;
    fn f_park_current(&mut self, reason: ParkReason<Self::Binding>) -> Result<(), Error>;
    fn f_yield_current(&mut self, front_child: Option<usize>) -> Result<(), Error>;
    fn f_raise_defect(&mut self, defect: DefectSpec) -> Result<(), Error>;
    fn f_store_val(&mut self, binding: Self::Binding, val: Value) -> Result<(), Error>;
    fn f_store_unit(&mut self, binding: Self::Binding) -> Result<(), Error>;
    fn f_set_failure_elected(&mut self, cause: CauseToken);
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
    owner_val: &Value,
    supervisor: Value,
    task: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let owner = host.f_owner_index(owner_val)?;
    if !host.f_owners_mut()[owner].is_open() {
        host.f_heap_mut().drop_values(vec![supervisor, task])?;
        return host.f_raise_defect(DefectSpec::custom(
            "Error: the owner is closing: it admits no new children",
        ));
    }
    let services = host.f_snapshot_active_services()?;
    let sup_services = host.f_snapshot_active_services()?;
    let refs = host.f_snapshot_fiber_refs()?;
    let ev = Some(OwnerEvidence::from_owner(&owner_handle(
        host.f_heap(),
        host.f_execution(),
        owner,
    )));
    let child_id = host.f_spawn_raw_fiber(owner, ev, task, services, refs, 0)?;
    host.f_owners_mut()[owner].children.insert(child_id);
    host.f_owners_mut()[owner].watchers += 1;
    if let Some(rec) = host.f_fiber_table_mut().get_mut(&child_id) {
        rec.owner = Some(owner);
        rec.supervisor = Some(SupervisorHook {
            owner,
            callback: supervisor,
            services: sup_services,
        });
    }
    let execution = host.f_execution();
    let handle = host.f_heap_mut().allocate(Data::FiberHandle {
        execution,
        id: child_id,
    });
    host.f_store_val(binding, handle)
}

/// Waits for `fib_val` to complete under `kind` (`Join`, `Await`, or `Interrupt`).
pub fn exec_fiber_wait<H: FiberOpsHost>(
    host: &mut H,
    fib_val: Value,
    kind: FiberWaitKind<H::Binding>,
) -> Result<(), Error> {
    enum DoneOut {
        Ok(Value),
        Fail(ObjectId),
        Running,
    }
    let target = fiber_id_of(host.f_heap(), host.f_execution(), &fib_val)?;
    host.f_heap_mut().drop_value(fib_val)?;
    if host.f_check_active_interrupt()? {
        return Ok(());
    }
    let done = host
        .f_fiber_table()
        .get(&target)
        .is_some_and(|r| !matches!(r.outcome, FiberOutcome::Running));
    if done {
        return match kind {
            FiberWaitKind::Interrupt(b) => host.f_store_unit(b),
            FiberWaitKind::Join(b) => {
                let out = match &host.f_fiber_table()[&target].outcome {
                    FiberOutcome::Success(v) => DoneOut::Ok(v.representation()),
                    FiberOutcome::Failure(c) => DoneOut::Fail(c.object_id()),
                    FiberOutcome::Running => DoneOut::Running,
                };
                match out {
                    DoneOut::Ok(rep) => {
                        let dup = host.f_heap_mut().dup(&rep)?;
                        host.f_store_val(b, dup)
                    }
                    DoneOut::Fail(cid) => {
                        let dup = host.f_heap_mut().dup_cause_id(cid)?;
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
    fib_val: Value,
    by: Option<u64>,
    binding: H::Binding,
) -> Result<(), Error> {
    let target = fiber_id_of(host.f_heap(), host.f_execution(), &fib_val)?;
    host.f_heap_mut().drop_value(fib_val)?;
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
    dur_val: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let ns = primitives::duration_sleep_nanos(host.f_heap(), &dur_val)?;
    host.f_heap_mut().drop_value(dur_val)?;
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
    task: Value,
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
    let run_task = host
        .f_heap_mut()
        .allocate(Data::CachedRunTask { execution, id });
    if with_invalidate {
        let inv_task = host
            .f_heap_mut()
            .allocate(Data::CachedInvalidateTask { execution, id });
        let pair = host
            .f_heap_mut()
            .construct("$tuple", vec![run_task, inv_task])?;
        host.f_store_val(binding, pair)
    } else {
        host.f_store_val(binding, run_task)
    }
}
