//! Shared `Deferred`, `TestClock` advance, and `Random.with_seed` semantics across
//! Reference and Engine VMs.

use std::collections::BTreeMap;
use std::fmt;
use std::mem;

use flick_core::ir::memory::AsyncIntrinsic;
use flick_vm_core::Error;
use flick_vm_stdlib::primitives;

use crate::async_types::{DeferredOutcome, DeferredState, ParkReason, TestClockAdvance};
use crate::kernel_heap::KernelHeap;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::value::{KernelCause, KernelExitData, KernelValue};

/// Extracts and validates the deferred id from `val`.
pub fn deferred_id_of<H: KernelRuntimeHeap>(
    heap: &H,
    execution: usize,
    val: &H::Val,
) -> Result<usize, Error> {
    heap.k_deferred_id_of(execution, val)
}

/// Host interface connecting Reference and Engine `Machine`s to shared
/// `Deferred`, `TestClock`, and `Random` primitives.
pub trait DeferredHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;

    fn d_heap_mut(&mut self) -> &mut Self::Heap;
    fn d_execution(&self) -> usize;
    fn d_active_fiber(&self) -> usize;
    fn d_deferreds_mut(&mut self) -> &mut BTreeMap<usize, DeferredState<Self::Binding, Self::Val>>;
    fn d_next_deferred_mut(&mut self) -> &mut usize;
    fn d_virtual_now_mut(&mut self) -> &mut u64;
    fn d_test_clock_mode(&self) -> bool;
    fn d_test_clock_waiter_mut(&mut self) -> &mut Option<TestClockAdvance<Self::Binding>>;
    fn d_next_rng_mut(&mut self) -> &mut usize;
    fn d_isaac_rngs_mut(&mut self) -> &mut BTreeMap<usize, primitives::IsaacRng>;
    fn d_seeded_random_mut(&mut self) -> &mut Option<usize>;

    fn d_check_active_interrupt(&mut self) -> Result<bool, Error>;
    fn d_interrupt_cause(&mut self, by: u64) -> Result<Self::Cause, Error>;
    fn d_store_val(&mut self, binding: Self::Binding, val: Self::Val) -> Result<(), Error>;
    fn d_store_bool(&mut self, binding: Self::Binding, b: bool) -> Result<(), Error>;
    fn d_store_unit(&mut self, binding: Self::Binding) -> Result<(), Error>;
    fn d_set_failure_elected(&mut self, cause: Self::Cause);
    fn d_park_current(&mut self, reason: ParkReason<Self::Binding, Self::Id>) -> Result<(), Error>;
    fn d_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: Self::Binding,
        val: Self::Val,
    ) -> Result<(), Error>;
    fn d_wake_fiber_with_failure(&mut self, fiber: usize, cause: Self::Cause) -> Result<(), Error>;
    fn d_wake_fiber_run_task(
        &mut self,
        fiber: usize,
        binding: Self::Binding,
        task: Self::Val,
    ) -> Result<(), Error>;
    fn d_await_self(&mut self, binding: Self::Binding, task: Self::Val) -> Result<(), Error>;
    fn d_await_restore_random(
        &mut self,
        task: Self::Val,
        previous: Option<usize>,
        rng_id: usize,
        binding: Self::Binding,
    ) -> Result<(), Error>;
}

/// Allocates a new `Deferred` handle and stores it in `binding`.
pub fn exec_deferred_make<H: DeferredHost>(host: &mut H, binding: H::Binding) -> Result<(), Error> {
    let id = *host.d_next_deferred_mut();
    *host.d_next_deferred_mut() = id.checked_add(1).expect("deferred id overflow");
    host.d_deferreds_mut().insert(
        id,
        DeferredState {
            outcome: None,
            waiters: Vec::new(),
        },
    );
    let execution = host.d_execution();
    let val = host.d_heap_mut().k_alloc_deferred(execution, id);
    host.d_store_val(binding, val)
}

/// Dispatches `Deferred` intrinsics given popped operand values.
pub fn exec_deferred_intrinsic<H: DeferredHost>(
    host: &mut H,
    op: AsyncIntrinsic,
    operands: &mut Vec<H::Val>,
    binding: H::Binding,
) -> Result<(), Error> {
    match op {
        AsyncIntrinsic::DeferredMake => {
            host.d_heap_mut().k_drop_values(mem::take(operands))?;
            exec_deferred_make(host, binding)
        }
        AsyncIntrinsic::DeferredIsDone => {
            let d_val = operands.pop().expect("deferred");
            let execution = host.d_execution();
            let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
            host.d_heap_mut().k_drop(d_val)?;
            let done = host
                .d_deferreds_mut()
                .get(&id)
                .is_some_and(|d| d.outcome.is_some());
            host.d_store_bool(binding, done)
        }
        AsyncIntrinsic::DeferredPoll => {
            let d_val = operands.pop().expect("deferred");
            exec_deferred_poll(host, d_val, binding)
        }
        AsyncIntrinsic::DeferredAwait => {
            let d_val = operands.pop().expect("deferred");
            exec_deferred_await(host, d_val, binding)
        }
        AsyncIntrinsic::DeferredDone => {
            let d_val = operands.pop().expect("deferred");
            let ex_val = operands.pop().expect("exit");
            let execution = host.d_execution();
            let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
            host.d_heap_mut().k_drop(d_val)?;
            let exit_data = host.d_heap_mut().k_extract_exit(ex_val)?;
            complete_deferred(host, id, DeferredOutcome::Exit(exit_data), binding)
        }
        AsyncIntrinsic::DeferredCompleteWith => {
            let d_val = operands.pop().expect("deferred");
            let task = operands.pop().expect("task");
            let execution = host.d_execution();
            let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
            host.d_heap_mut().k_drop(d_val)?;
            complete_deferred(host, id, DeferredOutcome::Task(task), binding)
        }
        AsyncIntrinsic::DeferredInterruptWith => {
            let d_val = operands.pop().expect("deferred");
            let fid_val = operands.pop().expect("fiber id");
            let execution = host.d_execution();
            let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
            let fid = host.d_heap_mut().k_decode_fiber_float(&fid_val)?;
            host.d_heap_mut().k_drop_values(vec![d_val, fid_val])?;
            let cause = host.d_interrupt_cause(fid)?;
            let cause_val = host.d_heap_mut().k_cause_to_val(cause);
            complete_deferred(
                host,
                id,
                DeferredOutcome::Exit(KernelExitData::Failure(cause_val)),
                binding,
            )
        }
        _ => unreachable!("non-deferred intrinsic"),
    }
}

pub fn exec_deferred_poll<H: DeferredHost>(
    host: &mut H,
    d_val: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let execution = host.d_execution();
    let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
    host.d_heap_mut().k_drop(d_val)?;
    let kind = match host
        .d_deferreds_mut()
        .get(&id)
        .and_then(|d| d.outcome.as_ref())
    {
        None => None,
        Some(DeferredOutcome::Task(t)) => Some(Ok(t.clone_rep())),
        Some(DeferredOutcome::Exit(KernelExitData::Success(v))) => Some(Err(Ok(v.clone_rep()))),
        Some(DeferredOutcome::Exit(KernelExitData::Failure(v))) => Some(Err(Err(v.clone_rep()))),
    };
    let out = match kind {
        None => host.d_heap_mut().k_construct_option(None)?,
        Some(Ok(rep)) => {
            let dup = host.d_heap_mut().k_dup(&rep)?;
            host.d_heap_mut().k_construct_option(Some(dup))?
        }
        Some(Err(Ok(v))) => {
            let dup = host.d_heap_mut().k_dup(&v)?;
            let task = host.d_heap_mut().k_alloc_exit_task(true, dup);
            host.d_heap_mut().k_construct_option(Some(task))?
        }
        Some(Err(Err(v))) => {
            let dup = host.d_heap_mut().k_dup(&v)?;
            let task = host.d_heap_mut().k_alloc_exit_task(false, dup);
            host.d_heap_mut().k_construct_option(Some(task))?
        }
    };
    host.d_store_val(binding, out)
}

pub fn exec_deferred_await<H: DeferredHost>(
    host: &mut H,
    d_val: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    enum AwaitReady<V> {
        Success(V),
        Failure(V),
        Task(V),
    }
    let execution = host.d_execution();
    let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
    host.d_heap_mut().k_drop(d_val)?;
    if host.d_check_active_interrupt()? {
        return Ok(());
    }
    let ready = match host
        .d_deferreds_mut()
        .get(&id)
        .and_then(|d| d.outcome.as_ref())
    {
        Some(DeferredOutcome::Exit(KernelExitData::Success(v))) => {
            Some(AwaitReady::Success(v.clone_rep()))
        }
        Some(DeferredOutcome::Exit(KernelExitData::Failure(v))) => {
            Some(AwaitReady::Failure(v.clone_rep()))
        }
        Some(DeferredOutcome::Task(t)) => Some(AwaitReady::Task(t.clone_rep())),
        None => None,
    };
    match ready {
        Some(AwaitReady::Success(rep)) => {
            let dup = host.d_heap_mut().k_dup(&rep)?;
            host.d_store_val(binding, dup)
        }
        Some(AwaitReady::Failure(rep)) => {
            let dup = host.d_heap_mut().k_dup(&rep)?;
            let cause = host.d_heap_mut().k_val_to_cause(dup)?;
            host.d_set_failure_elected(cause);
            Ok(())
        }
        Some(AwaitReady::Task(rep)) => {
            let dup = host.d_heap_mut().k_dup(&rep)?;
            host.d_await_self(binding, dup)
        }
        None => {
            let me = host.d_active_fiber();
            host.d_deferreds_mut()
                .get_mut(&id)
                .expect("deferred")
                .waiters
                .push((me, binding));
            host.d_park_current(ParkReason::Deferred { id })
        }
    }
}

pub fn complete_deferred<H: DeferredHost>(
    host: &mut H,
    id: usize,
    outcome: DeferredOutcome<H::Val>,
    binding: H::Binding,
) -> Result<(), Error> {
    enum OutcomeRep<V> {
        Success(V),
        Failure(V),
        Task(V),
    }
    let already_done = host
        .d_deferreds_mut()
        .get(&id)
        .is_some_and(|d| d.outcome.is_some());
    if already_done {
        let mut to_drop = Vec::new();
        match outcome {
            DeferredOutcome::Exit(KernelExitData::Success(v) | KernelExitData::Failure(v))
            | DeferredOutcome::Task(v) => to_drop.push(v),
        }
        host.d_heap_mut().k_drop_values(to_drop)?;
        return host.d_store_bool(binding, false);
    }
    let waiters = {
        let def = host.d_deferreds_mut().get_mut(&id).expect("deferred");
        def.outcome = Some(outcome);
        mem::take(&mut def.waiters)
    };
    let rep = match host.d_deferreds_mut()[&id]
        .outcome
        .as_ref()
        .expect("outcome")
    {
        DeferredOutcome::Exit(KernelExitData::Success(v)) => OutcomeRep::Success(v.clone_rep()),
        DeferredOutcome::Exit(KernelExitData::Failure(v)) => OutcomeRep::Failure(v.clone_rep()),
        DeferredOutcome::Task(t) => OutcomeRep::Task(t.clone_rep()),
    };
    for (waiter_fiber, waiter_binding) in waiters {
        match &rep {
            OutcomeRep::Success(r) => {
                let dup = host.d_heap_mut().k_dup(r)?;
                host.d_wake_fiber_with_value(waiter_fiber, waiter_binding, dup)?;
            }
            OutcomeRep::Failure(r) => {
                let dup = host.d_heap_mut().k_dup(r)?;
                let cause = host.d_heap_mut().k_val_to_cause(dup)?;
                host.d_wake_fiber_with_failure(waiter_fiber, cause)?;
            }
            OutcomeRep::Task(t) => {
                let dup = host.d_heap_mut().k_dup(t)?;
                host.d_wake_fiber_run_task(waiter_fiber, waiter_binding, dup)?;
            }
        }
    }
    host.d_store_bool(binding, true)
}

pub fn exec_test_clock_adjust<H: DeferredHost>(
    host: &mut H,
    dur: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let ns = host.d_heap_mut().k_duration_sleep_nanos(&dur)?.unwrap_or(0);
    host.d_heap_mut().k_drop(dur)?;
    let target_ns = host.d_virtual_now_mut().saturating_add(ns);
    start_test_clock_advance(host, target_ns, binding)
}

pub fn exec_test_clock_set_time<H: DeferredHost>(
    host: &mut H,
    ms_val: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let ms = match host.d_heap_mut().k_as_float(&ms_val) {
        Ok(f) => {
            host.d_heap_mut().k_drop(ms_val)?;
            f
        }
        Err(err) => {
            host.d_heap_mut().k_drop(ms_val)?;
            return Err(err);
        }
    };
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        clippy::cast_precision_loss,
        reason = "virtual clock timestamp in non-negative ns"
    )]
    let target_ns = if ms <= 0.0 || !ms.is_finite() {
        0
    } else {
        (ms * 1_000_000.0).round().min((u64::MAX / 2) as f64) as u64
    };
    start_test_clock_advance(host, target_ns, binding)
}

fn start_test_clock_advance<H: DeferredHost>(
    host: &mut H,
    target_ns: u64,
    binding: H::Binding,
) -> Result<(), Error> {
    if !host.d_test_clock_mode() {
        let now = host.d_virtual_now_mut();
        if target_ns > *now {
            *now = target_ns;
        }
        return host.d_store_unit(binding);
    }
    let active = host.d_active_fiber();
    *host.d_test_clock_waiter_mut() = Some(TestClockAdvance {
        caller_fiber: active,
        binding,
        target_ns,
    });
    host.d_park_current(ParkReason::TestClock)
}

pub fn exec_random_with_seed<H: DeferredHost>(
    host: &mut H,
    seed_val: H::Val,
    task: H::Val,
    binding: H::Binding,
) -> Result<(), Error> {
    let seed = match host.d_heap_mut().k_as_float(&seed_val) {
        Ok(f) => {
            host.d_heap_mut().k_drop(seed_val)?;
            f
        }
        Err(err) => {
            host.d_heap_mut().k_drop_values(vec![seed_val, task])?;
            return Err(err);
        }
    };
    let id = *host.d_next_rng_mut();
    *host.d_next_rng_mut() = id.checked_add(1).expect("rng id overflow");
    host.d_isaac_rngs_mut()
        .insert(id, primitives::IsaacRng::from_seed(seed));
    let prev = host.d_seeded_random_mut().replace(id);
    host.d_await_restore_random(task, prev, id, binding)
}
