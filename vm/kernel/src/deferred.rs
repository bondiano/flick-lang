//! Shared `Deferred`, `TestClock` advance, and `Random.with_seed` semantics across
//! Reference and Engine VMs.

use std::collections::BTreeMap;
use std::mem;

use flick_core::ir::memory::AsyncIntrinsic;
use flick_vm_core::{CauseToken, Data, Error, ExitData, Heap, Value};
use flick_vm_stdlib::primitives;
use flick_vm_stdlib::runtime::coop as std_coop;

use crate::async_types::{DeferredOutcome, DeferredState, ParkReason, TestClockAdvance};

/// Extracts and validates the deferred id from `val`.
pub fn deferred_id_of(heap: &Heap, execution: usize, val: &Value) -> Result<usize, Error> {
    let Value::Object(tok) = val else {
        return Err(Error::ExpectedDeferred);
    };
    let Data::Deferred { execution: ex, id } = &heap.object(tok.id())?.data else {
        return Err(Error::ExpectedDeferred);
    };
    if *ex != execution {
        return Err(Error::ExpectedDeferred);
    }
    Ok(*id)
}

/// Host interface connecting Reference and Engine `Machine`s to shared
/// `Deferred`, `TestClock`, and `Random` primitives.
pub trait DeferredHost {
    type Binding: Copy;

    fn d_heap_mut(&mut self) -> &mut Heap;
    fn d_execution(&self) -> usize;
    fn d_active_fiber(&self) -> usize;
    fn d_deferreds_mut(&mut self) -> &mut BTreeMap<usize, DeferredState<Self::Binding>>;
    fn d_next_deferred_mut(&mut self) -> &mut usize;
    fn d_virtual_now_mut(&mut self) -> &mut u64;
    fn d_test_clock_mode(&self) -> bool;
    fn d_test_clock_waiter_mut(&mut self) -> &mut Option<TestClockAdvance<Self::Binding>>;
    fn d_next_rng_mut(&mut self) -> &mut usize;
    fn d_isaac_rngs_mut(&mut self) -> &mut BTreeMap<usize, primitives::IsaacRng>;
    fn d_seeded_random_mut(&mut self) -> &mut Option<usize>;

    fn d_check_active_interrupt(&mut self) -> Result<bool, Error>;
    fn d_interrupt_cause(&mut self, by: u64) -> Result<CauseToken, Error>;
    fn d_store_val(&mut self, binding: Self::Binding, val: Value) -> Result<(), Error>;
    fn d_store_bool(&mut self, binding: Self::Binding, b: bool) -> Result<(), Error>;
    fn d_store_unit(&mut self, binding: Self::Binding) -> Result<(), Error>;
    fn d_set_failure_elected(&mut self, cause: CauseToken);
    fn d_park_current(&mut self, reason: ParkReason<Self::Binding>) -> Result<(), Error>;
    fn d_wake_fiber_with_value(
        &mut self,
        fiber: usize,
        binding: Self::Binding,
        val: Value,
    ) -> Result<(), Error>;
    fn d_wake_fiber_with_failure(&mut self, fiber: usize, cause: CauseToken) -> Result<(), Error>;
    fn d_wake_fiber_run_task(
        &mut self,
        fiber: usize,
        binding: Self::Binding,
        task: Value,
    ) -> Result<(), Error>;
    fn d_await_self(&mut self, binding: Self::Binding, task: Value) -> Result<(), Error>;
    fn d_await_restore_random(
        &mut self,
        task: Value,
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
    let val = host.d_heap_mut().allocate(Data::Deferred { execution, id });
    host.d_store_val(binding, val)
}

/// Dispatches `Deferred` intrinsics given popped operand values.
pub fn exec_deferred_intrinsic<H: DeferredHost>(
    host: &mut H,
    op: AsyncIntrinsic,
    operands: &mut Vec<Value>,
    binding: H::Binding,
) -> Result<(), Error> {
    match op {
        AsyncIntrinsic::DeferredMake => {
            host.d_heap_mut().drop_values(mem::take(operands))?;
            exec_deferred_make(host, binding)
        }
        AsyncIntrinsic::DeferredIsDone => {
            let d_val = operands.pop().expect("deferred");
            let execution = host.d_execution();
            let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
            host.d_heap_mut().drop_value(d_val)?;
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
            host.d_heap_mut().drop_value(d_val)?;
            let exit_data = std_coop::extract_exit_data(host.d_heap_mut(), ex_val)?;
            complete_deferred(host, id, DeferredOutcome::Exit(exit_data), binding)
        }
        AsyncIntrinsic::DeferredCompleteWith => {
            let d_val = operands.pop().expect("deferred");
            let task = operands.pop().expect("task");
            let execution = host.d_execution();
            let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
            host.d_heap_mut().drop_value(d_val)?;
            complete_deferred(host, id, DeferredOutcome::Task(task), binding)
        }
        AsyncIntrinsic::DeferredInterruptWith => {
            let d_val = operands.pop().expect("deferred");
            let fid_val = operands.pop().expect("fiber id");
            let execution = host.d_execution();
            let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
            let fid = std_coop::decode_fiber_float(&fid_val)?;
            host.d_heap_mut().drop_values(vec![d_val, fid_val])?;
            let cause = host.d_interrupt_cause(fid)?;
            complete_deferred(
                host,
                id,
                DeferredOutcome::Exit(ExitData::Failure(cause.into_value())),
                binding,
            )
        }
        _ => unreachable!("non-deferred intrinsic"),
    }
}

pub fn exec_deferred_poll<H: DeferredHost>(
    host: &mut H,
    d_val: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let execution = host.d_execution();
    let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
    host.d_heap_mut().drop_value(d_val)?;
    let kind = match host
        .d_deferreds_mut()
        .get(&id)
        .and_then(|d| d.outcome.as_ref())
    {
        None => None,
        Some(DeferredOutcome::Task(t)) => Some(Ok(t.representation())),
        Some(DeferredOutcome::Exit(ExitData::Success(v))) => Some(Err(Ok(v.representation()))),
        Some(DeferredOutcome::Exit(ExitData::Failure(v))) => Some(Err(Err(v.representation()))),
    };
    let out = match kind {
        None => host.d_heap_mut().construct("Prelude.Option.None", vec![])?,
        Some(Ok(rep)) => {
            let dup = host.d_heap_mut().dup(&rep)?;
            host.d_heap_mut()
                .construct("Prelude.Option.Some", vec![dup])?
        }
        Some(Err(Ok(v))) => {
            let dup = host.d_heap_mut().dup(&v)?;
            let task = host
                .d_heap_mut()
                .allocate(Data::ExitTask(ExitData::Success(dup)));
            host.d_heap_mut()
                .construct("Prelude.Option.Some", vec![task])?
        }
        Some(Err(Err(v))) => {
            let dup = host.d_heap_mut().dup(&v)?;
            let task = host
                .d_heap_mut()
                .allocate(Data::ExitTask(ExitData::Failure(dup)));
            host.d_heap_mut()
                .construct("Prelude.Option.Some", vec![task])?
        }
    };
    host.d_store_val(binding, out)
}

pub fn exec_deferred_await<H: DeferredHost>(
    host: &mut H,
    d_val: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    enum AwaitReady {
        Success(Value),
        Failure(Value),
        Task(Value),
    }
    let execution = host.d_execution();
    let id = deferred_id_of(host.d_heap_mut(), execution, &d_val)?;
    host.d_heap_mut().drop_value(d_val)?;
    if host.d_check_active_interrupt()? {
        return Ok(());
    }
    let ready = match host
        .d_deferreds_mut()
        .get(&id)
        .and_then(|d| d.outcome.as_ref())
    {
        Some(DeferredOutcome::Exit(ExitData::Success(v))) => {
            Some(AwaitReady::Success(v.representation()))
        }
        Some(DeferredOutcome::Exit(ExitData::Failure(v))) => {
            Some(AwaitReady::Failure(v.representation()))
        }
        Some(DeferredOutcome::Task(t)) => Some(AwaitReady::Task(t.representation())),
        None => None,
    };
    match ready {
        Some(AwaitReady::Success(rep)) => {
            let dup = host.d_heap_mut().dup(&rep)?;
            host.d_store_val(binding, dup)
        }
        Some(AwaitReady::Failure(rep)) => {
            let dup = host.d_heap_mut().dup(&rep)?;
            let cause = CauseToken::from_cause_value(host.d_heap_mut(), dup)?;
            host.d_set_failure_elected(cause);
            Ok(())
        }
        Some(AwaitReady::Task(rep)) => {
            let dup = host.d_heap_mut().dup(&rep)?;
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
    outcome: DeferredOutcome,
    binding: H::Binding,
) -> Result<(), Error> {
    enum OutcomeRep {
        Success(Value),
        Failure(Value),
        Task(Value),
    }
    let already_done = host
        .d_deferreds_mut()
        .get(&id)
        .is_some_and(|d| d.outcome.is_some());
    if already_done {
        let mut to_drop = Vec::new();
        match outcome {
            DeferredOutcome::Exit(ExitData::Success(v) | ExitData::Failure(v))
            | DeferredOutcome::Task(v) => to_drop.push(v),
        }
        host.d_heap_mut().drop_values(to_drop)?;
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
        DeferredOutcome::Exit(ExitData::Success(v)) => OutcomeRep::Success(v.representation()),
        DeferredOutcome::Exit(ExitData::Failure(v)) => OutcomeRep::Failure(v.representation()),
        DeferredOutcome::Task(t) => OutcomeRep::Task(t.representation()),
    };
    for (waiter_fiber, waiter_binding) in waiters {
        match &rep {
            OutcomeRep::Success(r) => {
                let dup = host.d_heap_mut().dup(r)?;
                host.d_wake_fiber_with_value(waiter_fiber, waiter_binding, dup)?;
            }
            OutcomeRep::Failure(r) => {
                let dup = host.d_heap_mut().dup(r)?;
                let cause = CauseToken::from_cause_value(host.d_heap_mut(), dup)?;
                host.d_wake_fiber_with_failure(waiter_fiber, cause)?;
            }
            OutcomeRep::Task(t) => {
                let dup = host.d_heap_mut().dup(t)?;
                host.d_wake_fiber_run_task(waiter_fiber, waiter_binding, dup)?;
            }
        }
    }
    host.d_store_bool(binding, true)
}

pub fn exec_test_clock_adjust<H: DeferredHost>(
    host: &mut H,
    dur: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let ns = primitives::duration_sleep_nanos(host.d_heap_mut(), &dur)?.unwrap_or(0);
    host.d_heap_mut().drop_value(dur)?;
    let target_ns = host.d_virtual_now_mut().saturating_add(ns);
    start_test_clock_advance(host, target_ns, binding)
}

pub fn exec_test_clock_set_time<H: DeferredHost>(
    host: &mut H,
    ms_val: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let ms = match ms_val {
        Value::Float(f) => f,
        Value::Int(i) => f64::from(i),
        _ => {
            host.d_heap_mut().drop_value(ms_val)?;
            return Err(Error::ExpectedFloat);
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
    seed_val: Value,
    task: Value,
    binding: H::Binding,
) -> Result<(), Error> {
    let seed = match seed_val {
        Value::Float(f) => f,
        Value::Int(i) => f64::from(i),
        _ => {
            host.d_heap_mut().drop_values(vec![seed_val, task])?;
            return Err(Error::ExpectedFloat);
        }
    };
    let id = *host.d_next_rng_mut();
    *host.d_next_rng_mut() = id.checked_add(1).expect("rng id overflow");
    host.d_isaac_rngs_mut()
        .insert(id, primitives::IsaacRng::from_seed(seed));
    let prev = host.d_seeded_random_mut().replace(id);
    host.d_await_restore_random(task, prev, id, binding)
}
