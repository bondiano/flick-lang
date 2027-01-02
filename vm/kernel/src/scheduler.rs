//! Shared cooperative scheduler, timer queue, and `TestClock` stepping across
//! Reference and Engine VMs.

use std::collections::VecDeque;
use std::fmt;

use flick_vm_core::Error;
use flick_vm_stdlib::{FIBER_QUANTUM, QUANTUM_VIRTUAL_NS};

use crate::async_types::{FiberRecord, ParkReason, TestClockAdvance, TimerAction, TimerEntry};
use crate::evidence::OwnerEvidence;
use crate::kernel_heap_rt::KernelRuntimeHeap;
use crate::scopes::OwnerState;
use crate::value::{KernelCause, KernelValue};

/// Host abstraction implemented by Reference and Engine `Machine` types to drive
/// shared scheduling, quantum preemption, timers, and child-fiber completion.
pub trait SchedulerHost {
    type Id: Copy + Eq + Ord + fmt::Debug;
    type Val: KernelValue<Id = Self::Id>;
    type Cause: KernelCause<Id = Self::Id>;
    type Heap: KernelRuntimeHeap<Id = Self::Id, Val = Self::Val, Cause = Self::Cause>;
    type Binding: Copy;
    type FiberCtx;

    fn s_execution(&self) -> usize;
    fn s_active_fiber(&self) -> usize;
    fn s_set_active_fiber(&mut self, fid: usize);
    fn s_quantum_mut(&mut self) -> &mut u32;
    fn s_virtual_now_ns(&self) -> u64;
    fn s_virtual_now_ns_mut(&mut self) -> &mut u64;
    fn s_next_timer_mut(&mut self) -> &mut usize;
    fn s_timers_mut(
        &mut self,
    ) -> &mut flick_vm_core::KeyedSlab<(u64, usize), TimerEntry<Self::Binding>>;
    fn s_run_queue_mut(&mut self) -> &mut VecDeque<usize>;
    fn s_parked_fibers_mut(&mut self) -> &mut flick_vm_core::IdMap<Self::FiberCtx>;
    fn s_fiber_table(
        &self,
    ) -> &flick_vm_core::IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn s_fiber_table_mut(
        &mut self,
    ) -> &mut flick_vm_core::IdMap<FiberRecord<Self::Binding, Self::Val, Self::Cause, Self::Id>>;
    fn s_owners_mut(&mut self) -> &mut [OwnerState<Self::Val, Self::Cause, Self::Id>];
    fn s_root_defects_mut(&mut self) -> &mut Vec<Self::Cause>;
    fn s_test_clock_waiter_mut(&mut self) -> &mut Option<TestClockAdvance<Self::Binding>>;
    fn s_fiber_refs(&self) -> &flick_vm_core::StringMap<Self::Val>;
    fn s_heap(&self) -> &Self::Heap;
    fn s_heap_mut(&mut self) -> &mut Self::Heap;
    fn s_heap_and_fuel_mut(&mut self) -> (&mut Self::Heap, &mut u64);

    fn s_owner_evidence(&self, owner: usize) -> OwnerEvidence;
    fn s_is_sync_task_active(&self) -> bool;
    fn s_interrupt_requested(&self) -> Option<u64>;
    fn s_has_modify_or_global_frame(&self) -> bool;
    fn s_check_active_interrupt(&mut self) -> Result<bool, Error>;
    /// Ends the first turn of the active fiber, which ran long without a wait.
    fn s_end_first_turn(&mut self) -> Result<(), Error>;
    fn s_deliver_host_interrupt(&mut self) -> Result<bool, Error>;
    fn s_await_host_interrupt(&mut self) -> Result<bool, Error>;
    fn s_sync_live_clock(&mut self) -> u64;
    fn s_uses_live_clock(&self) -> bool;
    fn s_wait_and_fire_live_timer(&mut self) -> Result<bool, Error>;
    fn s_yield_on_idle_active(&self) -> bool;
    fn s_test_clock_mode(&self) -> bool;
    fn s_has_pending_foreign_work(&self) -> bool;
    fn s_has_pending_host_tasks(&self) -> bool;
    fn s_try_poll_host_tasks_nonblocking(&mut self) -> Result<bool, Error> {
        Ok(false)
    }
    fn s_wait_host_tasks_or_timer(&mut self) -> Result<bool, Error> {
        Ok(false)
    }
    fn s_try_poll_bridge_nonblocking(&mut self) -> Result<bool, Error>;
    fn s_poll_bridge_with_timer_budget(&mut self) -> Result<bool, Error>;
    fn s_poll_bridge_once(&mut self) -> Result<(), Error>;
    fn s_set_idle_yield(&mut self, active_finished: bool);

    fn s_swap_and_drain_parked(&mut self, next_ctx: Self::FiberCtx) -> Result<(), Error>;
    fn s_switch_to_fiber(&mut self, next_id: usize);
    fn s_wake_fiber_with_value(
        &mut self,
        fib: usize,
        binding: Self::Binding,
        val: Self::Val,
    ) -> Result<(), Error>;
    fn s_wake_fiber_with_failure(&mut self, fib: usize, cause: Self::Cause) -> Result<(), Error>;
    fn s_wake_owner_closer(&mut self, owner: usize);
    fn s_on_timeout_timer(&mut self, coord_id: usize) -> Result<(), Error>;
    fn s_on_group_child_done(
        &mut self,
        group_id: usize,
        entry_key: usize,
        fid: usize,
    ) -> Result<(), Error>;
    fn s_on_coord_child_done(
        &mut self,
        coord_id: usize,
        idx: usize,
        fid: usize,
    ) -> Result<(), Error>;
    fn s_on_pending_host_cb(&mut self, fid: usize) -> Result<(), Error>;
    /// Tells an attached debugger that `fid` runs no more.
    fn s_debug_fiber_ended(&mut self, fid: usize);
    fn s_spawn_supervisor_fiber(
        &mut self,
        owner: usize,
        evidence: OwnerEvidence,
        callback: Self::Val,
        cause_val: Self::Val,
        services: Vec<Self::Val>,
    ) -> Result<usize, Error>;
}

/// Switches to the next runnable fiber, fires timers or polls host work when
/// idle, and detects deadlocks when no runnable work remains.
pub fn schedule_next<H: SchedulerHost>(host: &mut H, active_finished: bool) -> Result<(), Error> {
    if host.s_is_sync_task_active() {
        return Ok(());
    }
    loop {
        if let Some(next_id) = host.s_run_queue_mut().pop_front() {
            if !host.s_parked_fibers_mut().contains_key(&next_id) {
                if next_id == host.s_active_fiber() && !active_finished {
                    *host.s_quantum_mut() = FIBER_QUANTUM;
                    return Ok(());
                }
                continue;
            }
            if active_finished {
                let next_ctx = host
                    .s_parked_fibers_mut()
                    .remove(&next_id)
                    .expect("next fiber context");
                host.s_swap_and_drain_parked(next_ctx)?;
                host.s_set_active_fiber(next_id);
                *host.s_quantum_mut() = FIBER_QUANTUM;
            } else {
                host.s_switch_to_fiber(next_id);
            }
            return Ok(());
        }
        if host.s_try_poll_host_tasks_nonblocking()? {
            continue;
        }
        if host.s_try_poll_bridge_nonblocking()? {
            continue;
        }
        match step_idle_scheduler(host, active_finished)? {
            IdleStep::Continue => continue,
            IdleStep::Yield => return Ok(()),
            IdleStep::Done => {}
        }
        if is_stalled(host, active_finished) {
            if host.s_await_host_interrupt()? {
                continue;
            }
            return Err(Error::UnsupportedOperation(
                "deadlock: no runnable fibers remain",
            ));
        }
        return Ok(());
    }
}

enum IdleStep {
    Continue,
    Yield,
    Done,
}

fn step_idle_scheduler<H: SchedulerHost>(
    host: &mut H,
    active_finished: bool,
) -> Result<IdleStep, Error> {
    if host.s_yield_on_idle_active() && !host.s_test_clock_mode() {
        host.s_sync_live_clock();
        if fire_due_timers(host)? || host.s_try_poll_host_tasks_nonblocking()? {
            return Ok(IdleStep::Continue);
        }
        if host.s_has_pending_foreign_work()
            || host.s_has_pending_host_tasks()
            || !host.s_timers_mut().is_empty()
        {
            host.s_set_idle_yield(active_finished);
            return Ok(IdleStep::Yield);
        }
    }
    if host.s_test_clock_mode() {
        if advance_test_clock_step(host)? {
            return Ok(IdleStep::Continue);
        }
    } else if host.s_has_pending_host_tasks() {
        if host.s_wait_host_tasks_or_timer()? {
            return Ok(IdleStep::Continue);
        }
    } else if host.s_has_pending_foreign_work() && !host.s_timers_mut().is_empty() {
        if host.s_poll_bridge_with_timer_budget()? {
            return Ok(IdleStep::Continue);
        }
    } else if fire_next_timer(host)? {
        return Ok(IdleStep::Continue);
    }
    if host.s_has_pending_foreign_work() {
        host.s_poll_bridge_once()?;
        return Ok(IdleStep::Continue);
    }
    Ok(IdleStep::Done)
}

fn is_stalled<H: SchedulerHost>(host: &H, active_finished: bool) -> bool {
    active_finished
        || host
            .s_fiber_table()
            .get(&host.s_active_fiber())
            .is_some_and(|r| r.parked.is_some())
}

fn prevent_scheduler_yield_active<H: SchedulerHost>(host: &H) -> bool {
    host.s_fiber_refs()
        .get("flick/Scheduler/PreventYield")
        .and_then(KernelValue::as_bool)
        == Some(true)
}

fn active_max_ops_before_yield<H: SchedulerHost>(host: &H) -> u32 {
    match host
        .s_fiber_refs()
        .get("flick/Scheduler/MaxOpsBeforeYield")
        .and_then(KernelValue::as_int)
    {
        Some(n) if n > 0 => u32::try_from(n).unwrap_or(FIBER_QUANTUM),
        _ => FIBER_QUANTUM,
    }
}

/// Accounts for one executed step, checking unmasked interrupts and yielding
/// when the active fiber's quantum expires.
pub fn maybe_quantum_preempt<H: SchedulerHost>(host: &mut H) -> Result<(), Error> {
    if host.s_is_sync_task_active() {
        return Ok(());
    }
    if host.s_interrupt_requested().is_some()
        && !host.s_has_modify_or_global_frame()
        && host.s_check_active_interrupt()?
    {
        return Ok(());
    }
    let remaining = *host.s_quantum_mut();
    if remaining > 0 {
        *host.s_quantum_mut() = remaining - 1;
        return Ok(());
    }
    let quantum = active_max_ops_before_yield(host);
    *host.s_quantum_mut() = quantum;
    let active = host.s_active_fiber();
    if let Some(rec) = host.s_fiber_table_mut().get_mut(&active)
        && let Some(turn) = &mut rec.first_turn
    {
        turn.steps_left = turn.steps_left.saturating_sub(quantum);
        if turn.steps_left == 0 {
            host.s_end_first_turn()?;
        }
    }
    if host.s_has_modify_or_global_frame() {
        return Ok(());
    }
    if host.s_check_active_interrupt()? || host.s_deliver_host_interrupt()? {
        return Ok(());
    }
    if prevent_scheduler_yield_active(host) {
        return Ok(());
    }
    if host.s_has_pending_host_tasks() {
        let _ = host.s_try_poll_host_tasks_nonblocking()?;
    }
    if !host.s_test_clock_mode() && !host.s_timers_mut().is_empty() {
        if host.s_uses_live_clock() {
            host.s_sync_live_clock();
        } else {
            let now = host.s_virtual_now_ns_mut();
            *now = now.saturating_add(QUANTUM_VIRTUAL_NS);
        }
        fire_due_timers(host)?;
        if host.s_check_active_interrupt()? {
            return Ok(());
        }
    }
    if !host.s_run_queue_mut().is_empty() {
        let fid = host.s_active_fiber();
        host.s_run_queue_mut().push_back(fid);
        schedule_next(host, false)?;
    }
    Ok(())
}

/// Inserts a timer scheduled at `now + delay_ns` and returns its timer ID.
pub fn register_timer<H: SchedulerHost>(
    host: &mut H,
    delay_ns: u64,
    action: TimerAction<H::Binding>,
) -> usize {
    let next = host.s_next_timer_mut();
    let id = *next;
    *next = id.checked_add(1).expect("timer id overflow");
    let now_ns = host.s_sync_live_clock();
    let deadline_ns = now_ns.saturating_add(delay_ns);
    host.s_timers_mut().insert(
        (deadline_ns, id),
        TimerEntry {
            id,
            deadline_ns,
            action,
        },
    );
    id
}

/// Cancels an active timer by ID if still queued.
pub fn cancel_timer<H: SchedulerHost>(host: &mut H, timer_id: usize) {
    let key = host
        .s_timers_mut()
        .iter()
        .find(|(_, entry)| entry.id == timer_id)
        .map(|(&k, _)| k);
    if let Some(k) = key {
        host.s_timers_mut().remove(&k);
    }
}

/// Fires all timers whose deadlines have reached `virtual_now_ns`.
pub fn fire_due_timers<H: SchedulerHost>(host: &mut H) -> Result<bool, Error> {
    let mut fired = false;
    loop {
        let now = host.s_virtual_now_ns();
        let due = host
            .s_timers_mut()
            .first_key_value()
            .is_some_and(|(&(deadline, _), _)| deadline <= now);
        if !due {
            break;
        }
        let (_, entry) = host.s_timers_mut().pop_first().expect("first timer");
        dispatch_timer(host, &entry)?;
        fired = true;
    }
    Ok(fired)
}

fn fire_next_timer<H: SchedulerHost>(host: &mut H) -> Result<bool, Error> {
    if host.s_uses_live_clock() {
        return host.s_wait_and_fire_live_timer();
    }
    let Some((_, entry)) = host.s_timers_mut().pop_first() else {
        return Ok(false);
    };
    let now = host.s_virtual_now_ns_mut();
    if entry.deadline_ns > *now {
        *now = entry.deadline_ns;
    }
    dispatch_timer(host, &entry)?;
    fire_due_timers(host)?;
    Ok(true)
}

fn dispatch_timer<H: SchedulerHost>(
    host: &mut H,
    entry: &TimerEntry<H::Binding>,
) -> Result<(), Error> {
    match entry.action {
        TimerAction::WakeSleep { fiber, binding } => {
            let matches = host.s_fiber_table().get(&fiber).is_some_and(|r| {
                matches!(r.parked, Some(ParkReason::Sleep { timer_id }) if timer_id == entry.id)
            });
            if matches {
                host.s_wake_fiber_with_value(fiber, binding, H::Val::unit())?;
            }
        }
        TimerAction::FireTimeout { coord_id } => {
            host.s_on_timeout_timer(coord_id)?;
        }
    }
    Ok(())
}

fn advance_test_clock_step<H: SchedulerHost>(host: &mut H) -> Result<bool, Error> {
    let Some(target_ns) = host
        .s_test_clock_waiter_mut()
        .as_ref()
        .map(|adv| adv.target_ns)
    else {
        return Ok(false);
    };
    if let Some((&(deadline, _), _)) = host.s_timers_mut().first_key_value()
        && deadline <= target_ns
    {
        let now = host.s_virtual_now_ns_mut();
        if deadline > *now {
            *now = deadline;
        }
        fire_due_timers(host)?;
        return Ok(!host.s_run_queue_mut().is_empty());
    }
    let adv = host.s_test_clock_waiter_mut().take().expect("clock waiter");
    let now = host.s_virtual_now_ns_mut();
    if target_ns > *now {
        *now = target_ns;
    }
    host.s_wake_fiber_with_value(adv.caller_fiber, adv.binding, H::Val::unit())?;
    Ok(!host.s_run_queue_mut().is_empty())
}
