//! Cooperative `HostWait` / `HostWaitReady` parking and `HostWakeHub` wakeup
//! polling for the Engine register machine.

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::time::{Duration, Instant};

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::Error;
use flick_vm_core::Value;
use flick_vm_core::flat::FlatVal;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_core::sandbox::{LimitKind, WallDeadline};
use flick_vm_kernel::PendingHostTask;
use flick_vm_kernel::scheduler as kernel_scheduler;
use flick_vm_stdlib::HostWaitAction;

use super::machine::{Machine, ParkReason, TimerAction};

impl Machine<'_, '_> {
    #[cold]
    #[inline(never)]
    pub(super) fn exec_host_wait(
        &mut self,
        dst: usize,
        op: HostServiceIntrinsic,
        args: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(args)?;
        let now_ns = self.sync_live_clock();
        let mut action = HostWaitAction::Ready;
        let eval_res = self.eval_cold_args_to_val(
            |cold, cold_args, hooks| {
                action = hooks.host_services().map_or(HostWaitAction::Ready, |svc| {
                    svc.prepare_host_wait(op, cold, &cold_args[0], now_ns)
                });
                Ok(Value::Unit)
            },
            false,
            false,
            false,
            true,
        );
        self.release_operands()?;
        eval_res?;
        match action {
            HostWaitAction::Ready => {
                self.store_reg(dst, FlatVal::UNIT)?;
            }
            HostWaitAction::Park(task_id) => {
                self.pending_host_tasks.insert(
                    task_id,
                    PendingHostTask {
                        fiber: self.active_fiber,
                        binding: dst,
                        catch_fn: None,
                    },
                );
                self.park_current(ParkReason::HostTask { id: task_id })?;
            }
        }
        self.deliver_host_interrupt_after_host_call()
    }

    pub(super) fn poll_host_tasks_nonblocking(&mut self) -> Result<bool, Error> {
        if self.pending_host_tasks.is_empty() {
            return Ok(false);
        }
        let now_ns = self.sync_live_clock();
        let ready = self.host_services.wake_hub().drain_ready(now_ns);
        let mut woke = false;
        for task_id in ready {
            let Some(pending) = self.pending_host_tasks.remove(&task_id) else {
                continue;
            };
            if let Some(cf) = pending.catch_fn {
                self.heap.drop_val(cf)?;
            }
            let still_parked = self.fiber_table.get(&pending.fiber).is_some_and(
                |rec| matches!(rec.parked, Some(ParkReason::HostTask { id }) if id == task_id),
            );
            if still_parked {
                self.wake_fiber_with_value(pending.fiber, pending.binding, FlatVal::UNIT)?;
                woke = true;
            }
        }
        Ok(woke)
    }

    pub(super) fn wait_host_tasks_or_timer(&mut self) -> Result<bool, Error> {
        if self.poll_host_tasks_nonblocking()? {
            return Ok(true);
        }
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        if self.uses_live_clock() {
            const HOST_WAIT_POLL_SLICE_NS: u64 = 5_000_000;
            loop {
                if self.test_wall_deadline.is_some_and(|d| Instant::now() >= d) {
                    self.test_wall_deadline = None;
                    self.interrupt_active_fiber()?;
                    return Ok(!self.run_queue.is_empty());
                }
                if self.deliver_host_interrupt()? {
                    return Ok(!self.run_queue.is_empty());
                }
                if self.sandbox.abort.is_none()
                    && self
                        .sandbox
                        .wall_deadline
                        .as_ref()
                        .is_some_and(WallDeadline::is_expired)
                {
                    return Err(Error::LimitExceeded(LimitKind::WallTime));
                }
                if self.poll_host_tasks_nonblocking()? {
                    return Ok(true);
                }
                let now_ns = self.sync_live_clock();
                if kernel_scheduler::fire_due_timers(self)? {
                    return Ok(true);
                }
                if self.pending_host_tasks.is_empty() {
                    return Ok(false);
                }
                let mut wait_ns = HOST_WAIT_POLL_SLICE_NS;
                if let Some((&(deadline_ns, _), _)) = self.timers.first_key_value() {
                    wait_ns = wait_ns.min(deadline_ns.saturating_sub(now_ns));
                }
                if let Some(hub_dl) = self.host_services.wake_hub().earliest_deadline_ns() {
                    wait_ns = wait_ns.min(hub_dl.saturating_sub(now_ns));
                }
                self.host_services
                    .wake_hub()
                    .wait_timeout(Duration::from_nanos(wait_ns.max(100_000)));
            }
        }
        if let Some((_, entry)) = self.timers.pop_first() {
            if entry.deadline_ns > self.virtual_now_ns {
                self.virtual_now_ns = entry.deadline_ns;
            }
            if let TimerAction::WakeSleep { fiber, binding } = entry.action {
                let matches = self.fiber_table.get(&fiber).is_some_and(|r| {
                    matches!(r.parked, Some(ParkReason::Sleep { timer_id }) if timer_id == entry.id)
                });
                if matches {
                    self.wake_fiber_with_value(fiber, binding, FlatVal::UNIT)?;
                }
            } else if let TimerAction::FireTimeout { coord_id } = entry.action {
                self.on_timeout_timer(coord_id)?;
            }
            kernel_scheduler::fire_due_timers(self)?;
            return Ok(true);
        }
        Ok(false)
    }
}
