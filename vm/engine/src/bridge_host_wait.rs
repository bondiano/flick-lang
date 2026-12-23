//! Cooperative `HostWait` / `HostWaitReady` parking and `HostWakeHub` wakeup
//! polling for the Engine register machine.

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::time::{Duration, Instant};

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::Error;
use flick_vm_core::Value;
use flick_vm_core::flat::FlatVal;
#[cfg(feature = "vm-plugins")]
use flick_vm_core::plugins_abi::PluginPollOutcome;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_core::sandbox::{LimitKind, WallDeadline};
use flick_vm_kernel::PendingHostTask;
#[cfg(feature = "vm-plugins")]
use flick_vm_kernel::PendingPluginWait;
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
                        plugin_wait: None,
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
            #[cfg_attr(not(feature = "vm-plugins"), allow(unused_mut))]
            let Some(mut pending) = self.pending_host_tasks.remove(&task_id) else {
                continue;
            };
            let still_parked = self.fiber_table.get(&pending.fiber).is_some_and(
                |rec| matches!(rec.parked, Some(ParkReason::HostTask { id }) if id == task_id),
            );
            #[cfg(feature = "vm-plugins")]
            if let Some(pw) = pending.plugin_wait.take() {
                if let Some(cf) = pending.catch_fn.take() {
                    self.heap.drop_val(cf)?;
                }
                if self.poll_pending_plugin_task(
                    task_id,
                    pending.fiber,
                    pending.binding,
                    pw,
                    still_parked,
                )? {
                    woke = true;
                }
                continue;
            }
            if let Some(cf) = pending.catch_fn {
                self.heap.drop_val(cf)?;
            }
            if still_parked {
                self.wake_fiber_with_value(pending.fiber, pending.binding, FlatVal::UNIT)?;
                woke = true;
            }
        }
        Ok(woke)
    }

    #[cfg(feature = "vm-plugins")]
    fn poll_pending_plugin_task(
        &mut self,
        task_id: u64,
        fiber: usize,
        binding: usize,
        pw: PendingPluginWait,
        still_parked: bool,
    ) -> Result<bool, Error> {
        let Some(plugins) = self.plugins.clone() else {
            return Err(Error::Plugin(format!("`{}` is not linked", pw.plugin)));
        };
        if !still_parked {
            plugins.cancel_task(&pw.plugin, task_id);
            return Ok(false);
        }
        let now_ns = self.sync_live_clock();
        self.host_services.sync_plugin_clock(self.host_mode, now_ns);
        match plugins.poll_task(&pw.plugin, &pw.name, task_id)? {
            PluginPollOutcome::Ready(result) => {
                let host = plugins.buffers(&pw.plugin, &pw.name, false)?;
                let val = self.heap.from_plugin_value(result, &host)?;
                self.wake_fiber_with_value(fiber, binding, val)?;
                Ok(true)
            }
            PluginPollOutcome::Pending(new_task_id) => {
                if let Some(rec) = self.fiber_table.get_mut(&fiber) {
                    rec.parked = Some(ParkReason::HostTask { id: new_task_id });
                }
                self.pending_host_tasks.insert(
                    new_task_id,
                    PendingHostTask {
                        fiber,
                        binding,
                        catch_fn: None,
                        plugin_wait: Some(pw),
                    },
                );
                Ok(false)
            }
        }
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
        let next_timer_dl = self.timers.first_key_value().map(|(&(dl, _), _)| dl);
        let next_hub_dl = self.host_services.wake_hub().earliest_deadline_ns();
        if let Some(hub_dl) = next_hub_dl
            && next_timer_dl.is_none_or(|timer_dl| hub_dl <= timer_dl)
        {
            if hub_dl > self.virtual_now_ns {
                self.virtual_now_ns = hub_dl;
            }
            let woke_host = self.poll_host_tasks_nonblocking()?;
            let woke_timers = kernel_scheduler::fire_due_timers(self)?;
            return Ok(woke_host || woke_timers);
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
