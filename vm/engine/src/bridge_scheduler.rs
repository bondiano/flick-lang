//! Engine adapters for `flick-vm-kernel` cooperative scheduler, timers,
//! `TestClock` stepping, child completion, and root defect combining.

use std::collections::VecDeque;
use std::sync::atomic::Ordering;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::{
    thread,
    time::{Duration, Instant},
};

use flick_vm_core::Error;
use flick_vm_core::flat::{FlatCause, FlatHeap, FlatId, FlatVal};
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_core::sandbox::{LimitKind, WallDeadline};
use flick_vm_kernel::OwnerEvidence;
use flick_vm_kernel::fibers_wake::end_first_turn;
use flick_vm_kernel::scheduler::{self as kernel_scheduler, SchedulerHost};
use flick_vm_kernel::scheduler_fibers;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_stdlib::DEFAULT_VIRTUAL_NOW_NS;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use flick_vm_stdlib::HostMode;

use super::machine::{
    ColdEnd, End, FiberContext, FiberOutcome, FiberRecord, Machine, OwnerState, TestClockAdvance,
    TimerAction, TimerEntry,
};

/// Max OS sleep slice while waiting on a live host timer.
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
const LIVE_TIMER_POLL_SLICE_NS: u64 = 1_000_000;

impl SchedulerHost for Machine<'_, '_> {
    type Id = FlatId;
    type Val = FlatVal;
    type Cause = FlatCause;
    type Heap = FlatHeap;
    type Binding = usize;
    type FiberCtx = FiberContext;

    fn s_execution(&self) -> usize {
        self.execution
    }

    fn s_active_fiber(&self) -> usize {
        self.active_fiber
    }

    fn s_set_active_fiber(&mut self, fid: usize) {
        self.active_fiber = fid;
    }

    fn s_quantum_mut(&mut self) -> &mut u32 {
        &mut self.quantum
    }

    fn s_virtual_now_ns(&self) -> u64 {
        self.virtual_now_ns
    }

    fn s_virtual_now_ns_mut(&mut self) -> &mut u64 {
        &mut self.virtual_now_ns
    }

    fn s_next_timer_mut(&mut self) -> &mut usize {
        &mut self.next_timer
    }

    fn s_timers_mut(&mut self) -> &mut flick_vm_core::KeyedSlab<(u64, usize), TimerEntry> {
        &mut self.timers
    }

    fn s_run_queue_mut(&mut self) -> &mut VecDeque<usize> {
        &mut self.run_queue
    }

    fn s_parked_fibers_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberContext> {
        &mut self.parked_fibers
    }

    fn s_fiber_table(&self) -> &flick_vm_core::IdMap<FiberRecord> {
        &self.fiber_table
    }

    fn s_fiber_table_mut(&mut self) -> &mut flick_vm_core::IdMap<FiberRecord> {
        &mut self.fiber_table
    }

    fn s_owners_mut(&mut self) -> &mut [OwnerState] {
        &mut self.owners
    }

    fn s_root_defects_mut(&mut self) -> &mut Vec<FlatCause> {
        &mut self.root_defects
    }

    fn s_test_clock_waiter_mut(&mut self) -> &mut Option<TestClockAdvance> {
        &mut self.test_clock_waiter
    }

    fn s_fiber_refs(&self) -> &flick_vm_core::StringMap<FlatVal> {
        &self.fiber_refs
    }

    fn s_heap(&self) -> &FlatHeap {
        self.heap
    }

    fn s_heap_mut(&mut self) -> &mut FlatHeap {
        self.heap
    }

    fn s_heap_and_fuel_mut(&mut self) -> (&mut FlatHeap, &mut u64) {
        (self.heap, &mut self.fuel)
    }

    fn s_owner_evidence(&self, owner: usize) -> OwnerEvidence {
        self.owner_evidence(owner)
    }

    fn s_is_sync_task_active(&self) -> bool {
        false
    }

    fn s_interrupt_requested(&self) -> Option<u64> {
        self.attn.interrupt_requested()
    }

    fn s_has_modify_or_global_frame(&self) -> bool {
        self.has_modify_or_global_frame()
    }

    fn s_check_active_interrupt(&mut self) -> Result<bool, Error> {
        self.check_active_interrupt()
    }

    fn s_end_first_turn(&mut self) -> Result<(), Error> {
        end_first_turn(self, self.active_fiber)
    }

    fn s_deliver_host_interrupt(&mut self) -> Result<bool, Error> {
        self.deliver_host_interrupt()
    }

    fn s_await_host_interrupt(&mut self) -> Result<bool, Error> {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.await_host_interrupt()
        }
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        {
            Ok(false)
        }
    }

    fn s_sync_live_clock(&mut self) -> u64 {
        self.sync_live_clock()
    }

    fn s_uses_live_clock(&self) -> bool {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.uses_live_clock()
        }
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        {
            false
        }
    }

    fn s_wait_and_fire_live_timer(&mut self) -> Result<bool, Error> {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.wait_and_fire_live_timer()
        }
        #[cfg(not(all(feature = "native-host", not(target_arch = "wasm32"))))]
        {
            Ok(false)
        }
    }

    fn s_yield_on_idle_active(&self) -> bool {
        self.yield_on_idle
    }

    fn s_test_clock_mode(&self) -> bool {
        self.test_clock_mode
    }

    fn s_has_pending_foreign_work(&self) -> bool {
        false
    }

    fn s_has_pending_host_tasks(&self) -> bool {
        !self.pending_host_tasks.is_empty()
    }

    fn s_try_poll_host_tasks_nonblocking(&mut self) -> Result<bool, Error> {
        self.poll_host_tasks_nonblocking()
    }

    fn s_wait_host_tasks_or_timer(&mut self) -> Result<bool, Error> {
        self.wait_host_tasks_or_timer()
    }

    fn s_try_poll_bridge_nonblocking(&mut self) -> Result<bool, Error> {
        Ok(false)
    }

    fn s_poll_bridge_with_timer_budget(&mut self) -> Result<bool, Error> {
        Ok(false)
    }

    fn s_poll_bridge_once(&mut self) -> Result<(), Error> {
        Ok(())
    }

    fn s_set_idle_yield(&mut self, active_finished: bool) {
        self.attn.set_idle_yield(Some(active_finished));
    }

    fn s_swap_and_drain_parked(&mut self, mut next_ctx: FiberContext) -> Result<(), Error> {
        self.swap_fiber_context(&mut next_ctx);
        let mut roots = Vec::new();
        self.drain_fiber_ctx_roots(next_ctx, &mut roots);
        self.heap.drop_values(roots)
    }

    fn s_switch_to_fiber(&mut self, next_id: usize) {
        self.switch_to_fiber(next_id);
    }

    fn s_wake_fiber_with_value(
        &mut self,
        fib: usize,
        dst: usize,
        val: FlatVal,
    ) -> Result<(), Error> {
        self.wake_fiber_with_value(fib, dst, val)
    }

    fn s_wake_fiber_with_failure(&mut self, fib: usize, cause: FlatCause) -> Result<(), Error> {
        self.wake_fiber_with_failure(fib, cause)
    }

    fn s_wake_owner_closer(&mut self, owner: usize) {
        self.wake_owner_closer(owner);
    }

    fn s_on_timeout_timer(&mut self, coord_id: usize) -> Result<(), Error> {
        self.on_timeout_timer(coord_id)
    }

    fn s_on_group_child_done(
        &mut self,
        group_id: usize,
        entry_key: usize,
        fid: usize,
    ) -> Result<(), Error> {
        self.on_group_child_done(group_id, entry_key, fid)
    }

    fn s_on_coord_child_done(
        &mut self,
        coord_id: usize,
        idx: usize,
        fid: usize,
    ) -> Result<(), Error> {
        self.on_coord_child_done(coord_id, idx, fid)
    }

    fn s_on_pending_host_cb(&mut self, _fid: usize) -> Result<(), Error> {
        Ok(())
    }

    fn s_debug_fiber_ended(&mut self, fid: usize) {
        if let Some(run) = self.attn.debug_mut() {
            run.fiber_ended(fid);
        }
    }

    fn s_spawn_supervisor_fiber(
        &mut self,
        owner: usize,
        evidence: OwnerEvidence,
        callback: FlatVal,
        cause_val: FlatVal,
        services: Vec<FlatVal>,
    ) -> Result<usize, Error> {
        self.spawn_applied_fiber(owner, Some(evidence), callback, cause_val, services, 1)
    }
}

impl Machine<'_, '_> {
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(super) fn uses_live_clock(&self) -> bool {
        self.host_mode == HostMode::LiveOs && !self.test_clock_mode
    }

    pub(super) fn sync_live_clock(&mut self) -> u64 {
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        if self.uses_live_clock() {
            let elapsed_ns = u64::try_from(self.host_services.monotonic_start.elapsed().as_nanos())
                .unwrap_or(u64::MAX);
            let live_ns = DEFAULT_VIRTUAL_NOW_NS.saturating_add(elapsed_ns);
            if live_ns > self.virtual_now_ns {
                self.virtual_now_ns = live_ns;
            }
        }
        self.virtual_now_ns
    }

    pub(super) fn schedule_next(&mut self, active_finished: bool) -> Result<(), Error> {
        kernel_scheduler::schedule_next(self, active_finished)
    }

    pub(super) fn maybe_quantum_preempt(&mut self) -> Result<(), Error> {
        if self.quantum <= 1
            && self.heap.has_pending_drops()
            && let Some(budget) = self.heap.drop_budget()
            && budget > 0
        {
            self.heap.drain_drops(budget)?;
        }
        kernel_scheduler::maybe_quantum_preempt(self)
    }

    fn has_modify_or_global_frame(&self) -> bool {
        self.frames.iter().any(|frame| {
            matches!(frame.end, End::Global { .. })
                || matches!(&frame.end, End::Cold(c) if matches!(c.as_ref(), ColdEnd::Modify { .. }))
        })
    }

    /// Delivers a pending host interruption right after a host service returns
    /// (outside `Modify`/`Global` frames), so short post-call code cannot run
    /// to completion before the next fiber quantum check.
    pub(super) fn deliver_host_interrupt_after_host_call(&mut self) -> Result<(), Error> {
        if !self
            .host_interrupt
            .as_ref()
            .is_some_and(|flag| flag.load(Ordering::Acquire))
            || self.has_modify_or_global_frame()
        {
            return Ok(());
        }
        if self.deliver_host_interrupt()? && self.active_fiber != 1 && !self.run_queue.is_empty() {
            self.quantum = 0;
        }
        Ok(())
    }

    /// Interrupts the main fiber when the embedder raised the host interruption flag.
    pub(super) fn deliver_host_interrupt(&mut self) -> Result<bool, Error> {
        if !self
            .host_interrupt
            .as_ref()
            .is_some_and(|flag| flag.swap(false, Ordering::AcqRel))
        {
            return Ok(false);
        }
        self.request_interrupt(1, 0)?;
        self.check_active_interrupt()?;
        Ok(true)
    }

    /// With nothing left to run, a program its embedder can still interrupt waits.
    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    fn await_host_interrupt(&mut self) -> Result<bool, Error> {
        if self.host_interrupt.is_none() {
            return Ok(false);
        }
        while !self.deliver_host_interrupt()? {
            thread::sleep(Duration::from_millis(10));
        }
        Ok(true)
    }

    pub(super) fn register_timer(&mut self, delay_ns: u64, action: TimerAction) -> usize {
        kernel_scheduler::register_timer(self, delay_ns, action)
    }

    pub(super) fn cancel_timer(&mut self, timer_id: usize) {
        kernel_scheduler::cancel_timer(self, timer_id);
    }

    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    fn wait_and_fire_live_timer(&mut self) -> Result<bool, Error> {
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
            let Some((&(deadline_ns, _), _)) = self.timers.first_key_value() else {
                return Ok(false);
            };
            let now_ns = self.sync_live_clock();
            if now_ns >= deadline_ns {
                return kernel_scheduler::fire_due_timers(self);
            }
            let remaining_ns = deadline_ns - now_ns;
            let sleep_ns = remaining_ns.min(LIVE_TIMER_POLL_SLICE_NS);
            thread::sleep(Duration::from_nanos(sleep_ns));
        }
    }

    pub(super) fn combine_root_defects(
        &mut self,
        base: Option<FlatCause>,
    ) -> Result<Option<FlatCause>, Error> {
        scheduler_fibers::combine_root_defects(self, base)
    }

    pub(super) fn complete_child_fiber(&mut self, outcome: FiberOutcome) -> Result<(), Error> {
        scheduler_fibers::complete_child_fiber(self, outcome)
    }

    pub(super) fn fiber_outcome_to_exit(&mut self, fid: usize) -> Result<FlatVal, Error> {
        scheduler_fibers::fiber_outcome_to_exit(self, fid)
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    use flick_core::ir::Lit;
    use flick_core::ir::memory::{
        Block, Exit, Function, Global, HostServiceIntrinsic, Instruction, Intrinsic, Name,
        Operation, Program,
    };
    use flick_core::opt::perceus;
    use flick_vm_core::{Heap, ProgramOutcome, StoredReason, Value};
    use flick_vm_stdlib::with_host_interrupt;

    use crate::{execute_main_program_outcome, execute_program_outcome};

    fn let_op(binding: u32, value: Operation) -> Instruction {
        Instruction::Let { binding, value }
    }

    #[test]
    fn host_interrupt_delivered_after_host_service_within_quantum() {
        let entry = Name::new("HostInterrupt", "main");
        let main_body = perceus::insert(&Function {
            params: vec![0, 1],
            body: Block {
                instructions: vec![
                    let_op(2, Operation::Literal(Lit::Unit)),
                    let_op(
                        3,
                        Operation::Intrinsic {
                            kind: Intrinsic::HostService(HostServiceIntrinsic::SqliteOpen),
                            args: vec![2],
                        },
                    ),
                    let_op(4, Operation::Literal(Lit::String("after".into()))),
                    let_op(
                        5,
                        Operation::Intrinsic {
                            kind: Intrinsic::PrintLine,
                            args: vec![4],
                        },
                    ),
                    let_op(6, Operation::Literal(Lit::Int(42))),
                ],
                exit: Exit::Return(6),
            },
        })
        .expect("valid main body");
        let main_global = perceus::insert(&Function {
            params: vec![],
            body: Block {
                instructions: vec![let_op(
                    0,
                    Operation::Closure {
                        code: 0,
                        captures: vec![],
                    },
                )],
                exit: Exit::Return(0),
            },
        })
        .expect("valid main global");
        let program = Program {
            functions: BTreeMap::from([(0, main_body), (1, main_global)]),
            globals: vec![Global {
                name: entry.clone(),
                initializer: 1,
            }],
            ..Program::default()
        };

        let flag = Arc::new(AtomicBool::new(true));
        let mut heap = Heap::new();
        let report = with_host_interrupt(Arc::clone(&flag), || {
            execute_main_program_outcome(&mut heap, &program, &entry, u64::MAX)
        })
        .expect("prepare");
        assert_eq!(report.stdout, "", "instructions after HostService ran");
        match report.outcome {
            ProgramOutcome::Failed(cause) => {
                let reasons = heap.cause_data(&cause).expect("cause data");
                assert!(
                    matches!(reasons, [StoredReason::Interrupt { fiber_id: Some(0) }]),
                    "expected host interrupt reason, got {reasons:?}"
                );
                heap.drop_cause(cause).expect("drop interrupt cause");
            }
            other => panic!("expected host interruption failure, got {other:?}"),
        }
        assert!(
            !flag.load(Ordering::Acquire),
            "host interrupt flag should be consumed once delivered"
        );
        heap.finish().expect("no leak after host interrupt unwind");
    }

    #[test]
    fn host_interrupt_deferred_while_initializing_global() {
        let entry = Name::new("HostInterruptGlobal", "val");
        let init_fn = perceus::insert(&Function {
            params: vec![],
            body: Block {
                instructions: vec![
                    let_op(0, Operation::Literal(Lit::Unit)),
                    let_op(
                        1,
                        Operation::Intrinsic {
                            kind: Intrinsic::HostService(HostServiceIntrinsic::SqliteOpen),
                            args: vec![0],
                        },
                    ),
                    let_op(2, Operation::Literal(Lit::Int(7))),
                ],
                exit: Exit::Return(2),
            },
        })
        .expect("valid global initializer");
        let program = Program {
            functions: BTreeMap::from([(0, init_fn)]),
            globals: vec![Global {
                name: entry.clone(),
                initializer: 0,
            }],
            ..Program::default()
        };

        let flag = Arc::new(AtomicBool::new(true));
        let mut heap = Heap::new();
        let report = with_host_interrupt(Arc::clone(&flag), || {
            execute_program_outcome(&mut heap, &program, &entry, vec![], u64::MAX)
        })
        .expect("prepare");
        match report.outcome {
            ProgramOutcome::Returned(Value::Int(7)) => {}
            other => panic!("expected global initializer to complete, got {other:?}"),
        }
        assert!(
            flag.load(Ordering::Acquire),
            "host interrupt flag should remain pending while inside a Global frame"
        );
        heap.finish().expect("no leak");
    }
}
