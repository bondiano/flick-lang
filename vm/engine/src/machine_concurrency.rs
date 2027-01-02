//! `AsyncIntrinsic` dispatch: fibers, masks, sleep, yield, deferreds,
//! cached tasks, test clock, and seeded random for the Engine.

use flick_core::ir::memory::AsyncIntrinsic;
use flick_vm_stdlib::runtime::coop as std_coop;

use flick_vm_core::flat::{FlatVal, TAG_TUPLE};
use flick_vm_core::{Data, DefectSpec, Error};
use flick_vm_kernel::FirstTurn;
use flick_vm_kernel::kernel_heap::KernelHeap;
use flick_vm_kernel::kernel_heap_rt::KernelRuntimeHeap;
use flick_vm_kernel::signals::ended_wait;
use flick_vm_stdlib::primitives;

use super::flat_cold_boundary::flat_eval_cold;
use super::machine::{
    AllMode, CachedCellState, CachedEntry, ColdEnd, End, FiberOutcome, FiberWaitKind, FiberWaiter,
    Machine, ParkReason, SupervisorHook, TimerAction,
};

impl Machine<'_, '_> {
    pub(super) fn exec_async_op(
        &mut self,
        dst: usize,
        op: AsyncIntrinsic,
        args: &[usize],
    ) -> Result<(), Error> {
        self.stage_slots(args)?;
        match op {
            AsyncIntrinsic::FiberSpawn
            | AsyncIntrinsic::FiberJoin
            | AsyncIntrinsic::FiberAwait
            | AsyncIntrinsic::FiberInterrupt
            | AsyncIntrinsic::FiberInterruptAs
            | AsyncIntrinsic::FiberJoinAll
            | AsyncIntrinsic::FiberAwaitAll
            | AsyncIntrinsic::FiberInterruptAll
            | AsyncIntrinsic::FiberInterruptAllAs => self.fiber_intrinsic(op, dst),
            AsyncIntrinsic::EffectFiberId
            | AsyncIntrinsic::EffectYieldNow
            | AsyncIntrinsic::EffectYieldNowWith
            | AsyncIntrinsic::EffectSleep
            | AsyncIntrinsic::EffectNever
            | AsyncIntrinsic::EffectInterrupt
            | AsyncIntrinsic::EffectInterruptible
            | AsyncIntrinsic::EffectUninterruptibleMask
            | AsyncIntrinsic::EffectInterruptibleMask
            | AsyncIntrinsic::EffectEnsuring
            | AsyncIntrinsic::EffectOnExitPrimitive
            | AsyncIntrinsic::EffectCatchCause
            | AsyncIntrinsic::EffectOrDie
            | AsyncIntrinsic::EffectTimed
            | AsyncIntrinsic::EffectCached
            | AsyncIntrinsic::EffectCachedWithTtl
            | AsyncIntrinsic::EffectCachedInvalidateWithTtl => self.effect_async_intrinsic(op, dst),
            AsyncIntrinsic::Parallel
            | AsyncIntrinsic::ParallelAll
            | AsyncIntrinsic::ParallelResults
            | AsyncIntrinsic::ParallelExits
            | AsyncIntrinsic::EffectAll
            | AsyncIntrinsic::RaceSuccess
            | AsyncIntrinsic::RaceFirst
            | AsyncIntrinsic::RaceAll
            | AsyncIntrinsic::RaceAllFirst
            | AsyncIntrinsic::Timeout
            | AsyncIntrinsic::TimeoutOption
            | AsyncIntrinsic::TimeoutOrElse => self.parallel_race_intrinsic(op, dst),
            AsyncIntrinsic::DeferredMake
            | AsyncIntrinsic::DeferredAwait
            | AsyncIntrinsic::DeferredDone
            | AsyncIntrinsic::DeferredCompleteWith
            | AsyncIntrinsic::DeferredIsDone
            | AsyncIntrinsic::DeferredPoll
            | AsyncIntrinsic::DeferredInterruptWith => self.deferred_intrinsic(op, dst),
            AsyncIntrinsic::FiberGroupMake
            | AsyncIntrinsic::FiberGroupRun
            | AsyncIntrinsic::FiberGroupAdd
            | AsyncIntrinsic::FiberGroupGet
            | AsyncIntrinsic::FiberGroupHas
            | AsyncIntrinsic::FiberGroupRemove
            | AsyncIntrinsic::FiberGroupClear
            | AsyncIntrinsic::FiberGroupSize
            | AsyncIntrinsic::FiberGroupJoin
            | AsyncIntrinsic::FiberGroupAwaitEmpty => self.fiber_group_intrinsic(op, dst),
            AsyncIntrinsic::FailureInspect => {
                let text = flat_eval_cold(self.heap, &self.scratch[..1], |cold, args| {
                    primitives::describe_cause_report(cold, &args[0])
                })?;
                let val = self.heap.alloc_string(text);
                self.finish_primitive(dst, val)
            }
            AsyncIntrinsic::TestClockAdjust => self.exec_test_clock_adjust(dst),
            AsyncIntrinsic::TestClockSetTime => self.exec_test_clock_set_time(dst),
            AsyncIntrinsic::RandomWithSeed => self.exec_random_with_seed(dst),
        }
    }

    fn fiber_intrinsic(&mut self, op: AsyncIntrinsic, dst: usize) -> Result<(), Error> {
        match op {
            AsyncIntrinsic::FiberSpawn => self.exec_fiber_spawn(dst),
            AsyncIntrinsic::FiberJoin => self.exec_fiber_wait(FiberWaitKind::Join(dst)),
            AsyncIntrinsic::FiberAwait => self.exec_fiber_wait(FiberWaitKind::Await(dst)),
            AsyncIntrinsic::FiberInterrupt => self.exec_fiber_interrupt(None, dst),
            AsyncIntrinsic::FiberInterruptAs => {
                let fib = self.scratch.pop().expect("fiber");
                let opt = self.scratch.pop().expect("opt id");
                let by = match flat_eval_cold(self.heap, &[opt], |cold, args| {
                    std_coop::decode_opt_fiber_id(cold, &args[0])
                }) {
                    Ok(by) => by,
                    Err(err) => {
                        self.heap.drop_values(vec![opt, fib])?;
                        return Err(err);
                    }
                };
                self.heap.drop_val(opt)?;
                self.scratch.push(fib);
                self.exec_fiber_interrupt(by, dst)
            }
            AsyncIntrinsic::FiberJoinAll => self.exec_fiber_all(AllMode::JoinAll, dst),
            AsyncIntrinsic::FiberAwaitAll => self.exec_fiber_all(AllMode::AwaitAll, dst),
            AsyncIntrinsic::FiberInterruptAll => self.exec_fiber_interrupt_all(None, dst),
            AsyncIntrinsic::FiberInterruptAllAs => {
                let list = self.scratch.pop().expect("fibers");
                let id_val = self.scratch.pop().expect("id");
                let by = match self.heap.k_decode_fiber_float(&id_val) {
                    Ok(by) => by,
                    Err(err) => {
                        self.heap.drop_values(vec![id_val, list])?;
                        return Err(err);
                    }
                };
                self.heap.drop_val(id_val)?;
                self.scratch.push(list);
                self.exec_fiber_interrupt_all(Some(by), dst)
            }
            _ => unreachable!("non-fiber async intrinsic"),
        }
    }

    fn effect_async_intrinsic(&mut self, op: AsyncIntrinsic, dst: usize) -> Result<(), Error> {
        match op {
            AsyncIntrinsic::EffectFiberId => {
                self.release_operands()?;
                #[expect(clippy::cast_precision_loss, reason = "fiber id fits exact f64")]
                let id = self.active_fiber as f64;
                let fv = self.heap.from_float(id);
                self.store_reg(dst, fv)
            }
            AsyncIntrinsic::EffectYieldNow | AsyncIntrinsic::EffectYieldNowWith => {
                self.release_operands()?;
                if self.check_active_interrupt()? {
                    return Ok(());
                }
                self.store_reg(dst, FlatVal::UNIT)?;
                self.yield_current(None)
            }
            AsyncIntrinsic::EffectSleep => self.exec_effect_sleep(dst),
            AsyncIntrinsic::EffectNever => {
                self.release_operands()?;
                if self.check_active_interrupt()? {
                    return Ok(());
                }
                self.park_current(ParkReason::Never)
            }
            AsyncIntrinsic::EffectInterrupt => {
                self.release_operands()?;
                let cause = self.interrupt_cause(self.active_fiber as u64)?;
                self.attn.set_failure(cause);
                self.failure_elected = true;
                Ok(())
            }
            AsyncIntrinsic::EffectInterruptible => {
                let task = self.scratch.pop().expect("interruptible task");
                let saved = self.mask_depth;
                self.mask_depth = 0;
                self.await_task_reg(
                    task,
                    End::cold(ColdEnd::RestoreMask {
                        saved_mask: saved,
                        check_on_exit: false,
                        next: Box::new(End::Store(dst)),
                    }),
                )
            }
            AsyncIntrinsic::EffectUninterruptibleMask => self.exec_mask_region(true, dst),
            AsyncIntrinsic::EffectInterruptibleMask => self.exec_mask_region(false, dst),
            AsyncIntrinsic::EffectEnsuring => {
                let task = self.scratch.pop().expect("ensuring body");
                let fin = self.scratch.pop().expect("ensuring finalizer");
                self.await_task_reg(
                    task,
                    End::cold(ColdEnd::EnsuringFinish {
                        finalizer: fin,
                        dst,
                    }),
                )
            }
            AsyncIntrinsic::EffectOnExitPrimitive => {
                let task = self.scratch.pop().expect("on_exit body");
                let decide = self.scratch.pop().expect("on_exit decide");
                let flag = self.scratch.pop().expect("interruptible flag");
                let Some(interruptible) = flag.as_bool() else {
                    self.heap.drop_values(vec![flag, decide, task])?;
                    return Err(Error::ExpectedBoolean);
                };
                self.await_task_reg(
                    task,
                    End::cold(ColdEnd::OnExitDecide {
                        interruptible,
                        decide,
                        dst,
                    }),
                )
            }
            AsyncIntrinsic::EffectCatchCause => {
                let task = self.scratch.pop().expect("catch_cause body");
                let handler = self.scratch.pop().expect("catch_cause handler");
                self.await_task_reg(task, End::cold(ColdEnd::CatchCause { handler, dst }))
            }
            AsyncIntrinsic::EffectOrDie => {
                let task = self.scratch.pop().expect("or_die task");
                self.await_task_reg(task, End::OrDie { dst })
            }
            AsyncIntrinsic::EffectTimed => {
                let task = self.scratch.pop().expect("timed task");
                let start_ns = self.virtual_now_ns;
                self.await_task_reg(task, End::TimedFinish { start_ns, dst })
            }
            AsyncIntrinsic::EffectCached => self.exec_cached(None, false, dst),
            AsyncIntrinsic::EffectCachedWithTtl => self.exec_cached_with_ttl(false, dst),
            AsyncIntrinsic::EffectCachedInvalidateWithTtl => self.exec_cached_with_ttl(true, dst),
            _ => unreachable!("non-effect async intrinsic"),
        }
    }

    fn exec_cached_with_ttl(&mut self, with_invalidate: bool, dst: usize) -> Result<(), Error> {
        let task = self.scratch.pop().expect("task");
        let dur = self.scratch.pop().expect("ttl");
        let ttl = match flat_eval_cold(self.heap, &[dur], |cold, args| {
            primitives::duration_sleep_nanos(cold, &args[0])
        }) {
            Ok(ttl) => ttl,
            Err(err) => {
                self.heap.drop_values(vec![dur, task])?;
                return Err(err);
            }
        };
        self.heap.drop_val(dur)?;
        self.scratch.push(task);
        self.exec_cached(ttl, with_invalidate, dst)
    }

    fn exec_fiber_spawn(&mut self, dst: usize) -> Result<(), Error> {
        let task = self.scratch.pop().expect("spawn task");
        let supervisor = self.scratch.pop().expect("spawn supervisor");
        let owner_val = self.scratch.pop().expect("spawn owner");
        let owner = match self.owner_index(&owner_val) {
            Ok(o) => o,
            Err(err) => {
                self.heap.drop_values(vec![owner_val, supervisor, task])?;
                return Err(err);
            }
        };
        if !self.owners[owner].is_open() {
            self.heap.drop_values(vec![supervisor, task])?;
            return self.raise_defect(DefectSpec::custom(
                "Error: the owner is closing: it admits no new children",
            ));
        }
        let services = self.snapshot_active_services()?;
        let sup_services = self.snapshot_active_services()?;
        let refs = self.snapshot_fiber_refs()?;
        let ev = Some(self.owner_evidence(owner));
        let child_id = self.spawn_raw_fiber(owner, ev, task, services, refs, 0)?;
        self.owners[owner].children.insert(child_id);
        self.owners[owner].watchers += 1;
        if let Some(rec) = self.fiber_table.get_mut(&child_id) {
            rec.owner = Some(owner);
            rec.first_turn = Some(FirstTurn::NEW);
            rec.supervisor = Some(SupervisorHook {
                owner,
                callback: supervisor,
                services: sup_services,
            });
        }
        let handle = self.heap.k_alloc_fiber_handle(self.execution, child_id);
        self.store_value(dst, handle)
    }

    pub(super) fn fiber_id_of(&self, val: FlatVal) -> Result<usize, Error> {
        self.heap.k_fiber_id_of(self.execution, &val)
    }

    fn exec_fiber_wait(&mut self, kind: FiberWaitKind) -> Result<(), Error> {
        let fib_val = self.scratch.pop().expect("fiber");
        let target = match self.fiber_id_of(fib_val) {
            Ok(id) => id,
            Err(err) => {
                self.heap.drop_val(fib_val)?;
                return Err(err);
            }
        };
        self.heap.drop_val(fib_val)?;
        if self.check_active_interrupt()? {
            return Ok(());
        }
        let done = self
            .fiber_table
            .get(&target)
            .is_some_and(|r| !matches!(r.outcome, FiberOutcome::Running));
        if done {
            let outcome = &self.fiber_table[&target].outcome;
            return match ended_wait(self.heap, outcome, kind)? {
                FiberWaitKind::Interrupt(d) => self.store_reg(d, FlatVal::UNIT),
                FiberWaitKind::Join(d) => match &self.fiber_table[&target].outcome {
                    FiberOutcome::Success(v) => {
                        let dup = self.heap.dup(*v)?;
                        self.store_value(d, dup)
                    }
                    FiberOutcome::Failure(c) => {
                        let dup = self.heap.k_dup_cause(c)?;
                        self.attn.set_failure(dup);
                        self.failure_elected = true;
                        Ok(())
                    }
                    FiberOutcome::Running => Ok(()),
                },
                FiberWaitKind::Await(d) => {
                    let exit = self.fiber_outcome_to_exit(target)?;
                    self.store_value(d, exit)
                }
                FiberWaitKind::CoordDone { .. } => Ok(()),
            };
        }
        let me = self.active_fiber;
        if let Some(rec) = self.fiber_table.get_mut(&target) {
            rec.waiters.push(FiberWaiter { fiber: me, kind });
        }
        self.park_current(ParkReason::Fiber { target })
    }

    fn exec_fiber_interrupt(&mut self, by: Option<u64>, dst: usize) -> Result<(), Error> {
        let fib_val = self.scratch.pop().expect("fiber");
        let target = match self.fiber_id_of(fib_val) {
            Ok(id) => id,
            Err(err) => {
                self.heap.drop_val(fib_val)?;
                return Err(err);
            }
        };
        self.heap.drop_val(fib_val)?;
        let interruptor = by.unwrap_or(self.active_fiber as u64);
        self.request_interrupt(target, interruptor)?;
        let done = self
            .fiber_table
            .get(&target)
            .is_some_and(|r| !matches!(r.outcome, FiberOutcome::Running));
        if done {
            return self.store_reg(dst, FlatVal::UNIT);
        }
        let me = self.active_fiber;
        let kind = FiberWaitKind::Interrupt(dst);
        if let Some(rec) = self.fiber_table.get_mut(&target) {
            rec.waiters.push(FiberWaiter { fiber: me, kind });
        }
        self.park_current(ParkReason::Fiber { target })
    }

    fn exec_effect_sleep(&mut self, dst: usize) -> Result<(), Error> {
        let dur_val = self.scratch.pop().expect("sleep duration");
        let ns = match flat_eval_cold(self.heap, &[dur_val], |cold, args| {
            primitives::duration_sleep_nanos(cold, &args[0])
        }) {
            Ok(ns) => ns,
            Err(err) => {
                self.heap.drop_val(dur_val)?;
                return Err(err);
            }
        };
        self.heap.drop_val(dur_val)?;
        if self.check_active_interrupt()? {
            return Ok(());
        }
        match ns {
            Some(0) => {
                self.store_reg(dst, FlatVal::UNIT)?;
                self.yield_current(None)
            }
            None => self.park_current(ParkReason::Never),
            Some(delay_ns) => {
                let fiber = self.active_fiber;
                let timer_id = self.register_timer(
                    delay_ns,
                    TimerAction::WakeSleep {
                        fiber,
                        binding: dst,
                    },
                );
                self.park_current(ParkReason::Sleep { timer_id })
            }
        }
    }

    fn exec_mask_region(&mut self, uninterruptible: bool, dst: usize) -> Result<(), Error> {
        let f = self.scratch.pop().expect("mask callback");
        let outer = self.mask_depth;
        self.mask_depth = if uninterruptible { outer + 1 } else { 0 };
        let restore = self.heap.alloc_cold_leaf(Data::MaskRestore {
            execution: self.execution,
            outer_mask: outer,
        });
        self.apply_reg(
            f,
            restore,
            End::cold(ColdEnd::RestoreMask {
                saved_mask: outer,
                check_on_exit: true,
                next: Box::new(End::Store(dst)),
            }),
            false,
        )
    }

    fn exec_cached(
        &mut self,
        ttl_ns: Option<u64>,
        with_invalidate: bool,
        dst: usize,
    ) -> Result<(), Error> {
        let task = self.scratch.pop().expect("cached task");
        let id = self.next_cached;
        self.next_cached = self.next_cached.checked_add(1).expect("cached id overflow");
        self.cached_cells.insert(
            id,
            CachedCellState {
                task,
                ttl_ns,
                entry: CachedEntry::Empty,
            },
        );
        let run_task = self.heap.alloc_cold_leaf(Data::CachedRunTask {
            execution: self.execution,
            id,
        });
        if with_invalidate {
            let inv_task = self.heap.alloc_cold_leaf(Data::CachedInvalidateTask {
                execution: self.execution,
                id,
            });
            let pair = self
                .heap
                .construct_tagged(TAG_TUPLE, 2, &[run_task, inv_task]);
            self.store_value(dst, pair)
        } else {
            self.store_value(dst, run_task)
        }
    }
}
