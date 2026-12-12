//! Per-leaf test case execution, deadline slicing, and scope isolation for [`Machine`].

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::mem;
#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::time::Instant;

use crate::reference::program::test_helpers::{
    self, DiscoveredNode, LeafKind, RunWithTimeout, TEST_TIMEOUT_SLICE_STEPS,
    TEST_TIMEOUT_UNWIND_GRACE_STEPS, TestDeadline, timeout_case,
};
use crate::reference::{CauseToken, Error, LanguageExit, TestCaseResult, Value};
use crate::stdlib::{DEFAULT_VIRTUAL_NOW_NS, FIBER_QUANTUM};

use super::super::machine::{End, Machine, MainStage, OwnerEvidence, RegVal};
use super::super::machine_scopes::OwnerState;
use super::super::stepper::StepLoopExit;

impl Machine<'_, '_> {
    pub(super) fn run_discovered_node(
        &mut self,
        discovered: DiscoveredNode,
        seed: i32,
        fuel_per_test: u64,
    ) -> Result<TestCaseResult, Error> {
        let name = discovered.meta.name;
        let timeout_ms = discovered.meta.timeout_ms;
        let node = &discovered.node;
        match discovered.kind {
            LeafKind::Pure => {
                let body = self.heap.project(node, 1)?;
                self.exec_pure_test(name, body, fuel_per_test, timeout_ms)
            }
            LeafKind::Effect => {
                let task = self.heap.project(node, 1)?;
                self.exec_effect_test(name, task, fuel_per_test, false, timeout_ms)
            }
            LeafKind::Clock => {
                let task = self.heap.project(node, 1)?;
                self.exec_effect_test(name, task, fuel_per_test, true, timeout_ms)
            }
            LeafKind::Property => {
                let gen_fn = self.heap.project(node, 1)?;
                let check_fn = self.heap.project(node, 2)?;
                self.exec_property_test(name, gen_fn, check_fn, seed, fuel_per_test, timeout_ms)
            }
        }
    }

    pub(in crate::engine) fn interrupt_active_fiber(&mut self) -> Result<(), Error> {
        if self.attn.interrupt_requested().is_none() {
            if self.fiber_table.is_empty() {
                self.attn.set_interrupt_requested(Some(0));
            } else {
                let target = self.active_fiber;
                self.request_interrupt(target, 0)?;
                if target != 1 {
                    self.request_interrupt(1, 0)?;
                }
            }
        }
        self.check_active_interrupt()?;
        Ok(())
    }

    #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
    pub(super) fn arm_wall_deadline(&mut self, deadline: Option<TestDeadline>) -> Option<Instant> {
        mem::replace(
            &mut self.test_wall_deadline,
            deadline.and_then(TestDeadline::wall_deadline),
        )
    }

    pub(super) fn run_with_timeout(
        &mut self,
        deadline: Option<TestDeadline>,
    ) -> Result<RunWithTimeout, Error> {
        let Some(deadline) = deadline else {
            return self.run().map(RunWithTimeout::Finished);
        };
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let prev_wall = mem::replace(&mut self.test_wall_deadline, deadline.wall_deadline());
        let mut timed_out = false;
        let mut unwind_steps = 0_u64;
        let result = loop {
            if !timed_out && deadline.is_expired(self.virtual_now_ns) {
                timed_out = true;
                if let Err(err) = self.interrupt_active_fiber() {
                    break Err(err);
                }
            }
            let step_res = self.run_steps(TEST_TIMEOUT_SLICE_STEPS);
            #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
            if self.test_wall_deadline.is_none() && deadline.wall_deadline().is_some() {
                timed_out = true;
            }
            match step_res {
                Ok(StepLoopExit::Finished(exit)) => match exit {
                    LanguageExit::Success(val)
                        if timed_out || deadline.is_expired(self.virtual_now_ns) =>
                    {
                        if let Err(err) = self.heap.drop_value(val) {
                            break Err(err);
                        }
                        break Ok(RunWithTimeout::TimedOut(deadline.timeout_ms()));
                    }
                    LanguageExit::Failure(cause) if timed_out => {
                        if let Err(err) = self.heap.drop_cause(cause) {
                            break Err(err);
                        }
                        break Ok(RunWithTimeout::TimedOut(deadline.timeout_ms()));
                    }
                    other => break Ok(RunWithTimeout::Finished(other)),
                },
                Ok(StepLoopExit::Paused(steps)) => {
                    if timed_out {
                        unwind_steps = unwind_steps.saturating_add(steps as u64);
                        if unwind_steps >= TEST_TIMEOUT_UNWIND_GRACE_STEPS {
                            self.mask_depth = 0;
                            self.attn.set_interrupt_requested(Some(0));
                        }
                        if let Err(err) = self.interrupt_active_fiber() {
                            break Err(err);
                        }
                    }
                }
                Ok(StepLoopExit::Idle) => {}
                Err(err) => break Err(err),
            }
        };
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.test_wall_deadline = prev_wall;
        }
        result
    }

    fn exec_pure_test(
        &mut self,
        name: String,
        body: Value,
        fuel: u64,
        timeout_ms: Option<f64>,
    ) -> Result<TestCaseResult, Error> {
        self.reset_test_state(fuel);
        let deadline = TestDeadline::start(timeout_ms, None);
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let prev_wall = self.arm_wall_deadline(deadline);
        let run_res = self
            .apply_reg(
                RegVal::Value(body),
                RegVal::Value(Value::Unit),
                End::Top,
                false,
            )
            .and_then(|()| self.run_with_timeout(deadline));
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.test_wall_deadline = prev_wall;
        }
        match run_res? {
            RunWithTimeout::Finished(exit) => self.collect_assertion_outcome(name, exit),
            RunWithTimeout::TimedOut(ms) => Ok(timeout_case(name, ms)),
        }
    }

    fn exec_effect_test(
        &mut self,
        name: String,
        task: Value,
        fuel: u64,
        clock_mode: bool,
        timeout_ms: Option<f64>,
    ) -> Result<TestCaseResult, Error> {
        self.reset_test_state(fuel);
        self.test_clock_mode = clock_mode;
        self.virtual_now_ns = if clock_mode {
            0
        } else {
            DEFAULT_VIRTUAL_NOW_NS
        };
        let virtual_start = (!clock_mode).then_some(self.virtual_now_ns);
        let deadline = TestDeadline::start(timeout_ms, virtual_start);
        let previous = self.current_owner;
        let owner = self.owners.len();
        self.owners.push(OwnerState::default());
        self.current_owner = owner;
        let saved_evidence = self.current_evidence;
        self.current_evidence = Some(OwnerEvidence::from_owner(&self.owner_handle(owner)));
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        let prev_wall = self.arm_wall_deadline(deadline);
        let run_res = self
            .await_task_reg(
                RegVal::Value(task),
                End::CloseScope {
                    owner,
                    previous,
                    dst: None,
                },
            )
            .and_then(|()| self.run_with_timeout(deadline));
        #[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
        {
            self.test_wall_deadline = prev_wall;
        }
        self.current_evidence = saved_evidence;
        self.test_clock_mode = false;
        match run_res? {
            RunWithTimeout::TimedOut(ms) => Ok(timeout_case(name, ms)),
            RunWithTimeout::Finished(LanguageExit::Success(val)) => {
                self.heap.drop_value(val)?;
                Ok(TestCaseResult {
                    name,
                    passed: true,
                    skipped: false,
                    message: None,
                })
            }
            RunWithTimeout::Finished(LanguageExit::Failure(cause)) => {
                let msg = self.describe_test_failure(&cause)?;
                self.heap.drop_cause(cause)?;
                Ok(TestCaseResult {
                    name,
                    passed: false,
                    skipped: false,
                    message: Some(msg),
                })
            }
        }
    }

    pub(super) fn reset_test_state(&mut self, fuel: u64) {
        self.fuel = fuel;
        self.main_stage = MainStage::Done;
        self.failure_elected = false;
        self.active_fiber = 1;
        self.quantum = FIBER_QUANTUM;
        self.test_clock_mode = false;
        self.virtual_now_ns = DEFAULT_VIRTUAL_NOW_NS;
        self.test_clock_waiter = None;
        self.timers.clear();
        self.mask_depth = 0;
        self.attn.set_interrupt_requested(None);
        self.attn.set_pending_resume_close(None);
        self.refresh_attention();
    }

    pub(super) fn collect_assertion_outcome(
        &mut self,
        name: String,
        exit: LanguageExit,
    ) -> Result<TestCaseResult, Error> {
        test_helpers::collect_assertion_outcome(self.heap, name, exit)
    }

    pub(super) fn describe_test_failure(&self, cause: &CauseToken) -> Result<String, Error> {
        test_helpers::describe_test_failure(self.heap, cause)
    }
}
