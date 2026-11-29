//! Tier-1 bytecode test-tree executor for `List Test.Test` suites.
//!
//! Discovers test metadata before executing any pure, effectful (each in its
//! own lexical `Scope` owner), virtual-clock, or seeded 100-case property test
//! on the tier-1 register machine without leaking heap slots or native host
//! handles.

mod property;

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
use std::mem;

use flick_core::ir::memory::{Name, Program};

use crate::sandbox::verify_bytecode;
use crate::stdlib::{DEFAULT_VIRTUAL_NOW_NS, FIBER_QUANTUM};
use crate::tier0::program::test_helpers::{
    self, DiscoveredNode, DiscoveredTest, LeafKind, PlannedCase, RunWithTimeout, SelectionPlan,
    TEST_TIMEOUT_SLICE_STEPS, TEST_TIMEOUT_UNWIND_GRACE_STEPS, TestDeadline, TestRunOptions,
    TestRunOutcome, skipped_case, timeout_case,
};
use crate::tier0::{
    CauseToken, Error, Heap, HostMode, LanguageExit, ProgramOutcome, TestCaseResult, Value,
};

use super::machine::{End, Machine, MainStage, OwnerEvidence, RegVal};
use super::machine_scopes::OwnerState;
use super::opcode::{PrepareError, Prepared};
use super::prepare::{prepare, prepare_rooted};
use super::stepper::StepLoopExit;

/// Prepares `program` for test suite `entry` (with optional `Host.live` `root`)
/// and executes selected test cases under [`HostMode::Deterministic`].
///
/// Caller verifies `heap.finish()` for zero live heap slots.
///
/// # Errors
/// Returns [`PrepareError`] if the suite fails tier-1 preparation.
pub fn execute_tests_program(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
) -> Result<Result<Vec<TestCaseResult>, Error>, PrepareError> {
    execute_tests_program_with_host(
        heap,
        program,
        entry,
        root,
        seed,
        fuel_per_test,
        skip_groups,
        HostMode::Deterministic,
    )
}

/// Prepares `program` for test suite `entry` (with optional `Host.live` `root`)
/// and executes selected test cases under an explicit [`HostMode`].
///
/// Caller verifies `heap.finish()` for zero live heap slots. Native OS handles
/// acquired inside tests must all be released before the suite finishes.
///
/// # Errors
/// Returns [`PrepareError`] if the suite fails tier-1 preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "matches tier-0 test runner signature"
)]
pub fn execute_tests_program_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
    host_mode: HostMode,
) -> Result<Result<Vec<TestCaseResult>, Error>, PrepareError> {
    let image = match root {
        Some(root_name) => prepare_rooted(program, entry, root_name)?,
        None => prepare(program, entry)?,
    };
    Ok(execute_prepared_tests(
        heap,
        &image,
        seed,
        fuel_per_test,
        skip_groups,
        host_mode,
    ))
}

/// Prepares `program` for test suite `entry` and discovers leaf test metadata
/// without running any test bodies.
///
/// # Errors
/// Returns [`PrepareError`] if the suite fails tier-1 preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "matches tier-0 discovery signature"
)]
pub fn discover_tests_program_with_host(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
) -> Result<Result<Vec<DiscoveredTest>, Error>, PrepareError> {
    let image = match root {
        Some(root_name) => prepare_rooted(program, entry, root_name)?,
        None => prepare(program, entry)?,
    };
    Ok(discover_prepared_tests(
        heap,
        &image,
        fuel_per_test,
        skip_groups,
        default_timeout_ms,
        host_mode,
    ))
}

/// Prepares `program` for test suite `entry`, applies [`TestRunOptions`] before
/// running any test bodies, and executes selected test cases.
///
/// # Errors
/// Returns [`PrepareError`] if the suite fails tier-1 preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "matches tier-0 options test runner signature"
)]
pub fn execute_tests_program_with_options(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
) -> Result<Result<TestRunOutcome, Error>, PrepareError> {
    let image = match root {
        Some(root_name) => prepare_rooted(program, entry, root_name)?,
        None => prepare(program, entry)?,
    };
    Ok(execute_prepared_tests_with_options(
        heap,
        &image,
        seed,
        fuel_per_test,
        options,
        host_mode,
    ))
}

/// Discovers leaf test metadata from a pre-prepared tier-1 test suite image
/// without executing any test bodies.
///
/// # Errors
/// Returns [`Error`] on bytecode verification failure, suite init failure,
/// unsupported test nodes, or fuel exhaustion.
pub fn discover_prepared_tests(
    heap: &mut Heap,
    image: &Prepared,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
) -> Result<Vec<DiscoveredTest>, Error> {
    with_prepared_suite(
        heap,
        image,
        fuel_per_test,
        host_mode,
        |machine, suite_module, tests_val| {
            test_helpers::discover_test_list(
                machine.heap,
                suite_module,
                tests_val,
                skip_groups,
                default_timeout_ms,
            )
            .map(|nodes| nodes.into_iter().map(|n| n.meta).collect())
        },
    )
}

/// Executes a pre-prepared tier-1 test suite image under `host_mode`.
///
/// # Errors
/// Returns [`Error`] on bytecode verification failure, suite init failure,
/// unsupported test nodes, fuel exhaustion, or leaked native host handles.
pub fn execute_prepared_tests(
    heap: &mut Heap,
    image: &Prepared,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
    host_mode: HostMode,
) -> Result<Vec<TestCaseResult>, Error> {
    let options = TestRunOptions {
        skip_groups,
        ..TestRunOptions::default()
    };
    match execute_prepared_tests_with_options(heap, image, seed, fuel_per_test, options, host_mode)?
    {
        TestRunOutcome::Completed(results) => Ok(results),
        TestRunOutcome::ForbiddenOnly(_) => unreachable!("OnlyMode::Auto never forbids only"),
    }
}

/// Executes a pre-prepared tier-1 test suite image, enforcing [`TestRunOptions`]
/// before running any test bodies.
///
/// # Errors
/// Returns [`Error`] on bytecode verification failure, suite init failure,
/// unsupported test nodes, fuel exhaustion, or leaked native host handles.
pub fn execute_prepared_tests_with_options(
    heap: &mut Heap,
    image: &Prepared,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
) -> Result<TestRunOutcome, Error> {
    with_prepared_suite(
        heap,
        image,
        fuel_per_test,
        host_mode,
        |machine, suite_module, tests_val| {
            let nodes = test_helpers::discover_test_list(
                machine.heap,
                suite_module,
                tests_val,
                options.skip_groups,
                options.default_timeout_ms,
            )?;
            match test_helpers::plan_test_selection(nodes, options) {
                SelectionPlan::ForbiddenOnly(marked) => Ok(TestRunOutcome::ForbiddenOnly(marked)),
                SelectionPlan::Run(planned) => {
                    let mut results = Vec::with_capacity(planned.len());
                    for item in planned {
                        match item {
                            PlannedCase::Skip(name) => results.push(skipped_case(name)),
                            PlannedCase::Run(node) => {
                                results.push(machine.run_discovered_node(
                                    node,
                                    seed,
                                    fuel_per_test,
                                )?);
                            }
                        }
                    }
                    Ok(TestRunOutcome::Completed(results))
                }
            }
        },
    )
}

fn with_prepared_suite<T>(
    heap: &mut Heap,
    image: &Prepared,
    fuel_per_test: u64,
    host_mode: HostMode,
    run: impl FnOnce(&mut Machine<'_, '_>, &str, &Value) -> Result<T, Error>,
) -> Result<T, Error> {
    if let Err(err) = verify_bytecode(image) {
        return Err(Error::VerificationFailed(err.to_string()));
    }
    let suite_module = image.global_names[image.entry].module.clone();
    let mut machine = Machine::new(
        heap,
        image,
        Vec::new(),
        fuel_per_test,
        host_mode,
        Vec::new(),
        false,
    );
    if image.root.is_some() {
        machine.main_stage = MainStage::RootValue { main: image.entry };
    }
    let tests_val = match machine.start_entry().and_then(|()| machine.run()) {
        Ok(LanguageExit::Success(val)) => val,
        Ok(LanguageExit::Failure(cause)) => {
            let msg = machine
                .describe_test_failure(&cause)
                .unwrap_or_else(|e| e.to_string());
            let drop_err = machine.heap.drop_cause(cause);
            let outcome = machine.finish(drop_err.map(|()| LanguageExit::Success(Value::Unit)));
            let _ = outcome.release(heap);
            return Err(Error::Assert(format!("suite init failed: {msg}")));
        }
        Err(err) => {
            let outcome = machine.finish(Err(err));
            match outcome {
                ProgramOutcome::Fault(fault) => return Err(fault),
                other => {
                    let _ = other.release(heap);
                    return Err(Error::UnsupportedOperation(
                        "test suite initialization fault",
                    ));
                }
            }
        }
    };
    let body_res = run(&mut machine, &suite_module, &tests_val);
    let drop_res = machine.heap.drop_value(tests_val);
    let leaked_host_handles = if body_res.is_ok() {
        machine.host_services.live_handle_count()
    } else {
        0
    };
    let (result_val, final_res) = match body_res {
        Ok(val) => (
            Some(val),
            drop_res.map(|()| LanguageExit::Success(Value::Unit)),
        ),
        Err(err) => {
            let _ = drop_res;
            (None, Err(err))
        }
    };
    let outcome = machine.finish(final_res);
    match outcome {
        ProgramOutcome::Fault(err) => Err(err),
        other => {
            other.release(heap)?;
            if leaked_host_handles > 0 {
                return Err(Error::LeakedForeignHandles(leaked_host_handles));
            }
            Ok(result_val.expect("suite result present when no fault occurred"))
        }
    }
}

impl Machine<'_, '_> {
    fn run_discovered_node(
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

    pub(super) fn interrupt_active_fiber(&mut self) -> Result<(), Error> {
        if self.interrupt_requested.is_none() {
            let target = self.active_fiber;
            self.request_interrupt(target, 0)?;
            if target != 1 {
                self.request_interrupt(1, 0)?;
            }
        }
        self.check_active_interrupt()?;
        Ok(())
    }

    pub(self) fn run_with_timeout(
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
                            self.interrupt_requested = Some(0);
                        }
                        if let Err(err) = self.interrupt_active_fiber() {
                            break Err(err);
                        }
                    }
                }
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
        self.apply_reg(
            RegVal::Value(body),
            RegVal::Value(Value::Unit),
            End::Top,
            false,
        )?;
        match self.run_with_timeout(deadline)? {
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
        self.await_task_reg(
            RegVal::Value(task),
            End::CloseScope {
                owner,
                previous,
                dst: None,
            },
        )?;
        let run_res = self.run_with_timeout(deadline);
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

    pub(self) fn reset_test_state(&mut self, fuel: u64) {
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
        self.interrupt_requested = None;
        self.pending_resume_close = None;
    }

    pub(self) fn collect_assertion_outcome(
        &mut self,
        name: String,
        exit: LanguageExit,
    ) -> Result<TestCaseResult, Error> {
        test_helpers::collect_assertion_outcome(self.heap, name, exit)
    }

    pub(self) fn describe_test_failure(&self, cause: &CauseToken) -> Result<String, Error> {
        test_helpers::describe_test_failure(self.heap, cause)
    }
}
