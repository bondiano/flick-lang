//! Tier-1 bytecode test-tree executor for `List Test.Test` suites.
//!
//! Discovers test metadata before executing any pure, effectful (each in its
//! own lexical `Scope` owner), virtual-clock, or seeded 100-case property test
//! on the tier-1 register machine without leaking heap slots or native host
//! handles.

mod execution;
mod property;

use flick_core::ir::memory::{Name, Program};

use crate::sandbox::verify_bytecode;
use crate::tier0::program::test_helpers::{
    self, DiscoveredTest, PlannedCase, SelectionPlan, TestRunOptions, TestRunOutcome, skipped_case,
};
use crate::tier0::{Error, Heap, HostMode, LanguageExit, ProgramOutcome, TestCaseResult, Value};
use crate::tier2::native::CompiledLoopTable;
use crate::tier2::region::CompiledRegionModule;
use crate::tier2::{BailoutHook, RegionBailoutHook};

use super::machine::{Machine, MainStage};
use super::machine_tier2::Tier2Runtime;
use super::opcode::{PrepareError, Prepared};
use super::prepare::{prepare, prepare_rooted};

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
        None,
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
    execute_prepared_tests_with_options_inner(
        heap,
        image,
        None,
        seed,
        fuel_per_test,
        options,
        host_mode,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches tier-2 execution hook signature"
)]
pub(crate) fn execute_prepared_tests_tier2(
    heap: &mut Heap,
    image: &Prepared,
    loops: &CompiledLoopTable,
    regions: &CompiledRegionModule,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
    host_mode: HostMode,
) -> Result<Vec<TestCaseResult>, Error> {
    let options = TestRunOptions {
        skip_groups,
        ..TestRunOptions::default()
    };
    match execute_prepared_tests_with_options_tier2(
        heap,
        image,
        loops,
        regions,
        seed,
        fuel_per_test,
        options,
        host_mode,
    )? {
        TestRunOutcome::Completed(results) => Ok(results),
        TestRunOutcome::ForbiddenOnly(_) => unreachable!("OnlyMode::Auto never forbids only"),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches tier-2 options execution hook signature"
)]
pub(crate) fn execute_prepared_tests_with_options_tier2(
    heap: &mut Heap,
    image: &Prepared,
    loops: &CompiledLoopTable,
    regions: &CompiledRegionModule,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
) -> Result<TestRunOutcome, Error> {
    execute_prepared_tests_with_options_inner(
        heap,
        image,
        Some(Tier2Runtime::new(
            loops,
            regions,
            BailoutHook::None,
            RegionBailoutHook::None,
        )),
        seed,
        fuel_per_test,
        options,
        host_mode,
    )
}

fn execute_prepared_tests_with_options_inner<'p>(
    heap: &mut Heap,
    image: &'p Prepared,
    tier2: Option<Tier2Runtime<'p>>,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
) -> Result<TestRunOutcome, Error> {
    with_prepared_suite(
        heap,
        image,
        tier2,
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

fn with_prepared_suite<'p, T>(
    heap: &mut Heap,
    image: &'p Prepared,
    tier2: Option<Tier2Runtime<'p>>,
    fuel_per_test: u64,
    host_mode: HostMode,
    run: impl FnOnce(&mut Machine<'p, '_>, &str, &Value) -> Result<T, Error>,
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
    machine.tier2 = tier2;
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
