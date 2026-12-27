//! Engine bytecode test-tree executor for `List Test.Test` suites.
//!
//! Discovers test metadata before executing any pure, effectful (each in its
//! own lexical `Scope` owner), virtual-clock, or seeded 100-case property test
//! on the Engine register machine without leaking heap slots or native host
//! handles.

mod discover;
mod execution;
mod property;

use flick_core::ir::memory::{Name, Program};

use crate::flat_cold_boundary::{
    export_outcome_preserving_error, flat_eval_cold_cause, new_flat_heap_like,
};
use crate::native::compiled::CompiledLoopTable;
use crate::native::region::CompiledRegionModule;
use crate::native::{BailoutHook, RegionBailoutHook};
use crate::verify_bytecode::verify_bytecode;
use flick_vm_core::flat::FlatVal;
use flick_vm_core::sandbox::CapabilitySet;
use flick_vm_core::{Error, Heap, ProgramOutcome, TestCaseResult, next_execution_id};
use flick_vm_kernel::value::KernelLanguageExit;
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::test_helpers::{
    DiscoveredTest, TestRunOptions, TestRunOutcome, describe_test_failure, skipped_case,
};

use self::discover::{
    FlatDiscoveredCase, FlatLeafNode, FlatPlannedCase, PlannedOrForbidden, discover_on_cold,
    drop_planned_cases, plan_and_import_tests,
};
use super::machine::{LinkedPlugins, Machine, MainStage};
use super::machine_native::NativeRuntime;
use super::opcode::{PrepareError, Prepared};
use super::prepare::{prepare, prepare_rooted};

/// Prepares `program` for test suite `entry` (with optional `Host.live` `root`)
/// and executes selected test cases under [`HostMode::Deterministic`].
///
/// Caller verifies `heap.finish()` for zero live heap slots.
///
/// # Errors
/// Returns [`PrepareError`] if the suite fails Engine preparation.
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
/// Returns [`PrepareError`] if the suite fails Engine preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "matches Reference test runner signature"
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
/// Returns [`PrepareError`] if the suite fails Engine preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "matches Reference discovery signature"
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

/// Prepares `program` for `entry`, applies [`TestRunOptions`] before
/// running any test bodies, and executes selected test cases.
///
/// # Errors
/// Returns [`PrepareError`] if the suite fails Engine preparation.
#[expect(
    clippy::too_many_arguments,
    reason = "matches Reference options test runner signature"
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

/// Discovers leaf test metadata from a pre-prepared Engine test suite image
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
        CapabilitySet::all(),
        None,
        |machine, suite_module, tests_val| {
            discover_on_cold(
                machine.heap,
                suite_module,
                tests_val,
                skip_groups,
                default_timeout_ms,
            )
        },
    )
}

/// Executes a pre-prepared Engine test suite image under `host_mode`.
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

/// Executes a pre-prepared Engine test suite image, enforcing [`TestRunOptions`]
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
        CapabilitySet::all(),
        None,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches native execution hook signature"
)]
pub fn execute_prepared_tests_native(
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
    match execute_prepared_tests_with_options_native(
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
    reason = "matches native options execution hook signature"
)]
pub fn execute_prepared_tests_with_options_native(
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
        Some(NativeRuntime::new(
            loops,
            regions,
            BailoutHook::None,
            RegionBailoutHook::None,
        )),
        seed,
        fuel_per_test,
        options,
        host_mode,
        CapabilitySet::all(),
        None,
    )
}

/// Discovers leaf test metadata from a pre-prepared Engine test suite image
/// under `capabilities` with linked VM `plugins`.
#[cfg(feature = "vm-plugins")]
#[expect(
    clippy::too_many_arguments,
    reason = "plugin test discovery entrypoint"
)]
pub fn discover_prepared_tests_with_plugins(
    heap: &mut Heap,
    image: &Prepared,
    fuel_per_test: u64,
    skip_groups: &[&str],
    default_timeout_ms: Option<f64>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: &LinkedPlugins,
) -> Result<Vec<DiscoveredTest>, Error> {
    with_prepared_suite(
        heap,
        image,
        None,
        fuel_per_test,
        host_mode,
        capabilities,
        Some(plugins),
        |machine, suite_module, tests_val| {
            discover_on_cold(
                machine.heap,
                suite_module,
                tests_val,
                skip_groups,
                default_timeout_ms,
            )
        },
    )
}

/// Executes a pre-prepared Engine test suite image under `capabilities` with
/// linked VM `plugins`.
#[cfg(feature = "vm-plugins")]
#[expect(
    clippy::too_many_arguments,
    reason = "plugin test execution entrypoint"
)]
pub fn execute_prepared_tests_with_plugins(
    heap: &mut Heap,
    image: &Prepared,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: &LinkedPlugins,
) -> Result<TestRunOutcome, Error> {
    execute_prepared_tests_with_options_inner(
        heap,
        image,
        None,
        seed,
        fuel_per_test,
        options,
        host_mode,
        capabilities,
        Some(plugins),
    )
}

/// Executes a pre-prepared Engine+native test suite image under `capabilities`
/// with linked VM `plugins`.
#[cfg(feature = "vm-plugins")]
#[expect(
    clippy::too_many_arguments,
    reason = "native plugin test execution entrypoint"
)]
pub fn execute_prepared_tests_with_plugins_native(
    heap: &mut Heap,
    image: &Prepared,
    loops: &CompiledLoopTable,
    regions: &CompiledRegionModule,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: &LinkedPlugins,
) -> Result<TestRunOutcome, Error> {
    execute_prepared_tests_with_options_inner(
        heap,
        image,
        Some(NativeRuntime::new(
            loops,
            regions,
            BailoutHook::None,
            RegionBailoutHook::None,
        )),
        seed,
        fuel_per_test,
        options,
        host_mode,
        capabilities,
        Some(plugins),
    )
}

#[expect(clippy::too_many_arguments, reason = "shared engine test executor")]
fn execute_prepared_tests_with_options_inner<'p>(
    heap: &mut Heap,
    image: &'p Prepared,
    native: Option<NativeRuntime<'p>>,
    seed: i32,
    fuel_per_test: u64,
    options: TestRunOptions<'_>,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: Option<&LinkedPlugins>,
) -> Result<TestRunOutcome, Error> {
    with_prepared_suite(
        heap,
        image,
        native,
        fuel_per_test,
        host_mode,
        capabilities,
        plugins,
        |machine, suite_module, tests_val| match plan_and_import_tests(
            machine.heap,
            suite_module,
            tests_val,
            options,
        )? {
            PlannedOrForbidden::ForbiddenOnly(marked) => Ok(TestRunOutcome::ForbiddenOnly(marked)),
            PlannedOrForbidden::Run(planned) => {
                let mut results = Vec::with_capacity(planned.len());
                let mut iter = planned.into_iter();
                while let Some(item) = iter.next() {
                    match item {
                        FlatPlannedCase::Skip(name) => results.push(skipped_case(name)),
                        FlatPlannedCase::Run(node) => {
                            match machine.run_discovered_node(node, seed, fuel_per_test) {
                                Ok(case_res) => results.push(case_res),
                                Err(err) => {
                                    drop_planned_cases(machine.heap, iter.collect());
                                    return Err(err);
                                }
                            }
                        }
                    }
                }
                Ok(TestRunOutcome::Completed(results))
            }
        },
    )
}

#[expect(clippy::too_many_arguments, reason = "shared engine suite init")]
fn with_prepared_suite<'p, T>(
    heap: &mut Heap,
    image: &'p Prepared,
    native: Option<NativeRuntime<'p>>,
    fuel_per_test: u64,
    host_mode: HostMode,
    capabilities: CapabilitySet,
    plugins: Option<&LinkedPlugins>,
    run: impl FnOnce(&mut Machine<'p, '_>, &str, FlatVal) -> Result<T, Error>,
) -> Result<T, Error> {
    if let Err(err) = verify_bytecode(image) {
        return Err(Error::VerificationFailed(err.to_string()));
    }
    let suite_module = image.global_names[image.entry].module.clone();
    let mut flat = new_flat_heap_like(heap);
    let (res, leaked_host_handles, k_outcome) = {
        let mut machine = Machine::new(
            &mut flat,
            image,
            next_execution_id(),
            Vec::new(),
            fuel_per_test,
            host_mode,
            Vec::new(),
            false,
        );
        machine.native = native;
        machine.sandbox.capabilities = capabilities;
        #[cfg(feature = "vm-plugins")]
        {
            machine.plugins = plugins.cloned();
        }
        #[cfg(not(feature = "vm-plugins"))]
        let _ = plugins;
        if image.root.is_some() {
            machine.main_stage = MainStage::RootValue { main: image.entry };
        }
        let tests_val = match machine.start_entry().and_then(|()| machine.run()) {
            Ok(KernelLanguageExit::Success(val)) => val,
            Ok(KernelLanguageExit::Failure(cause)) => {
                let msg = flat_eval_cold_cause(machine.heap, &cause, |c_heap, tok| {
                    describe_test_failure(c_heap, tok)
                })
                .unwrap_or_else(|e| e.to_string());
                let drop_err = machine.heap.drop_cause(cause);
                let outcome =
                    machine.finish(drop_err.map(|()| KernelLanguageExit::Success(FlatVal::UNIT)));
                let po = export_outcome_preserving_error(machine.heap, heap, outcome);
                let _ = po.release(heap);
                drop(machine);
                let _ = flat.finish();
                return Err(Error::Assert(format!("suite init failed: {msg}")));
            }
            Err(err) => {
                let outcome = machine.finish(Err(err));
                let po = export_outcome_preserving_error(machine.heap, heap, outcome);
                drop(machine);
                let _ = flat.finish();
                return match po {
                    ProgramOutcome::Fault(fault) => Err(fault),
                    other => {
                        let _ = other.release(heap);
                        Err(Error::UnsupportedOperation(
                            "test suite initialization fault",
                        ))
                    }
                };
            }
        };
        let body_res = run(&mut machine, &suite_module, tests_val);
        let drop_res = machine.heap.drop_val(tests_val);
        let leaked = if body_res.is_ok() {
            machine.host_services.live_handle_count()
        } else {
            0
        };
        let (result_val, final_res) = match body_res {
            Ok(val) => (
                Some(val),
                drop_res.map(|()| KernelLanguageExit::Success(FlatVal::UNIT)),
            ),
            Err(err) => {
                let _ = drop_res;
                (None, Err(err))
            }
        };
        let outcome = machine.finish(final_res);
        (result_val, leaked, outcome)
    };
    let po = export_outcome_preserving_error(&mut flat, heap, k_outcome);
    let stats = flat.finish()?;
    heap.merge_external_stats(&stats, flat.peak_live_bytes());
    match po {
        ProgramOutcome::Fault(err) => Err(err),
        other => {
            other.release(heap)?;
            if leaked_host_handles > 0 {
                return Err(Error::LeakedForeignHandles(leaked_host_handles));
            }
            Ok(res.expect("suite result present when no fault occurred"))
        }
    }
}
