//! native test discovery and execution entrypoints over [`Prepared`] images.

use flick_core::ir::memory::{Name, Program};

#[cfg(feature = "vm-plugins")]
use crate::machine::LinkedPlugins;
#[cfg(feature = "vm-plugins")]
use crate::test_runner::execute_prepared_tests_with_plugins_native;
use crate::{self as engine, PrepareError};
#[cfg(feature = "vm-plugins")]
use flick_vm_core::sandbox::CapabilitySet;
use flick_vm_core::{Error, Heap, TestCaseResult};
use flick_vm_stdlib::HostMode;
use flick_vm_stdlib::test_helpers::{DiscoveredTest, TestRunOptions, TestRunOutcome};

use super::{Prepared, prepare, prepare_rooted};

/// Discovers leaf test metadata from a pre-prepared native test suite image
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
    engine::discover_prepared_tests(
        heap,
        &image.bytecode,
        fuel_per_test,
        skip_groups,
        default_timeout_ms,
        host_mode,
    )
}

/// Executes a pre-prepared native test suite image, enforcing [`TestRunOptions`]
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
    engine::execute_prepared_tests_with_options_native(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        seed,
        fuel_per_test,
        options,
        host_mode,
    )
}

/// Prepares `program` for test suite `entry` (with optional `Host.live` `root`)
/// and executes all test cases with native code under an explicit [`HostMode`].
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
#[expect(
    clippy::too_many_arguments,
    reason = "matches Reference and Engine test runner signatures"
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
    Ok(engine::execute_prepared_tests_native(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        seed,
        fuel_per_test,
        skip_groups,
        host_mode,
    ))
}

/// Discovers leaf test metadata from a pre-prepared native test suite image
/// under `capabilities` with linked VM `plugins`.
#[cfg(feature = "vm-plugins")]
#[expect(clippy::too_many_arguments, reason = "native plugin test discovery")]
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
    engine::discover_prepared_tests_with_plugins(
        heap,
        &image.bytecode,
        fuel_per_test,
        skip_groups,
        default_timeout_ms,
        host_mode,
        capabilities,
        plugins,
    )
}

/// Executes a pre-prepared native test suite image under `capabilities` with
/// linked VM `plugins`.
#[cfg(feature = "vm-plugins")]
#[expect(clippy::too_many_arguments, reason = "native plugin test execution")]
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
    execute_prepared_tests_with_plugins_native(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        seed,
        fuel_per_test,
        options,
        host_mode,
        capabilities,
        plugins,
    )
}
