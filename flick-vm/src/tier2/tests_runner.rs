//! Tier-2 test discovery and execution entrypoints over [`Prepared`] images.

use flick_core::ir::memory::{Name, Program};

use crate::tier0::{
    DiscoveredTest, Error, Heap, HostMode, TestCaseResult, TestRunOptions, TestRunOutcome,
};
use crate::tier1::{self, PrepareError};

use super::{Prepared, prepare, prepare_rooted};

/// Discovers leaf test metadata from a pre-prepared tier-2 test suite image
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
    tier1::discover_prepared_tests(
        heap,
        &image.bytecode,
        fuel_per_test,
        skip_groups,
        default_timeout_ms,
        host_mode,
    )
}

/// Executes a pre-prepared tier-2 test suite image, enforcing [`TestRunOptions`]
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
    tier1::execute_prepared_tests_with_options_tier2(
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
/// and executes all test cases on tier 2 under an explicit [`HostMode`].
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
#[expect(
    clippy::too_many_arguments,
    reason = "matches tier-0 and tier-1 test runner signatures"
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
    Ok(tier1::execute_prepared_tests_tier2(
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
