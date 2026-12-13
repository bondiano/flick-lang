//! Concrete [`HostBridge`] entrypoints over `flick-vm-reference`.

use flick_core::ir::memory::{Name, Program};
use flick_vm_core::{Error, ExecutionReport, Heap, TestCaseResult};
use flick_vm_stdlib::HostMode;

use crate::HostBridge;

/// Runs the main apply/await protocol with an explicit [`HostBridge`].
pub fn execute_main_program_outcome_with_bridge(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    fuel: u64,
    host_mode: HostMode,
    bridge: &mut HostBridge,
) -> ExecutionReport {
    crate::install();
    flick_vm_reference::execute_main_program_outcome_with_bridge(
        heap, program, entry, fuel, host_mode, bridge,
    )
}

/// Runs the rooted main apply/await protocol with an explicit [`HostBridge`].
pub fn execute_rooted_main_program_outcome_with_bridge(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    host_mode: HostMode,
    bridge: &mut HostBridge,
) -> ExecutionReport {
    crate::install();
    flick_vm_reference::execute_rooted_main_program_outcome_with_bridge(
        heap, program, entry, root, fuel, host_mode, bridge,
    )
}

/// Runs the main apply/await protocol with optional root layer `Σ₀`, eager
/// top-level initializers, and an explicit [`HostBridge`].
#[expect(clippy::too_many_arguments, reason = "explicit host-bridge entrypoint")]
pub fn execute_main_with_bridge_and_inits(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    eager_inits: &[Name],
    fuel: u64,
    host_mode: HostMode,
    bridge: &mut HostBridge,
) -> ExecutionReport {
    crate::install();
    flick_vm_reference::execute_main_with_bridge_and_inits(
        heap,
        program,
        entry,
        root,
        eager_inits,
        fuel,
        host_mode,
        bridge,
    )
}

/// Evaluates and runs a `List Test.Test` suite with an explicit [`HostBridge`].
#[expect(
    clippy::too_many_arguments,
    reason = "explicit host-bridge test runner"
)]
pub fn execute_tests_program_with_bridge(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    seed: i32,
    fuel_per_test: u64,
    skip_groups: &[&str],
    host_mode: HostMode,
    bridge: &mut HostBridge,
) -> Result<Vec<TestCaseResult>, Error> {
    crate::install();
    flick_vm_reference::execute_tests_program_with_bridge(
        heap,
        program,
        entry,
        root,
        seed,
        fuel_per_test,
        skip_groups,
        host_mode,
        bridge,
    )
}
