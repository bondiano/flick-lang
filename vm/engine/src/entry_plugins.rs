//! Engine plugin execution entrypoints (`vm-plugins` feature).

use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};
use flick_vm_core::plugins_abi::PluginInvoker;
use flick_vm_core::sandbox::SandboxConfig;
use flick_vm_core::{ExecutionReport, Heap};
use flick_vm_kernel::plugins::denied_report;
use flick_vm_stdlib::{ConsoleSink, HostMode, HostServices};

use super::entry_sandbox::execute_prepared_sandboxed_with_services;
use super::opcode::{PrepareError, PrepareOpts, Prepared};
use super::prepare::prepare_inner;

/// Prepares `entry` (under the root layer `root`, if any) with plugin calls
/// permitted, before the facade runs plugin preparation passes.
pub fn prepare_for_plugins(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
) -> Result<Prepared, PrepareError> {
    prepare_inner(program, entry, root, PrepareOpts::all(), true, true)
}

/// Checks the program's capabilities before preparation and returns a fault
/// report if denied.
pub fn denied(program: &Program, entry: &Name, sandbox: &SandboxConfig) -> Option<ExecutionReport> {
    denied_report(program, entry, sandbox)
}

/// Runs an already-prepared `image` (after plugin preparation passes) on the
/// Engine under `sandbox` with `plugins`.
pub fn execute_prepared_main_with_plugins(
    heap: &mut Heap,
    image: &Prepared,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
    plugins: &Arc<dyn PluginInvoker>,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> ExecutionReport {
    execute_prepared_sandboxed_with_services(
        heap,
        image,
        None,
        Vec::new(),
        host_mode,
        None,
        program_args,
        true,
        console_sink,
        sandbox,
        Some(plugins),
    )
}

/// Runs an already-prepared `image` on the Engine with caller-configured
/// [`HostServices`] (allowing embedders and tests to pre-wire window/input
/// bridges and wake hubs).
#[expect(clippy::too_many_arguments, reason = "plugin execution entrypoint")]
pub fn execute_prepared_main_with_plugins_and_services(
    heap: &mut Heap,
    image: &Prepared,
    host_mode: HostMode,
    host_services: HostServices,
    sandbox: &SandboxConfig,
    plugins: &Arc<dyn PluginInvoker>,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> ExecutionReport {
    execute_prepared_sandboxed_with_services(
        heap,
        image,
        None,
        Vec::new(),
        host_mode,
        Some(host_services),
        program_args,
        true,
        console_sink,
        sandbox,
        Some(plugins),
    )
}
