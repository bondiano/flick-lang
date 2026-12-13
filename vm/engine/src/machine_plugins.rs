//! VM plugins on the Engine: invokes linked plugin functions via
//! [`flick_vm_core::plugins_abi::PluginInvoker`] without depending on Wasmtime
//! or the component loader.

use std::slice;
use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};
use flick_vm_core::plugins_abi::PluginInvoker;
use flick_vm_core::sandbox::{Capability, SandboxConfig, check_program_capabilities};
use flick_vm_core::{Error, ExecutionReport, Heap, ProgramOutcome};
use flick_vm_stdlib::HostMode;

use super::machine::Machine;
use super::machine_sandbox::execute_prepared_sandboxed;
use super::opcode::{PrepareError, PrepareOpts, Prepared};
use super::prepare::prepare_inner;

impl Machine<'_, '_> {
    pub(super) fn exec_plugin(
        &mut self,
        dst: usize,
        plugin: &str,
        name: &str,
        intrinsic: bool,
        args: &[usize],
    ) -> Result<(), Error> {
        if !self.sandbox.capabilities.contains(Capability::Plugins) {
            return Err(Error::CapabilityDenied {
                capability: Capability::Plugins,
                binding: format!("plugin:{plugin} {name}"),
            });
        }
        self.stage_slots(args)?;
        let plugins = self
            .plugins
            .as_ref()
            .ok_or_else(|| Error::Plugin(format!("`{plugin}` is not linked to this run")))?;
        let value = plugins.call(self.heap, plugin, name, intrinsic, &self.scratch)?;
        self.finish_primitive(dst, value)
    }
}

/// Prepares `entry` (under the root layer `root`, if any) with plugin calls
/// permitted, before the facade runs plugin preparation passes.
pub fn prepare_for_plugins(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
) -> Result<Prepared, PrepareError> {
    prepare_inner(program, entry, root, PrepareOpts::all(), true, true)
}

/// Checks the program's capabilities before preparation and returns a fault report if denied.
pub fn denied(program: &Program, entry: &Name, sandbox: &SandboxConfig) -> Option<ExecutionReport> {
    let error =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
            .err()?;
    Some(ExecutionReport {
        outcome: ProgramOutcome::Fault(Error::CapabilityDenied {
            capability: error.capability,
            binding: error.binding,
        }),
        stdout: String::new(),
        stderr: String::new(),
    })
}

/// Runs an already-prepared `image` (after plugin preparation passes) on the
/// Engine under `sandbox` with `plugins`.
pub fn execute_prepared_main_with_plugins(
    heap: &mut Heap,
    image: &Prepared,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
    plugins: &Arc<dyn PluginInvoker>,
) -> ExecutionReport {
    execute_prepared_sandboxed(
        heap,
        image,
        None,
        Vec::new(),
        host_mode,
        Vec::new(),
        true,
        None,
        sandbox,
        Some(plugins),
    )
}
