//! Shared VM plugin capability checks and invocation helpers.

use std::slice;

use flick_core::ir::memory::{Name, Program};
use flick_vm_core::plugins_abi::PluginInvoker;
use flick_vm_core::sandbox::{
    Capability, CapabilitySet, SandboxConfig, check_program_capabilities,
};
use flick_vm_core::{Error, ExecutionReport, Heap, ProgramOutcome, Value};

/// Checks the program's capabilities before preparation and returns a fault
/// report if denied.
pub fn denied_report(
    program: &Program,
    entry: &Name,
    sandbox: &SandboxConfig,
) -> Option<ExecutionReport> {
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

/// Invokes a linked plugin call under `Capability::Plugins`.
pub fn invoke_plugin_call(
    capabilities: CapabilitySet,
    plugins: Option<&dyn PluginInvoker>,
    heap: &mut Heap,
    plugin: &str,
    name: &str,
    intrinsic: bool,
    args: &[Value],
) -> Result<Value, Error> {
    plugin_invoker(capabilities, plugins, plugin, name)?.call(heap, plugin, name, intrinsic, args)
}

/// The invoker of a call of `name` of `plugin`, under `Capability::Plugins`.
pub fn plugin_invoker<'a>(
    capabilities: CapabilitySet,
    plugins: Option<&'a dyn PluginInvoker>,
    plugin: &str,
    name: &str,
) -> Result<&'a dyn PluginInvoker, Error> {
    if !capabilities.contains(Capability::Plugins) {
        return Err(Error::CapabilityDenied {
            capability: Capability::Plugins,
            binding: format!("plugin:{plugin} {name}"),
        });
    }
    plugins.ok_or_else(|| Error::Plugin(format!("`{plugin}` is not linked to this run")))
}
