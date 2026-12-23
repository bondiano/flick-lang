//! Shared VM plugin capability checks and invocation helpers.

use std::slice;
use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};
use flick_vm_core::plugins_abi::{PluginCallOutcome, PluginInvoker};
use flick_vm_core::plugins_host::PluginHostBridge;
use flick_vm_core::sandbox::{
    Capability, CapabilitySet, SandboxConfig, check_program_capabilities,
};
use flick_vm_core::{Error, ExecutionReport, Heap, ProgramOutcome, Value};

/// RAII guard binding an active VM session's [`PluginHostBridge`] to a linked
/// [`PluginInvoker`] for the duration of a run, clearing it on drop.
pub struct PluginBridgeGuard {
    plugins: Arc<dyn PluginInvoker>,
}

impl PluginBridgeGuard {
    #[must_use]
    pub fn bind(plugins: &Arc<dyn PluginInvoker>, bridge: Arc<dyn PluginHostBridge>) -> Self {
        plugins.bind_host_bridge(Some(bridge));
        Self {
            plugins: Arc::clone(plugins),
        }
    }
}

impl Drop for PluginBridgeGuard {
    fn drop(&mut self) {
        self.plugins.bind_host_bridge(None);
    }
}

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

/// Invokes a linked plugin call under `Capability::Plugins`, allowing host
/// functions to suspend cooperatively on a wakeable task.
pub fn invoke_plugin_call_async(
    capabilities: CapabilitySet,
    plugins: Option<&dyn PluginInvoker>,
    heap: &mut Heap,
    plugin: &str,
    name: &str,
    intrinsic: bool,
    args: &[Value],
) -> Result<PluginCallOutcome<Value>, Error> {
    plugin_invoker(capabilities, plugins, plugin, name)?
        .call_async(heap, plugin, name, intrinsic, args)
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
