//! VM plugins on tier 1: preparation runs their passes, and a plugin call
//! crosses into the component.

use std::slice;

use flick_core::ir::memory::{Name, Program};

use crate::plugins::{Linked, apply_passes};
use crate::sandbox::{Capability, SandboxConfig, SandboxError, check_program_capabilities};
use crate::tier0::{Error, ExecutionReport, Heap, HostMode, ProgramOutcome};

use super::machine::Machine;
use super::machine_sandbox::execute_prepared_sandboxed;
use super::opcode::{PrepareError, Prepared};
use super::prepare::{prepare, prepare_rooted};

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

/// Prepares `entry` (under the root layer `root`, if any) and runs the
/// preparation passes of `plugins` on the bytecode.
///
/// # Errors
/// When preparation fails or a pass is refused, naming its plugin.
pub fn prepare_with_plugins(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    plugins: &Linked,
) -> Result<Prepared, PrepareError> {
    let prepared = match root {
        Some(root) => prepare_rooted(program, entry, root)?,
        None => prepare(program, entry)?,
    };
    apply_passes(prepared, plugins).map_err(PrepareError::Plugin)
}

/// The program's capabilities, checked before it is prepared.
pub(crate) fn denied(
    program: &Program,
    entry: &Name,
    sandbox: &SandboxConfig,
) -> Option<ExecutionReport> {
    let error =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
            .err()?;
    let error = match error {
        SandboxError::CapabilityDenied {
            capability,
            binding,
            ..
        } => Error::CapabilityDenied {
            capability,
            binding,
        },
        other => Error::VerificationFailed(other.to_string()),
    };
    Some(ExecutionReport {
        outcome: ProgramOutcome::Fault(error),
        stdout: String::new(),
        stderr: String::new(),
    })
}

/// Runs `main` of `program` on tier 1 under `sandbox`, with the passes and
/// functions of `plugins`.
///
/// # Errors
/// When preparation fails or a pass is refused.
pub fn execute_main_with_plugins(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
    plugins: &Linked,
) -> Result<ExecutionReport, PrepareError> {
    if let Some(report) = denied(program, entry, sandbox) {
        return Ok(report);
    }
    let image = prepare_with_plugins(program, entry, root, plugins)?;
    Ok(execute_prepared_sandboxed(
        heap,
        &image,
        None,
        Vec::new(),
        host_mode,
        Vec::new(),
        true,
        None,
        sandbox,
        Some(plugins),
    ))
}
