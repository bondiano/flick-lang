//! Instrumented sandboxed execution entrypoint for native code (`--stats-json`).

use std::slice;

use flick_core::ir::memory::{Name, Program};

use crate::engine::{self, PrepareError, RunStats};
use crate::reference::{Error, ExecutionReport, Heap, HostMode, ProgramOutcome};
use crate::sandbox::{SandboxConfig, SandboxError, check_program_capabilities};
use crate::stdlib::ConsoleSink;

use super::{prepare, prepare_rooted};

/// Prepares and executes `entry` (with optional `root` layer) using the `main`
/// protocol with native code under `sandbox`, streaming console writes to `console_sink`
/// and returning deterministic [`RunStats`].
///
/// # Errors
/// Returns [`PrepareError`] if preparation fails.
#[expect(
    clippy::too_many_arguments,
    reason = "public sandboxed measured execution entrypoint"
)]
pub fn execute_sandboxed_main_program_outcome_with_sink_measured(
    heap: &mut Heap,
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    host_mode: HostMode,
    program_args: Vec<String>,
    console_sink: &mut (dyn ConsoleSink + 'static),
    sandbox: &SandboxConfig,
) -> Result<(ExecutionReport, RunStats), PrepareError> {
    if let Err(err) =
        check_program_capabilities(program, Some(slice::from_ref(entry)), sandbox.capabilities)
    {
        let vm_err = match err {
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
        return Ok((
            ExecutionReport {
                outcome: ProgramOutcome::Fault(vm_err),
                stdout: String::new(),
                stderr: String::new(),
            },
            RunStats::from_heap_only("engine", true, heap.stats()),
        ));
    }
    let image = match root {
        Some(root_name) => prepare_rooted(program, entry, root_name)?,
        None => prepare(program, entry)?,
    };
    Ok(engine::execute_prepared_sandboxed_native_measured(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        Vec::new(),
        host_mode,
        program_args,
        true,
        Some(console_sink),
        sandbox,
        None,
    ))
}
