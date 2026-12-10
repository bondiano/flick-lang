//! VM plugins with native code: their passes run on the bytecode before regions
//! compile, and a hot intrinsic becomes a function of the region calling it.

use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};

use crate::engine::{self, PrepareError};
use crate::plugins::Linked;
use crate::reference::{ExecutionReport, Heap, HostMode};
use crate::sandbox::SandboxConfig;

use super::{Prepared, compiled, region};

/// Prepares `entry` (under the root layer `root`, if any), runs the passes
/// of `plugins`, and compiles loops and regions, taking in hot intrinsics.
///
/// # Errors
/// When preparation or compilation fails or a pass is refused.
pub fn prepare_with_plugins(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    plugins: &Linked,
) -> Result<Prepared, PrepareError> {
    let bytecode = Arc::new(engine::prepare_with_plugins(program, entry, root, plugins)?);
    let failed = |what: &str, err: String| PrepareError::Unsupported {
        code: 0,
        operation: format!("native {what} compilation failed: {err}"),
        span: None,
    };
    let loops = compiled::CompiledLoopTable::compile_all(&bytecode)
        .map_err(|err| failed("native loop", err))?;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    let regions =
        region::CompiledRegionModule::compile_with_hot(&bytecode, &plugins.plugins().hot());
    #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
    let regions = region::CompiledRegionModule::compile_all(&bytecode);
    let regions = regions.map_err(|err| failed("pure region", err))?;
    Ok(Prepared {
        bytecode,
        loops: Arc::new(loops),
        regions: Arc::new(regions),
    })
}

/// Runs `main` of `program` with native code under `sandbox`, with the passes,
/// functions and hot intrinsics of `plugins`.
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
    if let Some(report) = engine::denied(program, entry, sandbox) {
        return Ok(report);
    }
    let image = prepare_with_plugins(program, entry, root, plugins)?;
    Ok(engine::execute_prepared_sandboxed_native(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        Vec::new(),
        host_mode,
        Vec::new(),
        true,
        None,
        sandbox,
        Some(plugins),
    ))
}
