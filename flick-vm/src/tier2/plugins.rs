//! VM plugins on tier 2: their passes run on the bytecode before regions
//! compile, and a hot intrinsic becomes a function of the region calling it.

use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};

use crate::plugins::Linked;
use crate::sandbox::SandboxConfig;
use crate::tier0::{ExecutionReport, Heap, HostMode};
use crate::tier1::{self, PrepareError};

use super::{Prepared, native, region};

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
    let bytecode = Arc::new(tier1::prepare_with_plugins(program, entry, root, plugins)?);
    let failed = |what: &str, err: String| PrepareError::Unsupported {
        code: 0,
        operation: format!("tier 2 {what} compilation failed: {err}"),
        span: None,
    };
    let loops = native::CompiledLoopTable::compile_all(&bytecode)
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

/// Runs `main` of `program` on tier 2 under `sandbox`, with the passes,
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
    if let Some(report) = tier1::denied(program, entry, sandbox) {
        return Ok(report);
    }
    let image = prepare_with_plugins(program, entry, root, plugins)?;
    Ok(tier1::execute_prepared_sandboxed_tier2(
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
