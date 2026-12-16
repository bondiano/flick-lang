//! Native region compilation and execution helpers for linked VM plugins.

use std::sync::Arc;

use flick_vm_core::plugins_abi::PluginInvoker;
use flick_vm_core::sandbox::SandboxConfig;
use flick_vm_core::{ExecutionReport, Heap};
use flick_vm_stdlib::{ConsoleSink, HostMode};

use crate::{self as engine, PrepareError, Prepared as EnginePrepared};

use super::{Prepared, compiled, region};

/// Compiles loops and regions for a plugin-prepared `bytecode` image, splicing
/// validated hot plugin intrinsics when `native-regions` is active.
pub fn compile_prepared_with_hot(
    bytecode: EnginePrepared,
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))] hot: &region::hot::HotSet,
) -> Result<Prepared, PrepareError> {
    let bytecode = Arc::new(bytecode);
    let failed = |what: &str, err: String| PrepareError::Unsupported {
        code: 0,
        operation: format!("native {what} compilation failed: {err}"),
        span: None,
    };
    let loops = compiled::CompiledLoopTable::compile_all(&bytecode)
        .map_err(|err| failed("native loop", err))?;
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    let regions = region::CompiledRegionModule::compile_with_hot(&bytecode, hot);
    #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
    let regions = region::CompiledRegionModule::compile_all(&bytecode);
    let regions = regions.map_err(|err| failed("pure region", err))?;
    Ok(Prepared {
        bytecode,
        loops: Arc::new(loops),
        regions: Arc::new(regions),
    })
}

/// Runs an already-prepared native `image` with linked VM plugins under `sandbox`.
pub fn execute_prepared_main_with_plugins(
    heap: &mut Heap,
    image: &Prepared,
    host_mode: HostMode,
    sandbox: &SandboxConfig,
    plugins: &Arc<dyn PluginInvoker>,
    program_args: Vec<String>,
    console_sink: Option<&mut (dyn ConsoleSink + 'static)>,
) -> ExecutionReport {
    engine::execute_prepared_sandboxed_native(
        heap,
        &image.bytecode,
        &image.loops,
        &image.regions,
        Vec::new(),
        host_mode,
        program_args,
        true,
        console_sink,
        sandbox,
        Some(plugins),
    )
}
