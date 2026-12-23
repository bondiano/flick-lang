//! Compiles verified Engine bytecode to native code, before a program starts
//! or while the Engine already interprets it.

use std::sync::Arc;

use crate::{PrepareError, Prepared as EnginePrepared, verify_bytecode};

use super::Prepared;
use super::compiled::CompiledLoopTable;
use super::region::CompiledRegionModule;

/// Verifies an existing Engine [`EnginePrepared`] image and compiles eligible integer loops once.
///
/// # Errors
/// Returns [`PrepareError`] if bytecode verification or Cranelift loop compilation fails.
pub fn compile_prepared(bytecode: EnginePrepared) -> Result<Prepared, PrepareError> {
    compile_with(bytecode, CompiledRegionModule::compile_all)
}

/// Like [`compile_prepared`], but compiles the pure regions on another thread,
/// so a program starts on the Engine at once and enters them when they are
/// ready. The bytecode and the region module are verified before this returns.
///
/// Which calls run natively then depends on timing: use it only for a run
/// without resource limits and counters.
///
/// # Errors
/// Returns [`PrepareError`] if bytecode verification, loop compilation or region encoding fails.
pub fn compile_prepared_in_background(bytecode: EnginePrepared) -> Result<Prepared, PrepareError> {
    compile_with(bytecode, CompiledRegionModule::compile_in_background)
}

fn compile_with(
    bytecode: EnginePrepared,
    compile_regions: impl FnOnce(&Arc<EnginePrepared>) -> Result<CompiledRegionModule, String>,
) -> Result<Prepared, PrepareError> {
    if let Err(err) = verify_bytecode(&bytecode) {
        return Err(PrepareError::Unsupported {
            code: 0,
            operation: format!("bytecode verification failed: {err}"),
            span: None,
        });
    }
    let bytecode = Arc::new(bytecode);
    let loops =
        CompiledLoopTable::compile_all(&bytecode).map_err(|err| PrepareError::Unsupported {
            code: 0,
            operation: format!("native loop compilation failed: {err}"),
            span: None,
        })?;
    let regions = compile_regions(&bytecode).map_err(|err| PrepareError::Unsupported {
        code: 0,
        operation: format!("native pure region compilation failed: {err}"),
        span: None,
    })?;
    Ok(Prepared {
        bytecode,
        loops: Arc::new(loops),
        regions: Arc::new(regions),
    })
}
