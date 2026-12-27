//! Compiles verified Engine bytecode to native code, before a program starts
//! or while the Engine already interprets it.

use std::sync::Arc;

use crate::{PrepareError, Prepared as EnginePrepared, verify_bytecode};

use super::Prepared;
#[cfg(feature = "wasm-region-emit")]
use super::backend::RegionBackend;
use super::compiled::CompiledLoopTable;
use super::region::CompiledRegionModule;

/// Verifies an existing Engine [`EnginePrepared`] image and compiles eligible integer loops once.
///
/// # Errors
/// Returns [`PrepareError`] if bytecode verification or Cranelift loop compilation fails.
pub fn compile_prepared(bytecode: EnginePrepared) -> Result<Prepared, PrepareError> {
    compile_with(bytecode, CompiledRegionModule::compile_all)
}

/// Verifies `bytecode` and compiles loops and pure regions through an explicit
/// [`RegionBackend`] without altering the process-wide default backend.
///
/// If compilation fails in `backend`, callers requesting graceful interpreter
/// fallback can use [`compile_prepared_best_effort_with_backend`].
///
/// # Errors
/// Returns [`PrepareError`] if bytecode verification or backend compilation fails.
#[cfg(feature = "wasm-region-emit")]
pub fn compile_prepared_with_backend(
    bytecode: EnginePrepared,
    backend: Arc<dyn RegionBackend>,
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
        CompiledLoopTable::compile_all_with_backend(&bytecode, &backend).map_err(|err| {
            PrepareError::Unsupported {
                code: 0,
                operation: format!("native loop compilation failed: {err}"),
                span: None,
            }
        })?;
    let regions =
        CompiledRegionModule::compile_all_with_backend(&bytecode, backend).map_err(|err| {
            PrepareError::Unsupported {
                code: 0,
                operation: format!("native pure region compilation failed: {err}"),
                span: None,
            }
        })?;
    Ok(Prepared {
        bytecode,
        loops: Arc::new(loops),
        regions: Arc::new(regions),
    })
}

/// Verifies `bytecode` and compiles via `backend`, falling back seamlessly to
/// interpreted Engine bytecode whenever loop or region compilation fails.
///
/// # Errors
/// Returns [`PrepareError`] only if bytecode verification itself fails.
#[cfg(feature = "wasm-region-emit")]
pub fn compile_prepared_best_effort_with_backend(
    bytecode: EnginePrepared,
    backend: Arc<dyn RegionBackend>,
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
        CompiledLoopTable::compile_all_with_backend(&bytecode, &backend).unwrap_or_default();
    let regions =
        CompiledRegionModule::compile_all_with_backend(&bytecode, backend).unwrap_or_default();
    Ok(Prepared {
        bytecode,
        loops: Arc::new(loops),
        regions: Arc::new(regions),
    })
}

/// Like [`compile_prepared`], but the program starts on the Engine at once, and
/// the functions that run often are compiled meanwhile. The bytecode is verified
/// before this returns.
///
/// Which calls run natively then depends on timing: use it only for a run
/// without resource limits and counters.
///
/// # Errors
/// Returns [`PrepareError`] if bytecode verification or loop compilation fails.
pub fn compile_prepared_in_background(bytecode: EnginePrepared) -> Result<Prepared, PrepareError> {
    compile_with(bytecode, |program| {
        Ok(CompiledRegionModule::compile_when_hot(program))
    })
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
