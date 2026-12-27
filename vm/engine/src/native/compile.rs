//! Compiles verified Engine bytecode to native code, before a program starts
//! or while the Engine already interprets it.

use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};

use crate::{self as engine, PrepareError, Prepared as EnginePrepared, verify_bytecode};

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

/// Like [`compile_prepared`], for a run that starts now. Unless it `has_limits`,
/// functions are compiled once they are called often, on another thread, and which
/// calls run natively depends on timing. Limits meter native and interpreted work
/// differently, so with them everything is compiled first.
///
/// # Errors
/// Returns [`PrepareError`] if bytecode verification or compilation fails.
pub fn compile_to_run(
    bytecode: EnginePrepared,
    has_limits: bool,
) -> Result<Prepared, PrepareError> {
    if has_limits {
        return compile_prepared(bytecode);
    }
    compile_with(bytecode, |program| {
        Ok(CompiledRegionModule::compile_when_hot(program))
    })
}

/// Prepares `program` for `entry`, with the root service layer `root` if there is
/// one, and compiles it with [`compile_to_run`].
///
/// # Errors
/// Returns [`PrepareError`] if validation, Engine preparation or compilation fails.
pub fn prepare_to_run(
    program: &Program,
    entry: &Name,
    root: Option<&Name>,
    has_limits: bool,
) -> Result<Prepared, PrepareError> {
    let bytecode = match root {
        Some(root) => engine::prepare_rooted(program, entry, root)?,
        None => engine::prepare(program, entry)?,
    };
    compile_to_run(bytecode, has_limits)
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
