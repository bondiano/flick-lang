//! Translate reachable, specialized Flick definitions into a wasm32 core module.

mod aggregate;
mod body;
mod closure;
mod convert;
mod equality;
mod failure;
mod intrinsic;
mod module;
mod numeric;
mod owned_fields;
mod ownership;
mod ownership_plan;
mod pattern;
mod records;
mod runtime;
mod show;
mod storage;
mod variants;

#[cfg(test)]
mod tests;

mod text;

use std::{error::Error, fmt, result};

use flick_backend_support::layout::PrimitiveTable;
use flick_backend_support::specialize::{SpecializeConfig, SpecializedProgram, specialize};
use flick_ir::{Program, Span};

/// A target limitation or invalid input at its original source location.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodegenError {
    pub span: Option<Span>,
    pub message: String,
}

impl CodegenError {
    fn at(span: Span, message: impl Into<String>) -> Self {
        Self {
            span: Some(span),
            message: message.into(),
        }
    }

    /// A foreign binding this backend cannot import. Arenas and the buffer
    /// pools carved from them, a static area among them, are named: their
    /// owner registry and allocator exist only on the VM, JavaScript and Go.
    fn foreign(span: Option<Span>, item: &str, export: Option<(&str, &str)>) -> Self {
        let message = match export {
            Some(("flick:rt", member))
                if member.starts_with("arena")
                    || member.starts_with("bufferPool")
                    || member == "staticArea" =>
            {
                format!(
                    "direct Wasm does not support arenas or buffer pools: `{item}` needs the vm, js or go target"
                )
            }
            _ => format!("unsupported Wasm seed foreign binding `{item}`"),
        };
        Self { span, message }
    }

    fn program(message: impl Into<String>) -> Self {
        Self {
            span: None,
            message: message.into(),
        }
    }
}

impl fmt::Display for CodegenError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.message)
    }
}

impl Error for CodegenError {}

type Result<T> = result::Result<T, CodegenError>;

fn specialized(program: &Program, roots: &[(String, String)]) -> Result<SpecializedProgram> {
    specialize(
        program,
        roots,
        &PrimitiveTable::target_32(),
        &SpecializeConfig::default(),
    )
    .map_err(|error| CodegenError::program(error.to_string()))
}

/// Check every reachable definition using the same lowering rules as the emitter.
pub fn check(program: &Program, roots: &[(String, String)]) -> Result<()> {
    let program = storage::for_layout(program);
    let specialized = specialized(&program, roots)?;
    module::Generator::build(&program, &specialized).map(drop)
}

/// Emit a core module with each selected root exported as `Module.name`.
pub fn emit(program: &Program, roots: &[(String, String)]) -> Result<Vec<u8>> {
    let program = storage::for_layout(program);
    let specialized = specialized(&program, roots)?;
    module::Generator::build(&program, &specialized)?.encode()
}
