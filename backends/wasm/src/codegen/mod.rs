//! Translate reachable, specialized Flick definitions into a wasm32 core module.

mod aggregate;
mod body;
mod byte_match;
mod closure;
mod convert;
mod equality;
mod failure;
mod intrinsic;
mod module;
mod no_alloc;
mod numeric;
mod optimize;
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

use std::collections::BTreeSet;
use std::{error::Error, fmt, mem, result};

use flick_backend_support::layout::PrimitiveTable;
use flick_backend_support::specialize::{
    SpecExpr, SpecExprKind, SpecializeConfig, SpecializedProgram, ValueRep, specialize,
};
use flick_ir::{Foreign, Lit, Program, Shape, Span};
pub(crate) use optimize::optimize;

/// A target limitation or invalid input at its original source location.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodegenError {
    /// The diagnostic code without its prefix.
    pub code: &'static str,
    pub span: Option<Span>,
    pub message: String,
}

impl CodegenError {
    fn at(span: Span, message: impl Into<String>) -> Self {
        Self {
            code: "P012",
            span: Some(span),
            message: message.into(),
        }
    }

    /// A `@no_alloc` the emitted code does not keep.
    fn no_alloc(span: Span, message: String) -> Self {
        Self {
            code: "T145",
            ..Self::at(span, message)
        }
    }

    /// A foreign binding this backend cannot import. Arenas and the buffer
    /// pools carved from them, a static area among them, are named: their
    /// owner registry and allocator exist only on the VM, JavaScript and Go.
    fn foreign(span: Option<Span>, item: &str, foreign: &Foreign) -> Self {
        let adapter = &foreign.adapter;
        let lends = |shape: &Shape| matches!(shape, Shape::Lent { .. });
        let message = match foreign.binding.module_export() {
            Some(("flick:rt", member))
                if member.starts_with("arena")
                    || member.starts_with("bufferPool")
                    || member == "staticArea" =>
            {
                format!(
                    "direct Wasm does not support arenas or buffer pools: `{item}` needs the vm, js or go target"
                )
            }
            Some((module, _))
                if module.starts_with("wit:")
                    && (!adapter.owned.is_empty() || adapter.shapes.iter().any(lends)) =>
            {
                format!(
                    "`{item}` lends or gives storage to its host, which an import of direct Wasm cannot do: pass `Bytes` without `owned`"
                )
            }
            _ => format!("unsupported Wasm seed foreign binding `{item}`"),
        };
        Self {
            code: "P012",
            span,
            message,
        }
    }

    fn program(message: impl Into<String>) -> Self {
        Self {
            code: "P012",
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
    let mut specialized = specialize(
        program,
        roots,
        &PrimitiveTable::target_32(),
        &SpecializeConfig::default(),
    )
    .map_err(|error| CodegenError::program(error.to_string()))?;
    for def in specialized.definitions.values_mut() {
        join_lambdas(&mut def.body);
    }
    Ok(specialized)
}

/// Gives `fun a -> fun b -> e` the code of `fun a b -> e`, so a call with all
/// its arguments builds no closure in between. A name bound twice keeps the
/// lambdas apart.
fn join_lambdas(body: &mut SpecExpr) {
    let SpecExprKind::Lambda { params, body } = &mut body.kind else {
        return;
    };
    let mut names = Vec::new();
    for param in params.iter() {
        pattern::binders(&param.pat, &mut names);
    }
    let mut names: BTreeSet<String> = names.into_iter().map(str::to_owned).collect();
    while let SpecExprKind::Lambda {
        params: inner,
        body: rest,
    } = &mut body.kind
    {
        let mut more = Vec::new();
        for param in inner.iter() {
            pattern::binders(&param.pat, &mut more);
        }
        if !more.into_iter().all(|name| names.insert(name.to_owned())) {
            return;
        }
        params.append(inner);
        let unit = SpecExpr {
            kind: SpecExprKind::Lit(Lit::Unit),
            span: rest.span,
            ty: None,
            rep: ValueRep::Boxed,
        };
        let rest = mem::replace(&mut **rest, unit);
        **body = rest;
    }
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
