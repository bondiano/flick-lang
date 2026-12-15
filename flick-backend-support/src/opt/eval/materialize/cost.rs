//! Cost accounting, UTF-16 validation, and profitability checks for value
//! materialization.

#[cfg(feature = "typed-ir")]
use flick_ir::IrType;
use flick_ir::{Expr, ExprKind, Lit, Pat, TypeRef};

use super::{MatAcc, Materialized};
use crate::opt::eval::value::{Value, bigint_byte_len, each_expr_pat, walk_pat};
use crate::opt::eval::{EvalConfig, StopReason};

/// Cost summary of an existing IR expression, computed iteratively (no host recursion).
#[derive(Debug, Clone, Copy)]
pub struct ExprCost {
    pub nodes: u32,
    pub bytes: u32,
}

#[cfg(not(feature = "typed-ir"))]
pub(super) fn has_type_var(_ty: &TypeRef) -> bool {
    false
}

#[cfg(feature = "typed-ir")]
pub(super) fn has_type_var(ty: &TypeRef) -> bool {
    let mut stack = vec![ty];
    while let Some(t) = stack.pop() {
        if matches!(&**t, IrType::Var(_)) {
            return true;
        }
        t.each_child(&mut |child| stack.push(child));
    }
    false
}

/// Iteratively computes node count and literal payload bytes of `expr`.
pub fn expr_cost(expr: &Expr) -> ExprCost {
    let mut nodes: u32 = 0;
    let mut bytes: u32 = 0;
    let mut stack: Vec<&Expr> = vec![expr];
    while let Some(e) = stack.pop() {
        nodes = nodes.saturating_add(1);
        match &e.kind {
            ExprKind::Lit(Lit::String(s) | Lit::BigInt(s)) => {
                bytes = bytes.saturating_add(u32::try_from(s.len()).unwrap_or(u32::MAX));
            }
            ExprKind::Lit(Lit::Float(_) | Lit::Int64(_) | Lit::UInt64(_)) => {
                bytes = bytes.saturating_add(8);
            }
            ExprKind::Lit(Lit::Int(_) | Lit::UInt32(_) | Lit::Float32(_)) => {
                bytes = bytes.saturating_add(4);
            }
            ExprKind::Lit(Lit::Int16(_) | Lit::UInt16(_)) => bytes = bytes.saturating_add(2),
            ExprKind::Lit(Lit::Bool(_) | Lit::Int8(_) | Lit::UInt8(_)) => {
                bytes = bytes.saturating_add(1);
            }
            _ => {}
        }
        each_expr_pat(e, false, &mut |pat| {
            nodes = nodes.saturating_add(pat_nodes(pat));
        });
        e.each_child(&mut |child| stack.push(child));
    }
    ExprCost { nodes, bytes }
}

/// Validates UTF-16 code units, computes their exact UTF-8 byte length, and
/// optionally appends decoded characters into `out` (avoiding `String::from_utf16`
/// stdlib iterator monomorphization in browser WASM).
pub(in crate::opt::eval) fn decode_utf16(
    units: &[u16],
    mut out: Option<&mut String>,
) -> Result<u32, StopReason> {
    let mut len = 0_u32;
    let mut i = 0;
    while i < units.len() {
        let u = units[i];
        let cp = if (0xD800..=0xDBFF).contains(&u) {
            let Some(&low) = units.get(i + 1) else {
                return Err(StopReason::Unmaterializable);
            };
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err(StopReason::Unmaterializable);
            }
            i += 2;
            0x10000 + ((u32::from(u - 0xD800) << 10) | u32::from(low - 0xDC00))
        } else if (0xDC00..=0xDFFF).contains(&u) {
            return Err(StopReason::Unmaterializable);
        } else {
            i += 1;
            u32::from(u)
        };
        let Some(ch) = char::from_u32(cp) else {
            return Err(StopReason::Unmaterializable);
        };
        len = len.saturating_add(u32::try_from(ch.len_utf8()).unwrap_or(4));
        if let Some(buf) = out.as_deref_mut() {
            buf.push(ch);
        }
    }
    Ok(len)
}

fn pat_nodes(root: &Pat) -> u32 {
    let mut nodes: u32 = 0;
    walk_pat(root, &mut |pat| {
        if !matches!(pat, Pat::Wild | Pat::Bind(_)) {
            nodes = nodes.saturating_add(1);
        }
    });
    nodes
}

/// Decides whether replacing `orig` with `mat` is profitable under `config`,
/// crediting `removed_def_nodes` when eliminating the call also removes a
/// single-use private top-level definition.
pub fn check_profitability(
    orig: ExprCost,
    mat: &Materialized,
    removed_def_nodes: u32,
    config: &EvalConfig,
) -> Result<(), StopReason> {
    let allowed_nodes = orig
        .nodes
        .saturating_add(removed_def_nodes.min(config.max_materialized_nodes))
        .saturating_add(config.max_residual_node_growth);
    let allowed_bytes = orig.bytes.saturating_add(config.max_residual_byte_growth);
    if mat.nodes > allowed_nodes
        || mat.nodes > config.max_materialized_nodes
        || mat.bytes > allowed_bytes
        || mat.bytes > config.max_materialized_bytes
    {
        return Err(StopReason::ResidualGrowth);
    }
    Ok(())
}

pub(super) fn materialize_scalar(
    val: &Value<'_>,
    acc: &mut MatAcc,
) -> Result<Option<Lit>, StopReason> {
    let lit = match val {
        Value::Unit => {
            acc.charge(1, 0)?;
            Lit::Unit
        }
        Value::Bool(b) => {
            acc.charge(1, 1)?;
            Lit::Bool(*b)
        }
        Value::Int(n) => {
            acc.charge(1, 4)?;
            Lit::Int(*n)
        }
        Value::Int8(n) => {
            acc.charge(1, 1)?;
            Lit::Int8(*n)
        }
        Value::Int16(n) => {
            acc.charge(1, 2)?;
            Lit::Int16(*n)
        }
        Value::Int64(n) => {
            acc.charge(1, 8)?;
            Lit::Int64(*n)
        }
        Value::UInt8(n) => {
            acc.charge(1, 1)?;
            Lit::UInt8(*n)
        }
        Value::UInt16(n) => {
            acc.charge(1, 2)?;
            Lit::UInt16(*n)
        }
        Value::UInt32(n) => {
            acc.charge(1, 4)?;
            Lit::UInt32(*n)
        }
        Value::UInt64(n) => {
            acc.charge(1, 8)?;
            Lit::UInt64(*n)
        }
        Value::Float(x) => {
            acc.charge(1, 8)?;
            Lit::Float(*x)
        }
        Value::Float32(x) => {
            acc.charge(1, 4)?;
            Lit::Float32(*x)
        }
        Value::BigInt(n) => {
            acc.charge(1, bigint_byte_len(*n))?;
            Lit::BigInt(n.to_string())
        }
        Value::String(s) => {
            acc.charge(1, u32::try_from(s.len()).unwrap_or(u32::MAX))?;
            Lit::String((**s).to_owned())
        }
        Value::Utf16(units) => {
            // Validate UTF-16 and sum exact UTF-8 byte length without
            // allocating, preserving `Unmaterializable` for lone surrogates
            // while enforcing `max_nodes`/`max_bytes` before allocation.
            let utf8_len = decode_utf16(units, None)?;
            acc.charge(1, utf8_len)?;
            let mut decoded = String::with_capacity(utf8_len as usize);
            let _ = decode_utf16(units, Some(&mut decoded))?;
            Lit::String(decoded)
        }
        _ => return Ok(None),
    };
    Ok(Some(lit))
}
