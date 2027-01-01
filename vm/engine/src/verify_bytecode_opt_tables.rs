//! Verification of `#981` pool, specialization, and scalar-template tables.

use std::collections::BTreeSet;

use crate::machine_scalar_handlers::{MAX_SCALAR_SLOTS, ScalarSrc, UnfoldedScalarOp};
use crate::opcode::{PoolNodeKind, PoolVal, Prepared};
use crate::opt_synth::MAX_SYNTH_FUNCTIONS;
use crate::verify_bytecode::BytecodeVerifyError;

fn check_scalar_reg(label: &str, r: u8) -> Result<(), BytecodeVerifyError> {
    if usize::from(r) >= MAX_SCALAR_SLOTS {
        return Err(BytecodeVerifyError::module(format!(
            "{label}: scalar register {r} out of bounds (max {MAX_SCALAR_SLOTS})"
        )));
    }
    Ok(())
}

fn check_scalar_src(label: &str, src: ScalarSrc) -> Result<(), BytecodeVerifyError> {
    if let ScalarSrc::Reg(r) = src {
        check_scalar_reg(label, r)?;
    }
    Ok(())
}

fn verify_scalar_ops(
    label: &str,
    arg_regs: &[u8],
    ops: &[UnfoldedScalarOp],
) -> Result<(), BytecodeVerifyError> {
    for &r in arg_regs {
        check_scalar_reg(label, r)?;
    }
    let len = ops.len();
    for (pc, op) in ops.iter().enumerate() {
        let check_fwd = |t: u8| -> Result<(), BytecodeVerifyError> {
            let tu = usize::from(t);
            if tu <= pc || tu >= len {
                return Err(BytecodeVerifyError::module(format!(
                    "{label}[{pc}]: scalar jump target {tu} must be in {}..{len}",
                    pc + 1
                )));
            }
            Ok(())
        };
        match *op {
            UnfoldedScalarOp::Const { dst, .. } | UnfoldedScalarOp::LoadCapture { dst, .. } => {
                check_scalar_reg(label, dst)?;
            }
            UnfoldedScalarOp::Copy { dst, src }
            | UnfoldedScalarOp::IntNeg { dst, src }
            | UnfoldedScalarOp::BoolNot { dst, src } => {
                check_scalar_reg(label, dst)?;
                check_scalar_reg(label, src)?;
            }
            UnfoldedScalarOp::IntArith {
                dst, left, right, ..
            }
            | UnfoldedScalarOp::IntCmp {
                dst, left, right, ..
            } => {
                check_scalar_reg(label, dst)?;
                check_scalar_src(label, left)?;
                check_scalar_src(label, right)?;
            }
            UnfoldedScalarOp::IntUnsafeDivRem {
                dst, left, right, ..
            }
            | UnfoldedScalarOp::BoolBin {
                dst, left, right, ..
            } => {
                check_scalar_reg(label, dst)?;
                check_scalar_reg(label, left)?;
                check_scalar_reg(label, right)?;
            }
            UnfoldedScalarOp::Jump { target } => check_fwd(target)?,
            UnfoldedScalarOp::Branch {
                cond,
                then_pc,
                else_pc,
            } => {
                check_scalar_reg(label, cond)?;
                check_fwd(then_pc)?;
                check_fwd(else_pc)?;
            }
            UnfoldedScalarOp::CmpBranch {
                left,
                right,
                then_pc,
                else_pc,
                ..
            } => {
                check_scalar_src(label, left)?;
                check_scalar_src(label, right)?;
                check_fwd(then_pc)?;
                check_fwd(else_pc)?;
            }
            UnfoldedScalarOp::RetInt { src } => check_scalar_reg(label, src)?,
            UnfoldedScalarOp::Bail => {}
        }
    }
    Ok(())
}

fn verify_spec_origins(prepared: &Prepared) -> Result<(), BytecodeVerifyError> {
    let fn_count = prepared.functions.len();
    if prepared.spec_origins.len() > MAX_SYNTH_FUNCTIONS {
        return Err(BytecodeVerifyError::module(format!(
            "synthesized function count {} exceeds MAX_SYNTH_FUNCTIONS ({MAX_SYNTH_FUNCTIONS})",
            prepared.spec_origins.len()
        )));
    }
    for (&spec_code, &origin_code) in &prepared.spec_origins {
        if spec_code >= fn_count || origin_code >= fn_count {
            return Err(BytecodeVerifyError::module(format!(
                "spec_origins[{spec_code}] = {origin_code} out of bounds (functions: {fn_count})"
            )));
        }
    }
    Ok(())
}

pub(super) fn verify_opt_tables(prepared: &Prepared) -> Result<(), BytecodeVerifyError> {
    if prepared.dictionary_label_ids.len() != prepared.dictionary_fields.len() {
        return Err(BytecodeVerifyError::module(format!(
            "dictionary_label_ids length ({}) does not match dictionary_fields length ({})",
            prepared.dictionary_label_ids.len(),
            prepared.dictionary_fields.len()
        )));
    }
    for (idx, (name, id)) in prepared
        .dictionary_fields
        .iter()
        .zip(&prepared.dictionary_label_ids)
        .enumerate()
    {
        if id != name {
            return Err(BytecodeVerifyError::module(format!(
                "dictionary_label_ids[{idx}] does not match dictionary_fields[{idx}] (`{name}`)"
            )));
        }
    }

    let fn_count = prepared.functions.len();
    verify_spec_origins(prepared)?;
    for (&arm_code, tpl) in &prepared.scalar_arms {
        if arm_code >= fn_count {
            return Err(BytecodeVerifyError::module(format!(
                "scalar_arms[{arm_code}] out of bounds (functions: {fn_count})"
            )));
        }
        for &(g_idx, init_code) in &tpl.guard_globals {
            if g_idx >= prepared.globals.len() || init_code >= fn_count {
                return Err(BytecodeVerifyError::module(format!(
                    "scalar_arms[{arm_code}] guard ({g_idx}, {init_code}) out of bounds"
                )));
            }
        }
        verify_scalar_ops(
            &format!("scalar_arms[{arm_code}]"),
            &[tpl.arg_reg],
            &tpl.ops,
        )?;
        let is_folded = |op: &UnfoldedScalarOp| match op {
            UnfoldedScalarOp::LoadCapture { cap_idx, .. } => tpl.used_captures.contains(cap_idx),
            _ => true,
        };
        if !tpl.ops.iter().all(is_folded) {
            return Err(BytecodeVerifyError::module(format!(
                "scalar_arms[{arm_code}] loads a capture that it does not list"
            )));
        }
    }
    for (&callee_code, tpl) in &prepared.scalar_try_callees {
        if callee_code >= fn_count {
            return Err(BytecodeVerifyError::module(format!(
                "scalar_try_callees[{callee_code}] out of bounds (functions: {fn_count})"
            )));
        }
        for &(g_idx, init_code) in &tpl.guard_globals {
            if g_idx >= prepared.globals.len() || init_code >= fn_count {
                return Err(BytecodeVerifyError::module(format!(
                    "scalar_try_callees[{callee_code}] guard ({g_idx}, {init_code}) out of bounds"
                )));
            }
        }
        verify_scalar_ops(
            &format!("scalar_try_callees[{callee_code}]"),
            &tpl.arg_regs,
            &tpl.ops,
        )?;
    }
    for (&arm_code, guards) in &prepared.pure_unit_arms {
        if arm_code >= fn_count {
            return Err(BytecodeVerifyError::module(format!(
                "pure_unit_arms[{arm_code}] out of bounds (functions: {fn_count})"
            )));
        }
        for &(g_idx, init_code) in guards {
            if g_idx >= prepared.globals.len() || init_code >= fn_count {
                return Err(BytecodeVerifyError::module(format!(
                    "pure_unit_arms[{arm_code}] guard ({g_idx}, {init_code}) out of bounds"
                )));
            }
        }
    }
    verify_binary_closures(prepared, fn_count)?;
    for (pool_id, entry) in prepared.dict_pool.iter().enumerate() {
        for &(g_idx, init_code) in &entry.guard_globals {
            if g_idx >= prepared.globals.len() {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] guard global {g_idx} out of bounds"
                )));
            }
            if init_code >= fn_count {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] guard init fn#{init_code} out of bounds"
                )));
            }
        }
        verify_pool_kind(prepared, pool_id, &entry.kind)?;
    }
    Ok(())
}

fn verify_pool_val(
    prepared: &Prepared,
    pool_id: usize,
    val: &PoolVal,
) -> Result<(), BytecodeVerifyError> {
    match val {
        PoolVal::Immediate(_) | PoolVal::String(_) => Ok(()),
        PoolVal::StaticClosure(code) => {
            let Some(params) = prepared.functions.params(*code) else {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] static closure fn#{code} out of bounds"
                )));
            };
            if params.len() != 2 {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] static closure fn#{code} expects {} params, must be 2",
                    params.len()
                )));
            }
            Ok(())
        }
        PoolVal::Node(child_id) => {
            if *child_id >= pool_id {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] references non-preceding pool node {child_id}"
                )));
            }
            Ok(())
        }
    }
}

fn verify_pool_kind(
    prepared: &Prepared,
    pool_id: usize,
    kind: &PoolNodeKind,
) -> Result<(), BytecodeVerifyError> {
    match kind {
        PoolNodeKind::Closure { code, captures } => {
            let Some(params) = prepared.functions.params(*code) else {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] closure fn#{code} out of bounds"
                )));
            };
            if params.len() != 2 {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] closure fn#{code} arity mismatch"
                )));
            }
            for cap in captures {
                verify_pool_val(prepared, pool_id, cap)?;
            }
        }
        PoolNodeKind::Dictionary { entries } => {
            let mut seen = BTreeSet::new();
            for (field_id, _, val) in entries {
                if *field_id >= prepared.dictionary_fields.len() {
                    return Err(BytecodeVerifyError::module(format!(
                        "dict_pool[{pool_id}] dictionary field {field_id} out of bounds"
                    )));
                }
                if !seen.insert(*field_id) {
                    return Err(BytecodeVerifyError::module(format!(
                        "dict_pool[{pool_id}] duplicate dictionary field {field_id}"
                    )));
                }
                verify_pool_val(prepared, pool_id, val)?;
            }
        }
        PoolNodeKind::Tagged {
            tag, fields, dicts, ..
        } => {
            if *tag >= prepared.tags.len() {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] tag {tag} out of bounds"
                )));
            }
            for val in fields.iter().chain(dicts.iter()) {
                verify_pool_val(prepared, pool_id, val)?;
            }
        }
        PoolNodeKind::Record { fields } => {
            let mut seen = BTreeSet::new();
            for (name, val) in fields {
                if !seen.insert(name.as_str()) {
                    return Err(BytecodeVerifyError::module(format!(
                        "dict_pool[{pool_id}] duplicate record field `{name}`"
                    )));
                }
                verify_pool_val(prepared, pool_id, val)?;
            }
        }
    }
    Ok(())
}

fn verify_binary_closures(prepared: &Prepared, fn_count: usize) -> Result<(), BytecodeVerifyError> {
    for (&(entry_code, outer_caps), &direct_code) in &prepared.binary_closures {
        if entry_code >= fn_count || direct_code >= fn_count {
            return Err(BytecodeVerifyError::module(format!(
                "binary_closures[({entry_code}, {outer_caps})] -> fn#{direct_code} out of bounds (functions: {fn_count})"
            )));
        }
        let actual = (prepared.functions.params(direct_code)).map_or(0, <[usize]>::len);
        if actual.checked_sub(2) != Some(outer_caps) {
            return Err(BytecodeVerifyError::module(format!(
                "binary_closures[({entry_code}, {outer_caps})] -> fn#{direct_code} expected 2 params after the captures, got {actual} in all"
            )));
        }
    }
    Ok(())
}
