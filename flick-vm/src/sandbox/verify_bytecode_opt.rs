//! Verification of `#981` pool tables and optimization instructions.

use std::collections::BTreeSet;

use super::verify_bytecode::BytecodeVerifyError;
use super::verify_bytecode_instr::check_slot;
use crate::tier1::opcode::{CompiledFunction, Instr, PoolNodeKind, PoolVal, Prepared};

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
            let Some(func) = prepared.functions.get(*code) else {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] static closure fn#{code} out of bounds"
                )));
            };
            if func.params.len() != 2 {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] static closure fn#{code} expects {} params, must be 2",
                    func.params.len()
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
            let Some(func) = prepared.functions.get(*code) else {
                return Err(BytecodeVerifyError::module(format!(
                    "dict_pool[{pool_id}] closure fn#{code} out of bounds"
                )));
            };
            if func.params.len() != 2 {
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

pub(super) fn try_verify_opt_instr(
    prepared: &Prepared,
    func_idx: usize,
    func: &CompiledFunction,
    pc: usize,
    instr: &Instr,
) -> Option<Result<(), BytecodeVerifyError>> {
    let slots = func.slots;
    let len = func.instructions.len();
    match instr {
        Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } => Some((|| {
            check_slot(func_idx, pc, slots, *dst, "dst")?;
            if *pool_id >= prepared.dict_pool.len() {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "pool_id {pool_id} out of bounds (dict_pool: {})",
                        prepared.dict_pool.len()
                    ),
                ));
            }
            if *hit_pc <= pc || *hit_pc >= len {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!("load_pool hit_pc {hit_pc} must be in {}..{len}", pc + 1),
                ));
            }
            Ok(())
        })()),
        _ => None,
    }
}
