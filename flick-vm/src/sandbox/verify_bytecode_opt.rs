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
    for (&spec_code, &origin_code) in &prepared.spec_origins {
        if spec_code >= fn_count || origin_code >= fn_count {
            return Err(BytecodeVerifyError::module(format!(
                "spec_origins[{spec_code}] = {origin_code} out of bounds (functions: {fn_count})"
            )));
        }
    }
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
    }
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

#[allow(clippy::too_many_lines)]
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
        Instr::ClosureSpec {
            dst,
            base_code,
            spec_code,
            captures,
            guard_globals,
            kept_captures,
            hoisted,
            hit_pc,
        } => Some((|| {
            check_slot(func_idx, pc, slots, *dst, "dst")?;
            if *hit_pc != 0 && (*hit_pc <= pc || *hit_pc >= len) {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "closure_spec hit_pc {hit_pc} must be 0 or in {}..{len}",
                        pc + 1
                    ),
                ));
            }
            for &cap in captures {
                check_slot(func_idx, pc, slots, cap, "closure_spec capture")?;
            }
            for (label, c) in [("base_code", *base_code), ("spec_code", *spec_code)] {
                let Some(target) = prepared.functions.get(c) else {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("{label} fn#{c} out of bounds"),
                    ));
                };
                if target.params.len() != 2 {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!(
                            "{label} fn#{c} expects {} params, must be 2",
                            target.params.len()
                        ),
                    ));
                }
            }
            for &(g_idx, init_code) in guard_globals {
                if g_idx >= prepared.globals.len() || init_code >= prepared.functions.len() {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("closure_spec guard ({g_idx}, {init_code}) out of bounds"),
                    ));
                }
            }
            let mut seen_kept = BTreeSet::new();
            for &k_idx in kept_captures {
                if k_idx >= captures.len() || !seen_kept.insert(k_idx) {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("invalid kept_captures index {k_idx}"),
                    ));
                }
            }
            for (h_pos, &(src_idx, field_id)) in hoisted.iter().enumerate() {
                if src_idx >= captures.len() + h_pos {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("closure_spec hoisted[{h_pos}] src_idx {src_idx} out of bounds"),
                    ));
                }
                if field_id >= prepared.dictionary_fields.len() {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("closure_spec hoisted field {field_id} out of bounds"),
                    ));
                }
            }
            Ok(())
        })()),
        Instr::Move { dst, src } => Some((|| {
            check_slot(func_idx, pc, slots, *dst, "move dst")?;
            check_slot(func_idx, pc, slots, *src, "move src")?;
            Ok(())
        })()),
        Instr::Jump { target } => Some((|| {
            if *target >= len {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!("jump target {target} out of bounds (len {len})"),
                ));
            }
            Ok(())
        })()),
        Instr::GuardInlined { callee, miss_pc } => Some((|| {
            if *miss_pc <= pc || *miss_pc >= len {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "guard_inlined miss_pc {miss_pc} must be in {}..{len}",
                        pc + 1
                    ),
                ));
            }
            if let Some((fn_slot, expected_code)) = callee {
                check_slot(func_idx, pc, slots, *fn_slot, "guard_inlined fn_slot")?;
                let Some(target) = prepared.functions.get(*expected_code) else {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("guard_inlined expected_code fn#{expected_code} out of bounds"),
                    ));
                };
                if target.params.len() != 2 {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!(
                            "guard_inlined fn#{expected_code} expects {} params, must be 2",
                            target.params.len()
                        ),
                    ));
                }
            }
            Ok(())
        })()),
        Instr::UnpackOwned {
            object,
            reuse_dst,
            dsts,
            hit_pc,
        } => Some((|| {
            check_slot(func_idx, pc, slots, *object, "unpack_owned object")?;
            if *hit_pc <= pc || *hit_pc >= len {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!("unpack_owned hit_pc {hit_pc} must be in {}..{len}", pc + 1),
                ));
            }
            let mut seen_fields = BTreeSet::new();
            let mut seen_dsts = BTreeSet::new();
            if let Some(r_slot) = reuse_dst {
                check_slot(func_idx, pc, slots, *r_slot, "unpack_owned reuse_dst")?;
                seen_dsts.insert(*r_slot);
            }
            for &(f_idx, d_slot) in dsts {
                check_slot(func_idx, pc, slots, d_slot, "unpack_owned dst")?;
                if !seen_fields.insert(f_idx) || !seen_dsts.insert(d_slot) {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("duplicate field {f_idx} or dst {d_slot} in unpack_owned"),
                    ));
                }
            }
            Ok(())
        })()),
        Instr::PerformScalar { dst, op_id, arg } => Some((|| {
            check_slot(func_idx, pc, slots, *dst, "perform_scalar dst")?;
            check_slot(func_idx, pc, slots, *arg, "perform_scalar arg")?;
            if *op_id >= prepared.operations.len() {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "perform_scalar op_id {op_id} out of bounds (operations: {})",
                        prepared.operations.len()
                    ),
                ));
            }
            Ok(())
        })()),
        _ => None,
    }
}
