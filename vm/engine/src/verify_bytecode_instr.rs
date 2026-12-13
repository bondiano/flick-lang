//! Per-instruction verification checks for [`crate::verify_bytecode`].
//!
//! Register-slot and PC-target bounds are verified generically for every
//! instruction through [`Instr::for_each_write_slot`], [`Instr::for_each_read_slot`],
//! and [`Instr::for_each_pc_target`]; this module and its siblings enforce the
//! remaining semantic table, arity, and uniqueness invariants.

use crate::verify_bytecode_opt::try_verify_opt_instr;
use std::collections::BTreeSet;

use crate::opcode::{CompiledFunction, Instr, Prepared};
use crate::opcode_meta::ControlFlow;
use crate::verify_bytecode::BytecodeVerifyError;
use crate::verify_bytecode_ctrl::verify_control_and_call_instr;

fn check_tag(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    tag: usize,
) -> Result<(), BytecodeVerifyError> {
    if tag >= prepared.tags.len() {
        return Err(BytecodeVerifyError::at(
            func_idx,
            pc,
            format!(
                "tag index {tag} out of bounds (tags: {})",
                prepared.tags.len()
            ),
        ));
    }
    Ok(())
}

fn check_unique_record_fields(
    func_idx: usize,
    pc: usize,
    fields: &[(String, usize)],
) -> Result<(), BytecodeVerifyError> {
    let mut seen = BTreeSet::new();
    for (name, _) in fields {
        if !seen.insert(name.as_str()) {
            return Err(BytecodeVerifyError::at(
                func_idx,
                pc,
                format!("duplicate record field `{name}`"),
            ));
        }
    }
    Ok(())
}

fn check_dict_field(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    field_idx: usize,
    kind: &'static str,
) -> Result<(), BytecodeVerifyError> {
    if field_idx >= prepared.dictionary_fields.len() {
        return Err(BytecodeVerifyError::at(
            func_idx,
            pc,
            format!(
                "{kind} field index {field_idx} out of bounds (fields: {})",
                prepared.dictionary_fields.len()
            ),
        ));
    }
    Ok(())
}

fn verify_slot_and_pc_bounds(
    func_idx: usize,
    func: &CompiledFunction,
    pc: usize,
    instr: &Instr,
) -> Result<(), BytecodeVerifyError> {
    let slots = func.slots;
    let len = func.instructions.len();
    let meta = instr.meta();

    let mut err = None;
    instr.for_each_write_slot(|slot| {
        if err.is_none() && slot >= slots {
            err = Some(BytecodeVerifyError::at(
                func_idx,
                pc,
                format!(
                    "{} dst slot {slot} out of bounds (slots: {slots})",
                    meta.name
                ),
            ));
        }
    });
    if let Some(e) = err {
        return Err(e);
    }

    instr.for_each_read_slot(|slot| {
        if err.is_none() && slot >= slots {
            err = Some(BytecodeVerifyError::at(
                func_idx,
                pc,
                format!(
                    "{} src slot {slot} out of bounds (slots: {slots})",
                    meta.name
                ),
            ));
        }
    });
    if let Some(e) = err {
        return Err(e);
    }

    let is_guard = meta.control == ControlFlow::GuardJump;
    instr.for_each_pc_target(|target| {
        if err.is_some() {
            return;
        }
        if is_guard {
            if target <= pc || target >= len {
                err = Some(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "{} target pc {target} must be in {}..{len}",
                        meta.name,
                        pc + 1
                    ),
                ));
            }
        } else if target >= len {
            err = Some(BytecodeVerifyError::at(
                func_idx,
                pc,
                format!(
                    "{} target pc {target} out of bounds (instructions: {len})",
                    meta.name
                ),
            ));
        }
    });
    if let Some(e) = err {
        return Err(e);
    }
    Ok(())
}

pub(super) fn verify_instr(
    prepared: &Prepared,
    func_idx: usize,
    func: &CompiledFunction,
    pc: usize,
    instr: &Instr,
) -> Result<(), BytecodeVerifyError> {
    verify_slot_and_pc_bounds(func_idx, func, pc, instr)?;
    if try_verify_opt_instr(prepared, func_idx, pc, instr)? {
        return Ok(());
    }
    if let Some(res) = try_verify_data_and_table_instr(prepared, func_idx, pc, instr) {
        return res;
    }
    verify_control_and_call_instr(prepared, func_idx, pc, instr)
}

fn verify_construct_fields(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    tag: usize,
    fields: &[usize],
    dicts: &[usize],
    kind: &'static str,
) -> Result<(), BytecodeVerifyError> {
    check_tag(prepared, func_idx, pc, tag)?;
    if fields.len().checked_add(dicts.len()).is_none() {
        return Err(BytecodeVerifyError::at(
            func_idx,
            pc,
            format!("{kind} field count overflow"),
        ));
    }
    Ok(())
}

fn try_verify_data_and_table_instr(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    instr: &Instr,
) -> Option<Result<(), BytecodeVerifyError>> {
    match instr {
        Instr::Construct {
            tag, fields, dicts, ..
        } => Some(verify_construct_fields(
            prepared,
            func_idx,
            pc,
            *tag,
            fields,
            dicts,
            "construct operand",
        )),
        Instr::Reuse {
            tag, fields, dicts, ..
        } => Some(verify_construct_fields(
            prepared,
            func_idx,
            pc,
            *tag,
            fields,
            dicts,
            "reuse operand",
        )),
        Instr::ReuseRecord { fields, .. } | Instr::Record { fields, .. } => {
            Some(check_unique_record_fields(func_idx, pc, fields))
        }
        Instr::Update { labels, values, .. } => {
            if labels.len() != values.len() {
                return Some(Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "update labels length ({}) does not match values length ({})",
                        labels.len(),
                        values.len()
                    ),
                )));
            }
            Some(Ok(()))
        }
        Instr::Global { global, .. } => {
            if *global >= prepared.globals.len() {
                return Some(Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "global index {global} out of bounds (globals: {})",
                        prepared.globals.len()
                    ),
                )));
            }
            Some(Ok(()))
        }
        Instr::Dictionary { entries, .. } => {
            Some(entries.iter().try_for_each(|&(field_idx, _, _)| {
                check_dict_field(prepared, func_idx, pc, field_idx, "dictionary")
            }))
        }
        Instr::Method { field, .. } => {
            Some(check_dict_field(prepared, func_idx, pc, *field, "method"))
        }
        _ => None,
    }
}
