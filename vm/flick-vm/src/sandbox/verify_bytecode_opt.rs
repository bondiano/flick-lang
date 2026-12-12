//! Semantic table, arity, and uniqueness verification of `#981` optimization
//! instructions.
//!
//! Slot and guard-jump PC bounds are verified generically in
//! `verify_bytecode_instr.rs` via the opcode structural visitors.

use std::collections::BTreeSet;

use super::verify_bytecode::BytecodeVerifyError;
use crate::engine::opcode::{ClosureSpecOp, Instr, Prepared, TryCallOp};

#[expect(
    clippy::too_many_lines,
    reason = "single flat dispatch over all #981 optimization instructions"
)]
pub(super) fn try_verify_opt_instr(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    instr: &Instr,
) -> Result<bool, BytecodeVerifyError> {
    match instr {
        Instr::LoadPool { pool_id, .. } => {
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
            Ok(true)
        }
        Instr::ClosureSpec(op) => {
            let ClosureSpecOp {
                base_code,
                spec_code,
                captures,
                guard_globals,
                kept_captures,
                hoisted,
                ..
            } = op.as_ref();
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
            Ok(true)
        }
        Instr::Move { .. } | Instr::Jump { .. } => Ok(true),
        Instr::GuardInlined { callee, .. } => {
            if let Some((_, expected_code)) = callee {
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
            Ok(true)
        }
        Instr::UnpackOwned {
            reuse_dst, dsts, ..
        } => {
            let mut seen_fields = BTreeSet::new();
            let mut seen_dsts = BTreeSet::new();
            if let Some(r_slot) = reuse_dst {
                seen_dsts.insert(*r_slot);
            }
            for &(f_idx, d_slot) in dsts {
                if !seen_fields.insert(f_idx) || !seen_dsts.insert(d_slot) {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("duplicate field {f_idx} or dst {d_slot} in unpack_owned"),
                    ));
                }
            }
            Ok(true)
        }
        Instr::PerformScalar { op_id, .. } | Instr::PerformUnitMemo { op_id, .. } => {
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
            Ok(true)
        }
        Instr::TryCall(op) => {
            let TryCallOp {
                body_code,
                callee_code,
                callee_captures,
                guard_globals,
                args,
                sel_code,
                sel_captures,
                ..
            } = op.as_ref();
            let fn_count = prepared.functions.len();
            if *body_code >= fn_count || *callee_code >= fn_count || *sel_code >= fn_count {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "try_call function index out of bounds ({body_code}, {callee_code}, {sel_code} vs {fn_count})"
                    ),
                ));
            }
            if prepared.functions[*body_code].params.len() != 2
                || prepared.functions[*sel_code].params.len() != 2
            {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    "try_call body_code and sel_code must each take 2 params".to_owned(),
                ));
            }
            let expected_callee_params = match *callee_captures {
                None => args.len(),
                Some(k) if k <= args.len() => 1 + (args.len() - k),
                Some(k) => {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!(
                            "try_call callee_captures {k} exceeds args len {}",
                            args.len()
                        ),
                    ));
                }
            };
            if prepared.functions[*callee_code].params.len() != expected_callee_params {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "try_call callee fn#{callee_code} expects {} params, got {expected_callee_params}",
                        prepared.functions[*callee_code].params.len()
                    ),
                ));
            }
            for &(g_idx, init_code) in guard_globals {
                if g_idx >= prepared.globals.len() || init_code >= fn_count {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("try_call guard ({g_idx}, {init_code}) out of bounds"),
                    ));
                }
            }
            let mut seen_operands = BTreeSet::new();
            for &s in args.iter().chain(sel_captures.iter()) {
                if !seen_operands.insert(s) {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("try_call duplicate or overlapping operand slot {s}"),
                    ));
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}
