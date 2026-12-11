//! Verification of `#981` optimization instructions.

use std::collections::BTreeSet;

use super::verify_bytecode::BytecodeVerifyError;
use super::verify_bytecode_instr::check_slot;
use crate::engine::opcode::{ClosureSpecOp, CompiledFunction, Instr, Prepared, TryCallOp};

#[expect(
    clippy::too_many_lines,
    reason = "single flat dispatch over all #981 optimization instructions"
)]
pub(super) fn try_verify_opt_instr(
    prepared: &Prepared,
    func_idx: usize,
    func: &CompiledFunction,
    pc: usize,
    instr: &Instr,
) -> Result<bool, BytecodeVerifyError> {
    let slots = func.slots;
    let len = func.instructions.len();
    match instr {
        Instr::LoadPool {
            dst,
            pool_id,
            hit_pc,
        } => {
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
            Ok(true)
        }
        Instr::ClosureSpec(op) => {
            let ClosureSpecOp {
                dst,
                base_code,
                spec_code,
                captures,
                guard_globals,
                kept_captures,
                hoisted,
                hit_pc,
            } = op.as_ref();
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
            Ok(true)
        }
        Instr::Move { dst, src } => {
            check_slot(func_idx, pc, slots, *dst, "move dst")?;
            check_slot(func_idx, pc, slots, *src, "move src")?;
            Ok(true)
        }
        Instr::Jump { target } => {
            if *target >= len {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!("jump target {target} out of bounds (len {len})"),
                ));
            }
            Ok(true)
        }
        Instr::GuardInlined { callee, miss_pc } => {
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
            Ok(true)
        }
        Instr::UnpackOwned {
            object,
            reuse_dst,
            dsts,
            hit_pc,
        } => {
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
            Ok(true)
        }
        Instr::PerformScalar { dst, op_id, arg }
        | Instr::PerformUnitMemo {
            dst,
            op_id,
            unit: arg,
        } => {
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
            Ok(true)
        }
        Instr::TryCall(op) => {
            let TryCallOp {
                dst,
                body_code,
                callee_code,
                callee_captures,
                guard_globals,
                args,
                sel_code,
                sel_captures,
                hit_pc,
            } = op.as_ref();
            check_slot(func_idx, pc, slots, *dst, "try_call dst")?;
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
            if *hit_pc <= pc || *hit_pc >= len {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!("try_call hit_pc {hit_pc} must be in {}..{len}", pc + 1),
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
                check_slot(func_idx, pc, slots, s, "try_call operand")?;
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
