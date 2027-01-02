//! Semantic call, loop, host-arity, and effect-handler instruction verification
//! for [`crate::verify_bytecode`].
//!
//! Slot and PC-target bounds are already verified generically in
//! `verify_bytecode_instr.rs` via the opcode structural visitors.

use std::collections::BTreeSet;

use flick_core::ir::memory::Intrinsic;
use flick_core::types::OpClass;

use crate::opcode::{CompiledHandlerOp, Instr, MAX_TAIL_ARGS, Prepared};
use crate::verify_bytecode::BytecodeVerifyError;

fn check_call_target(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    code: usize,
    arg_count: usize,
    role: &str,
) -> Result<(), BytecodeVerifyError> {
    let Some(params) = prepared.functions.params(code) else {
        return Err(BytecodeVerifyError::at(
            func_idx,
            pc,
            format!(
                "{role} target fn#{code} out of bounds (functions: {})",
                prepared.functions.len()
            ),
        ));
    };
    if params.len() != arg_count {
        return Err(BytecodeVerifyError::at(
            func_idx,
            pc,
            format!(
                "{role} arity mismatch for fn#{code}: expected {} args, got {arg_count}",
                params.len()
            ),
        ));
    }
    if prepared.functions.returns(code) != 1 {
        return Err(BytecodeVerifyError::at(
            func_idx,
            pc,
            format!("{role} cannot call multi-return target fn#{code}"),
        ));
    }
    Ok(())
}

fn check_handler(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    operations: &[CompiledHandlerOp],
) -> Result<(), BytecodeVerifyError> {
    let mut seen_ops = BTreeSet::new();
    for hop in operations {
        if hop.op_id >= prepared.operations.len() {
            return Err(BytecodeVerifyError::at(
                func_idx,
                pc,
                format!(
                    "handler op_id {} out of bounds (operations: {})",
                    hop.op_id,
                    prepared.operations.len()
                ),
            ));
        }
        if !seen_ops.insert(hop.op_id) {
            return Err(BytecodeVerifyError::at(
                func_idx,
                pc,
                format!("duplicate handler arm for op_id {}", hop.op_id),
            ));
        }
        if hop.record && !matches!(hop.class, OpClass::Tail) {
            return Err(BytecodeVerifyError::at(
                func_idx,
                pc,
                format!("handler op_id {} of a record is not `tail`", hop.op_id),
            ));
        }
        let extra = usize::from(matches!(hop.class, OpClass::Control));
        if hop
            .dicts
            .checked_add(hop.arity)
            .and_then(|n| n.checked_add(extra))
            .is_none()
        {
            return Err(BytecodeVerifyError::at(
                func_idx,
                pc,
                format!(
                    "handler op_id {} invocation argument count overflow",
                    hop.op_id
                ),
            ));
        }
    }
    Ok(())
}

fn check_arity(
    func_idx: usize,
    pc: usize,
    expected: usize,
    actual: usize,
    label: &str,
) -> Result<(), BytecodeVerifyError> {
    if actual != expected {
        return Err(BytecodeVerifyError::at(
            func_idx,
            pc,
            format!("{label} expects {expected} args, got {actual}"),
        ));
    }
    Ok(())
}

pub(super) fn verify_control_and_call_instr(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    instr: &Instr,
) -> Result<(), BytecodeVerifyError> {
    let arity = |expected, actual, label: &str| check_arity(func_idx, pc, expected, actual, label);
    match instr {
        Instr::HostService { op, args, .. } => check_arity(
            func_idx,
            pc,
            op.arity(),
            args.len(),
            &format!("host service {op:?}"),
        ),
        Instr::AsyncOp { op, args, .. } => check_arity(
            func_idx,
            pc,
            op.arity(),
            args.len(),
            &format!("async op {op:?}"),
        ),
        // Array operations require execution roots and dynamic fuel. A
        // generic primitive cannot supply either part of this contract.
        Instr::Primitive {
            kind: Intrinsic::LocalArray(_),
            ..
        }
        | Instr::StringPredicate {
            kind: Intrinsic::LocalArray(_),
            ..
        }
        | Instr::HostIntrinsic {
            kind: Intrinsic::LocalArray(_),
            ..
        } => Err(BytecodeVerifyError::at(
            func_idx,
            pc,
            "local array operation requires its dedicated opcode",
        )),
        Instr::LocalArray { op, args, .. } => {
            arity(op.arity(), args.len(), &format!("local array op {op:?}"))
        }
        Instr::Arena { op, args, .. } => arity(op.arity(), args.len(), &format!("arena op {op:?}")),
        Instr::LayerOp { op, args, .. } => {
            arity(op.arity(), args.len(), &format!("layer op {op:?}"))
        }
        Instr::Cli { op, args, .. } => check_arity(
            func_idx,
            pc,
            op.arity(),
            args.len(),
            &format!("cli op {op:?}"),
        ),
        Instr::ListSortBy { .. } => Ok(()),
        Instr::ListCb { op, args, .. } => check_arity(
            func_idx,
            pc,
            op.arity(),
            args.len(),
            &format!("list cb {op:?}"),
        ),
        #[cfg(not(target_arch = "wasm32"))]
        Instr::NativeFfi { call, args, .. } => {
            let Some(spec) = prepared.native_calls.get(*call) else {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "native_calls index {} out of bounds (len {})",
                        *call,
                        prepared.native_calls.len()
                    ),
                ));
            };
            check_arity(
                func_idx,
                pc,
                spec.expected_args(),
                args.len(),
                "native FFI call",
            )
        }
        Instr::Closure { code, .. } | Instr::Task { code, .. } => {
            check_call_target(prepared, func_idx, pc, *code, 2, "closure/task")
        }
        Instr::GenerateLazy { code, .. } => {
            check_call_target(prepared, func_idx, pc, *code, 2, "generate_lazy")
        }
        Instr::Within { code, args, .. } | Instr::WithOwnerEvidence { code, args, .. } => {
            check_call_target(prepared, func_idx, pc, *code, args.len(), "within")
        }
        Instr::Call { code, args, .. }
        | Instr::FunctionBoundary { code, args, .. }
        | Instr::GenerateStrict { code, args, .. } => {
            check_call_target(prepared, func_idx, pc, *code, args.len(), "call")
        }
        other => verify_loop_and_effect_instr(prepared, func_idx, pc, other),
    }
}

fn verify_loop_and_effect_instr(
    prepared: &Prepared,
    func_idx: usize,
    pc: usize,
    instr: &Instr,
) -> Result<(), BytecodeVerifyError> {
    match instr {
        Instr::TailCall { code, args, .. } => {
            if args.len() > MAX_TAIL_ARGS {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "tail call has {} args, exceeding MAX_TAIL_ARGS ({MAX_TAIL_ARGS})",
                        args.len()
                    ),
                ));
            }
            check_call_target(prepared, func_idx, pc, *code, args.len(), "tail call")
        }
        Instr::Loop { id, code, args, .. } => {
            if *id >= prepared.loops.len() {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "loop index {id} out of bounds (loops: {})",
                        prepared.loops.len()
                    ),
                ));
            }
            check_call_target(prepared, func_idx, pc, *code, args.len(), "loop")?;
            let mut seen_args = BTreeSet::new();
            for &arg in args {
                if !seen_args.insert(arg) {
                    return Err(BytecodeVerifyError::at(
                        func_idx,
                        pc,
                        format!("duplicate loop arg slot {arg}"),
                    ));
                }
            }
            Ok(())
        }
        Instr::LoopExit { id, .. } => {
            if *id >= prepared.loops.len() {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "loop exit index {id} out of bounds (loops: {})",
                        prepared.loops.len()
                    ),
                ));
            }
            Ok(())
        }
        Instr::Handle { operations, .. } => check_handler(prepared, func_idx, pc, operations),
        Instr::Perform { op_id, .. } => {
            if *op_id >= prepared.operations.len() {
                return Err(BytecodeVerifyError::at(
                    func_idx,
                    pc,
                    format!(
                        "perform op_id {op_id} out of bounds (operations: {})",
                        prepared.operations.len()
                    ),
                ));
            }
            Ok(())
        }
        _ => Ok(()),
    }
}
