//! Sample constructors for boxed and composite Engine instructions, split from
//! `opcode_sample.rs` to keep every source file under the 20 KB cap.

use flick_core::types::OpClass;

use super::opcode::{
    ClosureSpecOp, CompiledHandlerOp, DirectCallOp, Instr, SwitchTagArm, SwitchTagOp, TryCallOp,
};

pub(super) fn sample_closure_spec(
    dst: usize,
    s1: usize,
    tag_or_code: usize,
    fuzz: bool,
    pc1: usize,
) -> Instr {
    Instr::ClosureSpec(Box::new(ClosureSpecOp {
        dst,
        base_code: tag_or_code,
        spec_code: tag_or_code,
        captures: vec![s1],
        guard_globals: vec![(tag_or_code, tag_or_code)],
        kept_captures: vec![0],
        hoisted: vec![(0, tag_or_code)],
        hit_pc: if fuzz { pc1 } else { 0 },
    }))
}

pub(super) fn sample_handle(
    dst: usize,
    s1: usize,
    s2: usize,
    s3: usize,
    op_id: usize,
    seed: usize,
    fuzz: bool,
) -> Instr {
    Instr::Handle {
        dst,
        body: s1,
        operations: vec![CompiledHandlerOp {
            op_id,
            class: OpClass::Control,
            dicts: if fuzz { seed } else { 0 },
            arity: if fuzz { usize::MAX } else { 1 },
            record: fuzz,
            function: s2,
        }],
        ret: if fuzz { Some(s1) } else { None },
        errors: Some(s3),
    }
}

pub(super) fn sample_try_call(
    dst: usize,
    s1: usize,
    s2: usize,
    idx_val: usize,
    fuzz: bool,
    pc1: usize,
) -> Instr {
    Instr::TryCall(Box::new(TryCallOp {
        dst,
        body_code: idx_val,
        callee_code: idx_val,
        callee_captures: None,
        guard_globals: vec![(idx_val, idx_val)],
        args: vec![s1],
        sel_code: idx_val,
        sel_captures: if fuzz { vec![s2] } else { Vec::new() },
        hit_pc: pc1,
    }))
}

pub(super) fn sample_direct_call(
    is_tail: bool,
    dst: usize,
    s1: usize,
    idx_val: usize,
    pc1: usize,
) -> Instr {
    let op = Box::new(DirectCallOp {
        dsts: vec![dst],
        code: idx_val,
        args: vec![s1],
        guard_globals: vec![(idx_val, idx_val)],
        hit_pc: pc1,
    });
    if is_tail {
        Instr::TailCallDirect(op)
    } else {
        Instr::CallDirect(op)
    }
}

pub(super) fn sample_switch_tag(
    s1: usize,
    tag_idx: usize,
    pc1: usize,
    pc2: usize,
    fuzz: bool,
) -> Instr {
    let arms = if fuzz {
        vec![
            SwitchTagArm {
                tag: tag_idx,
                arity: 0,
                dicts: 0,
                target_pc: pc1,
            },
            SwitchTagArm {
                tag: tag_idx.wrapping_add(1) % 16,
                arity: 1,
                dicts: 0,
                target_pc: pc2,
            },
        ]
    } else {
        vec![SwitchTagArm {
            tag: 0,
            arity: 0,
            dicts: 0,
            target_pc: pc1,
        }]
    };
    Instr::SwitchTag(Box::new(SwitchTagOp {
        object: s1,
        arms,
        default_pc: pc2,
    }))
}
