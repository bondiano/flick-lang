//! Wasm codegen for the operators on the bits of `Int` and `Int64`.

#![cfg(feature = "wasm-region-emit")]

use wasm_encoder::{BlockType, Instruction as I};

use super::emit_calls::FnEmitter;
use super::emit_ops_arith::{
    emit_box_i32, emit_box_i64, emit_check_both_tag, emit_load_i64_source, emit_load_source,
    push_ops,
};
use super::layout::{BAILOUT_GUARD, TAG_INT};
use crate::opcode::{BitOp, ValueSource};

pub(crate) fn emit_int_bit_into(
    em: &mut FnEmitter<'_, '_>,
    op: BitOp,
    left: ValueSource,
    right: Option<ValueSource>,
    unboxed_dst: bool,
) {
    if !op.is_int64() {
        emit_load_source(em, left);
        if op == BitOp::BitNot {
            em.f.instruction(&I::LocalTee(em.s_i64_0));
            em.f.instruction(&I::LocalSet(em.s_i64_1));
            emit_check_both_tag(em, TAG_INT);
            push_ops(
                em,
                &[
                    I::LocalGet(em.s_i64_0),
                    I::I32WrapI64,
                    I::I32Const(-1),
                    I::I32Xor,
                ],
            );
            emit_box_i32(em);
            return;
        }
        em.f.instruction(&I::LocalSet(em.s_i64_0));
        emit_load_source(em, right.expect("binary i32 bitop"));
        em.f.instruction(&I::LocalSet(em.s_i64_1));
        emit_check_both_tag(em, TAG_INT);
        let wasm_op = match op {
            BitOp::BitAnd => I::I32And,
            BitOp::BitOr => I::I32Or,
            BitOp::BitXor => I::I32Xor,
            BitOp::ShiftLeft => I::I32Shl,
            BitOp::ShiftRight => I::I32ShrS,
            BitOp::ShiftRightUnsigned => I::I32ShrU,
            _ => unreachable!("checked !op.is_int64() && op != BitNot"),
        };
        push_ops(
            em,
            &[
                I::LocalGet(em.s_i64_0),
                I::I32WrapI64,
                I::LocalGet(em.s_i64_1),
                I::I32WrapI64,
                wasm_op,
            ],
        );
        emit_box_i32(em);
        return;
    }

    match op {
        BitOp::Int64BitNot => {
            emit_load_i64_source(em, left);
            push_ops(em, &[I::I64Const(-1), I::I64Xor]);
        }
        BitOp::Int64BitAnd | BitOp::Int64BitOr | BitOp::Int64BitXor => {
            emit_load_i64_source(em, left);
            em.f.instruction(&I::LocalSet(em.s_i64_0));
            emit_load_i64_source(em, right.expect("binary i64 bitop"));
            em.f.instruction(&I::LocalSet(em.s_i64_1));
            let wasm_op = match op {
                BitOp::Int64BitAnd => I::I64And,
                BitOp::Int64BitOr => I::I64Or,
                _ => I::I64Xor,
            };
            push_ops(
                em,
                &[I::LocalGet(em.s_i64_0), I::LocalGet(em.s_i64_1), wasm_op],
            );
        }
        BitOp::Int64ShiftLeft | BitOp::Int64ShiftRight | BitOp::Int64ShiftRightUnsigned => {
            emit_i64_shift(em, op, left, right.expect("i64 shift count"));
        }
        _ => unreachable!("checked op.is_int64()"),
    }
    if !unboxed_dst {
        emit_box_i64(em);
    }
}

fn emit_i64_shift(em: &mut FnEmitter<'_, '_>, op: BitOp, left: ValueSource, right: ValueSource) {
    emit_load_i64_source(em, left);
    em.f.instruction(&I::LocalSet(em.s_i64_0));
    emit_load_source(em, right);
    em.f.instruction(&I::LocalTee(em.s_i64_1));
    push_ops(
        em,
        &[
            I::I64Const(46),
            I::I64ShrU,
            I::I64Const(((0x3FFF << 4) | TAG_INT) as i64),
            I::I64Ne,
        ],
    );
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    let shift_op = match op {
        BitOp::Int64ShiftLeft => I::I64Shl,
        BitOp::Int64ShiftRight => I::I64ShrS,
        _ => I::I64ShrU,
    };
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_0),
            I::LocalGet(em.s_i64_1),
            I::I32WrapI64,
            I::I64ExtendI32U,
            shift_op,
        ],
    );
}
