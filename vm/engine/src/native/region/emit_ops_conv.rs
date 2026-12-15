//! Fixed-width numeric conversion and 64-bit bitwise Wasm codegen for native regions.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::memory::FixedWidthIntrinsic;
use wasm_encoder::{BlockType, Instruction as I, ValType};

use super::arena::mem0;
use super::emit_calls::FnEmitter;
use super::emit_ops_arith::{
    emit_box_i32, emit_box_i64, emit_box_small_num, emit_box_u64, emit_box_word_obj,
    emit_check_both_tag, emit_load_i64_source, emit_load_source, push_ops,
};
use super::layout::{
    BAILOUT_GUARD, OBJ_BOXED_F64, OBJ_I64, OBJ_KIND_MASK, OBJ_U64, SMALL_FLOAT32, SMALL_INT8,
    SMALL_INT16, SMALL_UINT8, SMALL_UINT16, SMALL_UINT32, TAG_INT, TAG_MASK, TAG_PTR, TAG_SHIFT,
    TAG_SMALL_NUM,
};
use crate::opcode::{BitOp, ValueSource};

pub(crate) fn is_inline_fixed_width(fw: FixedWidthIntrinsic) -> bool {
    !matches!(
        fw,
        FixedWidthIntrinsic::ShowInt64
            | FixedWidthIntrinsic::ShowUInt64
            | FixedWidthIntrinsic::ToBigInt
    )
}

pub(crate) fn emit_fixed_width_intrinsic(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    fw: FixedWidthIntrinsic,
    args: &[usize],
) {
    let unboxed_dst = em.ctx.facts.is_unboxed_i64(em.code, dst);
    match fw {
        FixedWidthIntrinsic::ToInt8 => {
            emit_to_u64_bits(em, args[0]);
            push_ops(em, &[I::I32WrapI64, I::I32Extend8S]);
            emit_box_small_num(em, SMALL_INT8);
        }
        FixedWidthIntrinsic::ToInt16 => {
            emit_to_u64_bits(em, args[0]);
            push_ops(em, &[I::I32WrapI64, I::I32Extend16S]);
            emit_box_small_num(em, SMALL_INT16);
        }
        FixedWidthIntrinsic::ToInt32 => {
            emit_to_u64_bits(em, args[0]);
            em.f.instruction(&I::I32WrapI64);
            emit_box_i32(em);
        }
        FixedWidthIntrinsic::ToInt64 => {
            emit_to_u64_bits(em, args[0]);
            if !unboxed_dst {
                emit_box_i64(em);
            }
        }
        FixedWidthIntrinsic::ToUInt8 => {
            emit_to_u64_bits(em, args[0]);
            push_ops(em, &[I::I32WrapI64, I::I32Const(0xFF), I::I32And]);
            emit_box_small_num(em, SMALL_UINT8);
        }
        FixedWidthIntrinsic::ToUInt16 => {
            emit_to_u64_bits(em, args[0]);
            push_ops(em, &[I::I32WrapI64, I::I32Const(0xFFFF), I::I32And]);
            emit_box_small_num(em, SMALL_UINT16);
        }
        FixedWidthIntrinsic::ToUInt32 => {
            emit_to_u64_bits(em, args[0]);
            em.f.instruction(&I::I32WrapI64);
            emit_box_small_num(em, SMALL_UINT32);
        }
        FixedWidthIntrinsic::ToUInt64 => {
            emit_to_u64_bits(em, args[0]);
            emit_box_u64(em);
        }
        FixedWidthIntrinsic::ToFloat32 => emit_to_float(em, args[0], false),
        FixedWidthIntrinsic::ToFloat64 => emit_to_float(em, args[0], true),
        FixedWidthIntrinsic::Int64BitNot => {
            emit_int_bit_into(
                em,
                BitOp::Int64BitNot,
                ValueSource::Slot(args[0]),
                None,
                unboxed_dst,
            );
        }
        FixedWidthIntrinsic::Int64BitAnd
        | FixedWidthIntrinsic::Int64BitOr
        | FixedWidthIntrinsic::Int64BitXor => {
            let op = match fw {
                FixedWidthIntrinsic::Int64BitAnd => BitOp::Int64BitAnd,
                FixedWidthIntrinsic::Int64BitOr => BitOp::Int64BitOr,
                _ => BitOp::Int64BitXor,
            };
            emit_int_bit_into(
                em,
                op,
                ValueSource::Slot(args[0]),
                Some(ValueSource::Slot(args[1])),
                unboxed_dst,
            );
        }
        FixedWidthIntrinsic::Int64ShiftLeft
        | FixedWidthIntrinsic::Int64ShiftRight
        | FixedWidthIntrinsic::Int64ShiftRightUnsigned => {
            let op = match fw {
                FixedWidthIntrinsic::Int64ShiftLeft => BitOp::Int64ShiftLeft,
                FixedWidthIntrinsic::Int64ShiftRight => BitOp::Int64ShiftRight,
                _ => BitOp::Int64ShiftRightUnsigned,
            };
            emit_int_bit_into(
                em,
                op,
                ValueSource::Slot(args[0]),
                Some(ValueSource::Slot(args[1])),
                unboxed_dst,
            );
        }
        FixedWidthIntrinsic::ShowInt64
        | FixedWidthIntrinsic::ShowUInt64
        | FixedWidthIntrinsic::ToBigInt => unreachable!("non-inline FixedWidthIntrinsic"),
    }
    let d = em.slot(dst);
    em.f.instruction(&I::LocalSet(d));
}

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

fn emit_convert_i64_to_float(em: &mut FnEmitter<'_, '_>, signed: bool, wide: bool) {
    match (signed, wide) {
        (true, true) => push_ops(em, &[I::F64ConvertI64S, I::I64ReinterpretF64]),
        (false, true) => push_ops(em, &[I::F64ConvertI64U, I::I64ReinterpretF64]),
        (true, false) => push_ops(em, &[I::F32ConvertI64S, I::I32ReinterpretF32]),
        (false, false) => push_ops(em, &[I::F32ConvertI64U, I::I32ReinterpretF32]),
    }
}

/// Checks `s_i64_0` tag == `TAG_PTR` and extracts `s_i32_1 = ptr`, `s_i32_2 = obj_kind` inside
/// the outer `if` (result type `res_vt`), leaving the caller inside the `TAG_PTR` branch.
fn emit_check_unboxed_f64_or_ptr(em: &mut FnEmitter<'_, '_>, s: u32, res_vt: ValType) {
    push_ops(
        em,
        &[
            I::LocalGet(s),
            I::LocalTee(em.s_i64_0),
            I::I64Const(TAG_MASK as i64),
            I::I64And,
            I::I64Const(TAG_MASK as i64),
            I::I64Ne,
        ],
    );
    em.push_if(BlockType::Result(res_vt));
}

fn emit_extract_tag_and_is_ptr(em: &mut FnEmitter<'_, '_>, res_vt: ValType) {
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_0),
            I::I64Const(i64::from(TAG_SHIFT)),
            I::I64ShrU,
            I::I64Const(0xF),
            I::I64And,
            I::I32WrapI64,
            I::LocalTee(em.s_i32_0),
            I::I32Const(TAG_PTR as i32),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Result(res_vt));
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_0),
            I::I32WrapI64,
            I::LocalTee(em.s_i32_1),
            I::I32Load(mem0(0, 2)),
            I::I32Const(OBJ_KIND_MASK as i32),
            I::I32And,
            I::LocalSet(em.s_i32_2),
        ],
    );
}

fn emit_to_float(em: &mut FnEmitter<'_, '_>, src: usize, wide: bool) {
    let s = em.slot(src);
    if em.ctx.facts.is_unboxed_i64(em.code, src) {
        em.f.instruction(&I::LocalGet(s));
        emit_convert_i64_to_float(em, true, wide);
        if wide {
            emit_box_f64_bits(em);
        } else {
            emit_box_small_num(em, SMALL_FLOAT32);
        }
        return;
    }

    let res_vt = if wide { ValType::I64 } else { ValType::I32 };
    emit_check_unboxed_f64_or_ptr(em, s, res_vt);
    if wide {
        em.f.instruction(&I::LocalGet(em.s_i64_0));
    } else {
        push_ops(
            em,
            &[
                I::LocalGet(em.s_i64_0),
                I::F64ReinterpretI64,
                I::F32DemoteF64,
                I::I32ReinterpretF32,
            ],
        );
    }
    em.push_else();
    emit_extract_tag_and_is_ptr(em, res_vt);
    emit_ptr_to_float(em, res_vt, wide);
    em.push_else();
    // TAG_SMALL_NUM(SMALL_FLOAT32) keeps exact f32 bits; other Int/small tags convert via i64.
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_0),
            I::I32Const(TAG_SMALL_NUM as i32),
            I::I32Eq,
            I::LocalGet(em.s_i64_0),
            I::I64Const(32),
            I::I64ShrU,
            I::I32WrapI64,
            I::I32Const(0xF),
            I::I32And,
            I::I32Const(SMALL_FLOAT32 as i32),
            I::I32Eq,
            I::I32And,
        ],
    );
    em.push_if(BlockType::Result(res_vt));
    push_ops(em, &[I::LocalGet(em.s_i64_0), I::I32WrapI64]);
    if wide {
        push_ops(
            em,
            &[I::F32ReinterpretI32, I::F64PromoteF32, I::I64ReinterpretF64],
        );
    }
    em.push_else();
    emit_tagged_small_or_int_to_i64(em);
    emit_convert_i64_to_float(em, true, wide);
    em.pop_end();
    em.pop_end();
    em.pop_end();

    if wide {
        emit_box_f64_bits(em);
    } else {
        emit_box_small_num(em, SMALL_FLOAT32);
    }
}

fn emit_ptr_to_float(em: &mut FnEmitter<'_, '_>, res_vt: ValType, wide: bool) {
    let zero_res = if wide { I::I64Const(0) } else { I::I32Const(0) };
    // OBJ_U64 -> unsigned float convert; OBJ_I64 -> signed float convert; OBJ_BOXED_F64 -> f64 bits.
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(OBJ_U64 as i32),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Result(res_vt));
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::I64Load(mem0(8, 3))]);
    emit_convert_i64_to_float(em, false, wide);
    em.push_else();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(OBJ_I64 as i32),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Result(res_vt));
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::I64Load(mem0(8, 3))]);
    emit_convert_i64_to_float(em, true, wide);
    em.push_else();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(OBJ_BOXED_F64 as i32),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Result(res_vt));
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::I64Load(mem0(8, 3))]);
    if !wide {
        push_ops(
            em,
            &[I::F64ReinterpretI64, I::F32DemoteF64, I::I32ReinterpretF32],
        );
    }
    em.push_else();
    em.emit_bail(BAILOUT_GUARD);
    em.f.instruction(&zero_res);
    em.pop_end();
    em.pop_end();
    em.pop_end();
}

fn emit_box_f64_bits(em: &mut FnEmitter<'_, '_>) {
    push_ops(
        em,
        &[
            I::LocalTee(em.s_i64_2),
            I::I64Const(TAG_MASK as i64),
            I::I64And,
            I::I64Const(TAG_MASK as i64),
            I::I64Eq,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    em.f.instruction(&I::LocalGet(em.s_i64_2));
    emit_box_word_obj(em, OBJ_BOXED_F64);
    em.push_else();
    em.f.instruction(&I::LocalGet(em.s_i64_2));
    em.pop_end();
}

/// Converts IEEE 754 `f64` bit pattern on stack to `u64` bits modulo `2^64`,
/// matching `f64_to_u64_wrapping` (`NaN`/`Inf`/`|x| < 1` -> `0`). Clobbers `s_i64_1`, `s_i64_2`, `s_i32_1`.
fn emit_f64_bits_to_u64_wrapping(em: &mut FnEmitter<'_, '_>) {
    push_ops(
        em,
        &[
            I::LocalTee(em.s_i64_1),
            I::I64Const(52),
            I::I64ShrU,
            I::I32WrapI64,
            I::I32Const(2047),
            I::I32And,
            I::I32Const(1023),
            I::I32Sub,
            I::LocalTee(em.s_i32_1),
            I::I32Const(116),
            I::I32GeU,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    em.f.instruction(&I::I64Const(0));
    em.push_else();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_1),
            I::I64Const((1_i64 << 52) - 1),
            I::I64And,
            I::I64Const(1_i64 << 52),
            I::I64Or,
            I::LocalSet(em.s_i64_2),
            I::LocalGet(em.s_i32_1),
            I::I32Const(52),
            I::I32GeS,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_2),
            I::LocalGet(em.s_i32_1),
            I::I32Const(52),
            I::I32Sub,
            I::I64ExtendI32U,
            I::I64Shl,
        ],
    );
    em.push_else();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_2),
            I::I32Const(52),
            I::LocalGet(em.s_i32_1),
            I::I32Sub,
            I::I64ExtendI32U,
            I::I64ShrU,
        ],
    );
    em.pop_end();
    push_ops(
        em,
        &[
            I::LocalSet(em.s_i64_2),
            I::I64Const(0),
            I::LocalGet(em.s_i64_2),
            I::I64Sub,
            I::LocalGet(em.s_i64_2),
            I::LocalGet(em.s_i64_1),
            I::I64Const(0),
            I::I64LtS,
            I::Select,
        ],
    );
    em.pop_end();
}

/// Extracts a 64-bit two's-complement bit pattern from any fixed-width number or float slot,
/// matching `fixed_width_ops::to_u64_bits`. Bails `BAILOUT_GUARD` for unsupported operands (`BigInt`).
fn emit_to_u64_bits(em: &mut FnEmitter<'_, '_>, src: usize) {
    let s = em.slot(src);
    if em.ctx.facts.is_unboxed_i64(em.code, src) {
        em.f.instruction(&I::LocalGet(s));
        return;
    }
    emit_check_unboxed_f64_or_ptr(em, s, ValType::I64);
    em.f.instruction(&I::LocalGet(em.s_i64_0));
    emit_f64_bits_to_u64_wrapping(em);
    em.push_else();
    emit_extract_tag_and_is_ptr(em, ValType::I64);
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(OBJ_I64 as i32),
            I::I32Eq,
            I::LocalGet(em.s_i32_2),
            I::I32Const(OBJ_U64 as i32),
            I::I32Eq,
            I::I32Or,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::I64Load(mem0(8, 3))]);
    em.push_else();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_2),
            I::I32Const(OBJ_BOXED_F64 as i32),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(em, &[I::LocalGet(em.s_i32_1), I::I64Load(mem0(8, 3))]);
    emit_f64_bits_to_u64_wrapping(em);
    em.push_else();
    em.emit_bail(BAILOUT_GUARD);
    em.f.instruction(&I::I64Const(0));
    em.pop_end();
    em.pop_end();
    em.push_else();
    emit_tagged_small_or_int_to_i64(em);
    em.pop_end();
    em.pop_end();
}

/// Reads `TAG_INT` or `TAG_SMALL_NUM` (`s_i64_0`, `s_i32_0`) into `i64` bits.
fn emit_tagged_small_or_int_to_i64(em: &mut FnEmitter<'_, '_>) {
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_0),
            I::I32Const(TAG_INT as i32),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(
        em,
        &[I::LocalGet(em.s_i64_0), I::I32WrapI64, I::I64ExtendI32S],
    );
    em.push_else();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_0),
            I::I32Const(TAG_SMALL_NUM as i32),
            I::I32Ne,
        ],
    );
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_0),
            I::I64Const(32),
            I::I64ShrU,
            I::I32WrapI64,
            I::I32Const(0xF),
            I::I32And,
            I::LocalTee(em.s_i32_1),
            I::I32Const(SMALL_FLOAT32 as i32),
            I::I32Eq,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i64_0),
            I::I32WrapI64,
            I::F32ReinterpretI32,
            I::F64PromoteF32,
            I::I64ReinterpretF64,
        ],
    );
    emit_f64_bits_to_u64_wrapping(em);
    em.push_else();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Const(SMALL_INT8 as i32),
            I::I32Eq,
            I::LocalGet(em.s_i32_1),
            I::I32Const(SMALL_INT16 as i32),
            I::I32Eq,
            I::I32Or,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(
        em,
        &[I::LocalGet(em.s_i64_0), I::I32WrapI64, I::I64ExtendI32S],
    );
    em.push_else();
    push_ops(
        em,
        &[
            I::LocalGet(em.s_i32_1),
            I::I32Const(SMALL_UINT32 as i32),
            I::I32LeU,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(
        em,
        &[I::LocalGet(em.s_i64_0), I::I64Const(0xFFFF_FFFF), I::I64And],
    );
    em.push_else();
    em.emit_bail(BAILOUT_GUARD);
    em.f.instruction(&I::I64Const(0));
    em.pop_end();
    em.pop_end();
    em.pop_end();
    em.pop_end();
}
