//! Arithmetic, comparison, and `ValueSource` Wasm codegen for Tier-2 pure regions.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use flick_core::ir::BinOp;
use flick_core::numeric::{Arith, Num};
use wasm_encoder::{BlockType, Instruction, ValType};

use super::arena::{GL_BAILOUT_CODE, mem0};
use super::emit_calls::FnEmitter;
use super::emit_ops_cmp::{emit_bool_logic, emit_fast_compare};
use super::layout::{
    BAILOUT_GUARD, OBJ_BOXED_F64, OBJ_I64, OBJ_KIND_MASK, OBJ_U64, OBJ_VAR_CELL, SMALL_FLOAT32,
    SMALL_INT8, SMALL_INT16, SMALL_UINT8, SMALL_UINT16, SMALL_UINT32, TAG_BOOL, TAG_INT, TAG_MASK,
    TAG_PTR, TAG_SHIFT, val_bool, val_int, val_small_num, val_unit,
};
use crate::tier1::opcode::{Immediate, ValueSource};

pub(crate) const IMP_PRIM_BINARY: u32 = 0;
pub(crate) const IMP_PRIM_INTRINSIC: u32 = 1;
pub(crate) const IMP_PRIM_MATCH: u32 = 2;
pub(crate) const IMP_PRIM_RECORD_UPDATE: u32 = 3;

pub(crate) fn emit_load_immediate(em: &mut FnEmitter<'_, '_>, imm: Immediate) {
    match imm {
        Immediate::Unit => {
            em.f.instruction(&Instruction::I64Const(val_unit() as i64));
        }
        Immediate::Bool(b) => {
            em.f.instruction(&Instruction::I64Const(val_bool(b) as i64));
        }
        Immediate::Int(v) => {
            em.f.instruction(&Instruction::I64Const(val_int(v) as i64));
        }
        Immediate::Int8(v) => {
            em.f.instruction(&Instruction::I64Const(
                val_small_num(SMALL_INT8, i32::from(v) as u32) as i64,
            ));
        }
        Immediate::Int16(v) => {
            em.f.instruction(&Instruction::I64Const(
                val_small_num(SMALL_INT16, i32::from(v) as u32) as i64,
            ));
        }
        Immediate::UInt8(v) => {
            em.f.instruction(&Instruction::I64Const(
                val_small_num(SMALL_UINT8, u32::from(v)) as i64,
            ));
        }
        Immediate::UInt16(v) => {
            em.f.instruction(&Instruction::I64Const(
                val_small_num(SMALL_UINT16, u32::from(v)) as i64,
            ));
        }
        Immediate::UInt32(v) => {
            em.f.instruction(&Instruction::I64Const(val_small_num(SMALL_UINT32, v) as i64));
        }
        Immediate::Float32(v) => {
            em.f.instruction(&Instruction::I64Const(
                val_small_num(SMALL_FLOAT32, v.to_bits()) as i64,
            ));
        }
        Immediate::Float(v) => {
            let bits = v.to_bits();
            if (bits & TAG_MASK) == TAG_MASK {
                emit_alloc_word_obj(em, OBJ_BOXED_F64, bits);
            } else {
                em.f.instruction(&Instruction::I64Const(bits as i64));
            }
        }
        Immediate::Int64(v) => {
            emit_alloc_word_obj(em, OBJ_I64, v as u64);
        }
        Immediate::UInt64(v) => {
            emit_alloc_word_obj(em, OBJ_U64, v);
        }
    }
}

pub(crate) fn emit_alloc_word_obj(em: &mut FnEmitter<'_, '_>, kind: u32, word: u64) {
    em.f.instruction(&Instruction::I32Const(16));
    em.f.instruction(&Instruction::Call(super::arena::FN_ARENA_ALLOC));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(kind as i32));
    em.f.instruction(&Instruction::I32Store(mem0(0, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(0));
    em.f.instruction(&Instruction::I32Store(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I64Const(word as i64));
    em.f.instruction(&Instruction::I64Store(mem0(8, 3)));
    em.f.instruction(&Instruction::I64Const(
        (TAG_MASK | (TAG_PTR << TAG_SHIFT)) as i64,
    ));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I64ExtendI32U);
    em.f.instruction(&Instruction::I64Or);
}

pub(crate) fn emit_load_source(em: &mut FnEmitter<'_, '_>, src: ValueSource) {
    match src {
        ValueSource::Slot(slot) => {
            let s = em.slot(slot);
            em.f.instruction(&Instruction::LocalGet(s));
        }
        ValueSource::Immediate(imm) => emit_load_immediate(em, imm),
        ValueSource::Cell(var_slot) => {
            let s = em.slot(var_slot);
            em.f.instruction(&Instruction::LocalGet(s));
            emit_expect_tag_ptr_kind(em, OBJ_VAR_CELL);
            em.f.instruction(&Instruction::I64Load(mem0(8, 3)));
        }
    }
}

pub(crate) fn emit_expect_tag_ptr_kind(em: &mut FnEmitter<'_, '_>, expected_kind: u32) {
    // Expects Val64 on stack; leaves i32 ptr on stack or bails BAILOUT_GUARD.
    em.f.instruction(&Instruction::LocalTee(em.s_i64_2));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_PTR) as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_2));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_2));
    em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
    em.f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
    em.f.instruction(&Instruction::I32And);
    em.f.instruction(&Instruction::I32Const(expected_kind as i32));
    em.f.instruction(&Instruction::I32Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
}

pub(crate) fn emit_binary_compute(
    em: &mut FnEmitter<'_, '_>,
    op: BinOp,
    left: ValueSource,
    right: ValueSource,
) {
    emit_load_source(em, left);
    em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
    emit_load_source(em, right);
    em.f.instruction(&Instruction::LocalSet(em.s_i64_1));

    match op {
        BinOp::Arith(arith, Num::Int) if arith != Arith::Pow => {
            emit_int_arith(em, arith);
        }
        BinOp::Arith(arith, Num::Float)
            if matches!(arith, Arith::Add | Arith::Sub | Arith::Mul | Arith::Div) =>
        {
            emit_float_arith(em, arith);
        }
        BinOp::And | BinOp::Or => {
            emit_bool_logic(em, op == BinOp::And);
        }
        BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            emit_fast_compare(em, op);
        }
        _ => {
            emit_prim_binary_fallback(em, op);
        }
    }
}

pub(crate) fn emit_prim_binary_fallback(em: &mut FnEmitter<'_, '_>, op: BinOp) {
    let op_idx = em.ctx.tables.intern_bin_op(op);
    em.f.instruction(&Instruction::I32Const(op_idx));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::Call(IMP_PRIM_BINARY));
    em.f.instruction(&Instruction::LocalSet(em.s_i64_2));
    em.f.instruction(&Instruction::GlobalGet(GL_BAILOUT_CODE));
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_2));
}

pub(crate) fn emit_check_both_tag(em: &mut FnEmitter<'_, '_>, tag: u64) {
    let expected = ((0x3FFF << 4) | tag) as i64;
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(expected));
    em.f.instruction(&Instruction::I64Ne);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(expected));
    em.f.instruction(&Instruction::I64Ne);
    em.f.instruction(&Instruction::I32Or);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
}

pub(crate) fn emit_box_i32(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&Instruction::I64ExtendI32U);
    em.f.instruction(&Instruction::I64Const(
        (TAG_MASK | (TAG_INT << TAG_SHIFT)) as i64,
    ));
    em.f.instruction(&Instruction::I64Or);
}

pub(crate) fn emit_box_bool(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&Instruction::I64ExtendI32U);
    em.f.instruction(&Instruction::I64Const(
        (TAG_MASK | (TAG_BOOL << TAG_SHIFT)) as i64,
    ));
    em.f.instruction(&Instruction::I64Or);
}

fn emit_int_arith(em: &mut FnEmitter<'_, '_>, arith: Arith) {
    emit_check_both_tag(em, TAG_INT);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1));

    match arith {
        Arith::Add => {
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
            em.f.instruction(&Instruction::I32Add);
        }
        Arith::Sub => {
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
            em.f.instruction(&Instruction::I32Sub);
        }
        Arith::Mul => {
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
            em.f.instruction(&Instruction::I32Mul);
        }
        Arith::Div | Arith::Rem => {
            em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
            em.f.instruction(&Instruction::I32Eqz);
            em.push_if(BlockType::Result(ValType::I32));
            em.f.instruction(&Instruction::I32Const(0));
            em.push_else();
            em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
            em.f.instruction(&Instruction::I32Const(-1));
            em.f.instruction(&Instruction::I32Eq);
            em.push_if(BlockType::Result(ValType::I32));
            if arith == Arith::Div {
                em.f.instruction(&Instruction::I32Const(0));
                em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
                em.f.instruction(&Instruction::I32Sub);
            } else {
                em.f.instruction(&Instruction::I32Const(0));
            }
            em.push_else();
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
            em.f.instruction(&if arith == Arith::Div {
                Instruction::I32DivS
            } else {
                Instruction::I32RemS
            });
            em.pop_end();
            em.pop_end();
        }
        Arith::Pow => unreachable!(),
    }
    emit_box_i32(em);
}

fn emit_float_arith(em: &mut FnEmitter<'_, '_>, arith: Arith) {
    // Ensure both are unboxed f64 (not tagged).
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64And);
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64And);
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.f.instruction(&Instruction::I32Or);
    em.push_if(BlockType::Result(ValType::I64));
    emit_prim_binary_fallback(em, BinOp::Arith(arith, Num::Float));
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::F64ReinterpretI64);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::F64ReinterpretI64);
    em.f.instruction(&match arith {
        Arith::Add => Instruction::F64Add,
        Arith::Sub => Instruction::F64Sub,
        Arith::Mul => Instruction::F64Mul,
        Arith::Div => Instruction::F64Div,
        _ => unreachable!(),
    });
    em.f.instruction(&Instruction::I64ReinterpretF64);
    em.f.instruction(&Instruction::LocalTee(em.s_i64_2));
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64And);
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.push_if(BlockType::Result(ValType::I64));
    em.f.instruction(&Instruction::I64Const(f64::NAN.to_bits() as i64));
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_2));
    em.pop_end();
    em.pop_end();
}
