//! Comparison, branch, boolean logic, and unary negation Wasm codegen for native regions.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::BinOp;
use flick_core::numeric::Num;
use wasm_encoder::{BlockType, Instruction, ValType};

use super::arena::{GL_BAILOUT_CODE, mem0};
use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::emit_ops_arith::{
    IMP_PRIM_INTRINSIC, emit_binary_compute, emit_box_bool, emit_box_i32, emit_box_i64,
    emit_check_both_tag, emit_load_i64_source, emit_prim_binary_fallback, is_int64_source,
    push_ops,
};
use super::layout::{
    BAILOUT_GUARD, OBJ_I64, OBJ_KIND_MASK, OBJ_U64, TAG_BOOL, TAG_INT, TAG_MASK, TAG_PTR, TAG_UNIT,
};
use crate::opcode::{Instr, ValueSource};

pub(crate) fn emit_i64_cmp_i32(em: &mut FnEmitter<'_, '_>, op: BinOp, signed: bool) {
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i64_0),
            Instruction::LocalGet(em.s_i64_1),
            match (op, signed) {
                (BinOp::Eq, _) => Instruction::I64Eq,
                (BinOp::NotEq, _) => Instruction::I64Ne,
                (BinOp::Lt, true) => Instruction::I64LtS,
                (BinOp::Le, true) => Instruction::I64LeS,
                (BinOp::Gt, true) => Instruction::I64GtS,
                (BinOp::Ge, true) => Instruction::I64GeS,
                (BinOp::Lt, false) => Instruction::I64LtU,
                (BinOp::Le, false) => Instruction::I64LeU,
                (BinOp::Gt, false) => Instruction::I64GtU,
                (BinOp::Ge, false) => Instruction::I64GeU,
                _ => unreachable!(),
            },
        ],
    );
}

pub(crate) fn emit_bool_logic(em: &mut FnEmitter<'_, '_>, is_and: bool) {
    emit_check_both_tag(em, TAG_BOOL);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&if is_and {
        Instruction::I32And
    } else {
        Instruction::I32Or
    });
    emit_box_bool(em);
}

#[expect(
    clippy::too_many_lines,
    reason = "inline numeric/bool/unit fast compare dispatcher"
)]
pub(crate) fn emit_fast_compare(em: &mut FnEmitter<'_, '_>, source_op: BinOp) {
    let op = equality(source_op);
    // Fast inline path for two Ints, two Floats, two Bools, or two Units; fallback otherwise.
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64And);
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64And);
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.f.instruction(&Instruction::I32And);
    em.push_if(BlockType::Result(ValType::I64));

    // Both unboxed Float (f64)
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::F64ReinterpretI64);
    em.f.instruction(&Instruction::LocalSet(em.s_f64_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::F64ReinterpretI64);
    em.f.instruction(&Instruction::LocalSet(em.s_f64_1));
    match op {
        BinOp::Eq | BinOp::NotEq => {
            em.f.instruction(&Instruction::LocalGet(em.s_f64_0));
            em.f.instruction(&Instruction::LocalGet(em.s_f64_1));
            em.f.instruction(&Instruction::F64Eq);
            if op == source_op {
                // SameValueZero: (a == b) || (a.is_nan() && b.is_nan())
                em.f.instruction(&Instruction::LocalGet(em.s_f64_0));
                em.f.instruction(&Instruction::LocalGet(em.s_f64_0));
                em.f.instruction(&Instruction::F64Ne);
                em.f.instruction(&Instruction::LocalGet(em.s_f64_1));
                em.f.instruction(&Instruction::LocalGet(em.s_f64_1));
                em.f.instruction(&Instruction::F64Ne);
                em.f.instruction(&Instruction::I32And);
                em.f.instruction(&Instruction::I32Or);
            }
            if op == BinOp::NotEq {
                em.f.instruction(&Instruction::I32Eqz);
            }
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            em.f.instruction(&Instruction::LocalGet(em.s_f64_0));
            em.f.instruction(&Instruction::LocalGet(em.s_f64_1));
            em.f.instruction(&match op {
                BinOp::Lt => Instruction::F64Lt,
                BinOp::Le => Instruction::F64Le,
                BinOp::Gt => Instruction::F64Gt,
                BinOp::Ge => Instruction::F64Ge,
                _ => unreachable!(),
            });
        }
        _ => unreachable!(),
    }
    emit_box_bool(em);

    em.push_else();
    // Both TAG_INT?
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_INT) as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_INT) as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.f.instruction(&Instruction::I32And);
    em.push_if(BlockType::Result(ValType::I64));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&match op {
        BinOp::Eq => Instruction::I32Eq,
        BinOp::NotEq => Instruction::I32Ne,
        BinOp::Lt => Instruction::I32LtS,
        BinOp::Le => Instruction::I32LeS,
        BinOp::Gt => Instruction::I32GtS,
        BinOp::Ge => Instruction::I32GeS,
        _ => unreachable!(),
    });
    emit_box_bool(em);
    em.push_else();
    if matches!(op, BinOp::Eq | BinOp::NotEq) {
        // Check if both are Bool or both are Unit
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::I64Const(46));
        em.f.instruction(&Instruction::I64ShrU);
        em.f.instruction(&Instruction::LocalTee(em.s_i64_2));
        em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_BOOL) as i64));
        em.f.instruction(&Instruction::I64Eq);
        em.f.instruction(&Instruction::LocalGet(em.s_i64_2));
        em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_UNIT) as i64));
        em.f.instruction(&Instruction::I64Eq);
        em.f.instruction(&Instruction::I32Or);
        em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
        em.f.instruction(&Instruction::I64Const(46));
        em.f.instruction(&Instruction::I64ShrU);
        em.f.instruction(&Instruction::LocalGet(em.s_i64_2));
        em.f.instruction(&Instruction::I64Eq);
        em.f.instruction(&Instruction::I32And);
        em.push_if(BlockType::Result(ValType::I64));
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
        em.f.instruction(&if op == BinOp::Eq {
            Instruction::I64Eq
        } else {
            Instruction::I64Ne
        });
        emit_box_bool(em);
        em.push_else();
        emit_ptr_word_compare_or_fallback(em, source_op);
        em.pop_end();
    } else {
        emit_ptr_word_compare_or_fallback(em, source_op);
    }
    em.pop_end();
    em.pop_end();
}

/// `===` as `==`, which differs from it only for `NaN`.
const fn equality(op: BinOp) -> BinOp {
    match op {
        BinOp::Same => BinOp::Eq,
        BinOp::NotSame => BinOp::NotEq,
        _ => op,
    }
}

fn emit_ptr_word_compare_or_fallback(em: &mut FnEmitter<'_, '_>, op: BinOp) {
    if em.ctx.reads_heap() {
        // which also takes the operands
        emit_prim_binary_fallback(em, op);
        return;
    }
    let ptr_tag = ((0x3FFF << 4) | TAG_PTR) as i64;
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i64_0),
            Instruction::I64Const(46),
            Instruction::I64ShrU,
            Instruction::I64Const(ptr_tag),
            Instruction::I64Eq,
            Instruction::LocalGet(em.s_i64_1),
            Instruction::I64Const(46),
            Instruction::I64ShrU,
            Instruction::I64Const(ptr_tag),
            Instruction::I64Eq,
            Instruction::I32And,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_1));
    em.emit_object_address();
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.emit_object_address();
    push_ops(
        em,
        &[
            Instruction::LocalTee(em.s_i32_0),
            Instruction::I32Load(mem0(0, 2)),
            Instruction::I32Const(OBJ_KIND_MASK as i32),
            Instruction::I32And,
            Instruction::LocalTee(em.s_i32_2),
            Instruction::LocalGet(em.s_i32_1),
            Instruction::I32Load(mem0(0, 2)),
            Instruction::I32Const(OBJ_KIND_MASK as i32),
            Instruction::I32And,
            Instruction::I32Eq,
            Instruction::LocalGet(em.s_i32_2),
            Instruction::I32Const(OBJ_I64 as i32),
            Instruction::I32Eq,
            Instruction::LocalGet(em.s_i32_2),
            Instruction::I32Const(OBJ_U64 as i32),
            Instruction::I32Eq,
            Instruction::I32Or,
            Instruction::I32And,
        ],
    );
    em.push_if(BlockType::Result(ValType::I64));
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I64Load(mem0(8, 3)),
            Instruction::LocalSet(em.s_i64_0),
            Instruction::LocalGet(em.s_i32_1),
            Instruction::I64Load(mem0(8, 3)),
            Instruction::LocalSet(em.s_i64_1),
            Instruction::LocalGet(em.s_i32_2),
            Instruction::I32Const(OBJ_I64 as i32),
            Instruction::I32Eq,
        ],
    );
    em.push_if(BlockType::Result(ValType::I32));
    emit_i64_cmp_i32(em, equality(op), true);
    em.push_else();
    emit_i64_cmp_i32(em, equality(op), false);
    em.pop_end();
    emit_box_bool(em);
    em.push_else();
    emit_prim_binary_fallback(em, op);
    em.pop_end();
    em.push_else();
    emit_prim_binary_fallback(em, op);
    em.pop_end();
}

pub(crate) fn emit_compare_branch(
    em: &mut FnEmitter<'_, '_>,
    op: BinOp,
    left: ValueSource,
    right: ValueSource,
    then_pc: usize,
    else_pc: usize,
) {
    if matches!(
        op,
        BinOp::Eq | BinOp::NotEq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
    ) && (is_int64_source(em, left) || is_int64_source(em, right))
    {
        emit_load_i64_source(em, left);
        em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
        emit_load_i64_source(em, right);
        em.f.instruction(&Instruction::LocalSet(em.s_i64_1));
        emit_i64_cmp_i32(em, op, true);
        em.push_if(BlockType::Empty);
        emit_fuel_tick(&mut em.f);
        em.jump_to_pc(then_pc);
        em.push_else();
        emit_fuel_tick(&mut em.f);
        em.jump_to_pc(else_pc);
        em.pop_end();
        return;
    }

    emit_binary_compute(em, op, left, right);
    em.f.instruction(&Instruction::LocalTee(em.s_i64_2));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_BOOL) as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i64_2));
    em.f.instruction(&Instruction::I32WrapI64);
    em.push_if(BlockType::Empty);
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(then_pc);
    em.push_else();
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(else_pc);
    em.pop_end();
}

pub(crate) fn emit_neg_or_not(em: &mut FnEmitter<'_, '_>, instr: &Instr) {
    match instr {
        Instr::Not { dst, src } => {
            let s = em.slot(*src);
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
            em.f.instruction(&Instruction::I64Const(46));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_BOOL) as i64));
            em.f.instruction(&Instruction::I64Ne);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
            em.f.instruction(&Instruction::I64Const(1));
            em.f.instruction(&Instruction::I64Xor);
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        Instr::Neg { dst, num, src } => {
            let s = em.slot(*src);
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
            match num {
                Num::Int => {
                    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
                    em.f.instruction(&Instruction::I64Const(46));
                    em.f.instruction(&Instruction::I64ShrU);
                    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_INT) as i64));
                    em.f.instruction(&Instruction::I64Ne);
                    em.push_if(BlockType::Empty);
                    em.emit_bail(BAILOUT_GUARD);
                    em.pop_end();
                    em.f.instruction(&Instruction::I32Const(0));
                    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
                    em.f.instruction(&Instruction::I32WrapI64);
                    em.f.instruction(&Instruction::I32Sub);
                    emit_box_i32(em);
                }
                Num::Int64 => {
                    em.f.instruction(&Instruction::I64Const(0));
                    emit_load_i64_source(em, ValueSource::Slot(*src));
                    em.f.instruction(&Instruction::I64Sub);
                    if !em.ctx.facts.is_unboxed_i64(em.code, *dst) {
                        emit_box_i64(em);
                    }
                }
                Num::Float => {
                    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
                    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
                    em.f.instruction(&Instruction::I64And);
                    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
                    em.f.instruction(&Instruction::I64Eq);
                    em.push_if(BlockType::Empty);
                    em.emit_bail(BAILOUT_GUARD);
                    em.pop_end();
                    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
                    em.f.instruction(&Instruction::F64ReinterpretI64);
                    em.f.instruction(&Instruction::F64Neg);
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
                }
                _ => {
                    let kidx = em
                        .ctx
                        .tables
                        .intern_intrinsic(super::layout::RegionIntrinsic::Neg(*num));
                    em.f.instruction(&Instruction::I32Const(super::layout::SCRATCH_ARGS_ADDR));
                    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
                    em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
                    em.f.instruction(&Instruction::I32Const(kidx));
                    em.f.instruction(&Instruction::I32Const(1));
                    em.f.instruction(&Instruction::Call(IMP_PRIM_INTRINSIC));
                    em.f.instruction(&Instruction::LocalSet(em.s_i64_2));
                    em.f.instruction(&Instruction::GlobalGet(GL_BAILOUT_CODE));
                    em.push_if(BlockType::Empty);
                    em.f.instruction(&Instruction::I64Const(0));
                    em.f.instruction(&Instruction::Return);
                    em.pop_end();
                    em.f.instruction(&Instruction::LocalGet(em.s_i64_2));
                }
            }
            let d = em.slot(*dst);
            em.f.instruction(&Instruction::LocalSet(d));
        }
        _ => unreachable!(),
    }
}
