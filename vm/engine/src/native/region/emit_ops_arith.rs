//! Arithmetic, comparison, and `ValueSource` Wasm codegen for native pure regions.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::BinOp;
use flick_core::numeric::{Arith, Num};
use flick_vm_core::flat::FlatVal;
use wasm_encoder::{BlockType, Instruction, ValType};

use super::arena::{GL_BAILOUT_CODE, mem0};
use super::emit_calls::FnEmitter;
use super::emit_ops_cmp::{emit_bool_logic, emit_fast_compare, emit_i64_cmp_i32};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::heap::numbers::emit_operator;
use super::layout::{
    BAILOUT_GUARD, OBJ_BOXED_F64, OBJ_I64, OBJ_KIND_MASK, OBJ_U64, OBJ_VAR_CELL, SMALL_FLOAT32,
    SMALL_INT8, SMALL_INT16, SMALL_UINT8, SMALL_UINT16, SMALL_UINT32, TAG_BOOL, TAG_INT, TAG_MASK,
    TAG_PTR, TAG_SHIFT, val_bool, val_int, val_small_num, val_unit,
};
use crate::opcode::{Immediate, ValueSource};

pub(crate) const IMP_PRIM_BINARY: u32 = 0;
pub(crate) const IMP_PRIM_INTRINSIC: u32 = 1;
pub(crate) const IMP_PRIM_MATCH: u32 = 2;
pub(crate) const IMP_PRIM_RECORD_UPDATE: u32 = 3;

pub(crate) fn push_ops(em: &mut FnEmitter<'_, '_>, ops: &[Instruction<'_>]) {
    for op in ops {
        em.f.instruction(op);
    }
}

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
        // an arena keeps the sign in the other bits too
        Immediate::Int8(v) if em.ctx.reads_heap() => {
            let value = FlatVal::from_int8(v);
            (em.f).instruction(&Instruction::I64Const(value.raw().cast_signed()));
        }
        Immediate::Int16(v) if em.ctx.reads_heap() => {
            let value = FlatVal::from_int16(v);
            (em.f).instruction(&Instruction::I64Const(value.raw().cast_signed()));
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
    em.f.instruction(&Instruction::I64Const(word as i64));
    emit_box_word_obj(em, kind);
}

/// Boxes the `i64` payload on top of the stack into a 16-byte word object
/// (`OBJ_I64`, `OBJ_U64`, `OBJ_BOXED_F64`, or `OBJ_BOXED_AGG`). Clobbers `s_i64_2` and `s_i32_0`.
pub(crate) fn emit_box_word_obj(em: &mut FnEmitter<'_, '_>, kind: u32) {
    if em.ctx.reads_heap() {
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        if matches!(kind, OBJ_I64 | OBJ_U64) {
            super::heap::wide::emit_make(em, kind);
            return;
        }
        emit_no_arena(em);
        return;
    }
    push_ops(
        em,
        &[
            Instruction::LocalSet(em.s_i64_2),
            Instruction::I32Const(16),
            Instruction::Call(super::arena::FN_ARENA_ALLOC),
            Instruction::LocalTee(em.s_i32_0),
            Instruction::I32Eqz,
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(em, &[Instruction::I64Const(0), Instruction::Return]);
    em.pop_end();
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Const(kind as i32),
            Instruction::I32Store(mem0(0, 2)),
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Const(0),
            Instruction::I32Store(mem0(4, 2)),
            Instruction::LocalGet(em.s_i32_0),
            Instruction::LocalGet(em.s_i64_2),
            Instruction::I64Store(mem0(8, 3)),
            Instruction::I64Const((TAG_MASK | (TAG_PTR << TAG_SHIFT)) as i64),
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I64ExtendI32U,
            Instruction::I64Or,
        ],
    );
}

/// Bails out of a module over the heap where one with an arena would allocate
/// or ask the host, and stands for the value that would give.
fn emit_no_arena(em: &mut FnEmitter<'_, '_>) {
    em.emit_bail(BAILOUT_GUARD);
    em.f.instruction(&Instruction::I64Const(0));
}

pub(crate) fn emit_box_i64(em: &mut FnEmitter<'_, '_>) {
    emit_box_word_obj(em, OBJ_I64);
}

pub(crate) fn emit_box_u64(em: &mut FnEmitter<'_, '_>) {
    emit_box_word_obj(em, OBJ_U64);
}

pub(crate) fn emit_box_small_num(em: &mut FnEmitter<'_, '_>, subtag: u32) {
    push_ops(
        em,
        &[
            Instruction::I64ExtendI32U,
            Instruction::I64Const(val_small_num(subtag, 0) as i64),
            Instruction::I64Or,
        ],
    );
}

pub(crate) fn emit_unbox_i64(em: &mut FnEmitter<'_, '_>) {
    emit_expect_tag_ptr_kind(em, OBJ_I64);
    em.f.instruction(&Instruction::I64Load(mem0(8, 3)));
}

/// Drops the operand in the local `value` after its number was read. Only the
/// objects of the heap have counts.
#[cfg_attr(
    not(all(feature = "native-regions", not(target_arch = "wasm32"))),
    expect(unused_variables, reason = "there is only the arena")
)]
pub(crate) fn emit_taken(em: &mut FnEmitter<'_, '_>, value: u32) {
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    em.drop_value(value);
}

pub(crate) fn is_int64_source(em: &FnEmitter<'_, '_>, src: ValueSource) -> bool {
    matches!(src, ValueSource::Immediate(Immediate::Int64(_)))
        || matches!(src, ValueSource::Slot(slot) if em.ctx.facts.is_unboxed_i64(em.code, slot))
}

pub(crate) fn emit_load_i64_source(em: &mut FnEmitter<'_, '_>, src: ValueSource) {
    match src {
        ValueSource::Immediate(Immediate::Int64(v)) => {
            em.f.instruction(&Instruction::I64Const(v));
        }
        ValueSource::Immediate(_) => {
            em.emit_bail(BAILOUT_GUARD);
        }
        ValueSource::Slot(slot) if em.ctx.facts.is_unboxed_i64(em.code, slot) => {
            let s = em.slot(slot);
            em.f.instruction(&Instruction::LocalGet(s));
        }
        ValueSource::Slot(slot) => {
            let s = em.slot(slot);
            em.f.instruction(&Instruction::LocalGet(s));
            emit_unbox_i64(em);
            emit_taken(em, s);
        }
        ValueSource::Cell(var_slot) => {
            let s = em.slot(var_slot);
            em.f.instruction(&Instruction::LocalGet(s));
            emit_expect_tag_ptr_kind(em, OBJ_VAR_CELL);
            em.f.instruction(&Instruction::I64Load(mem0(8, 3)));
            emit_unbox_i64(em);
        }
    }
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
    em.emit_object_address();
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
    emit_binary_compute_into(em, op, left, right, false);
}

pub(crate) fn emit_binary_compute_into(
    em: &mut FnEmitter<'_, '_>,
    op: BinOp,
    left: ValueSource,
    right: ValueSource,
    unboxed_dst: bool,
) {
    if let BinOp::Arith(arith, Num::Int64) = op
        && arith != Arith::Pow
    {
        emit_load_i64_source(em, left);
        em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
        emit_load_i64_source(em, right);
        em.f.instruction(&Instruction::LocalSet(em.s_i64_1));
        emit_signed_int_arith(em, arith, true);
        if !unboxed_dst {
            emit_box_i64(em);
        }
        return;
    }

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
        emit_box_bool(em);
        return;
    }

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
        BinOp::Eq
        | BinOp::NotEq
        | BinOp::Same
        | BinOp::NotSame
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge => {
            emit_fast_compare(em, op);
        }
        _ => {
            emit_prim_binary_fallback(em, op);
        }
    }
}

pub(crate) fn emit_prim_binary_fallback(em: &mut FnEmitter<'_, '_>, op: BinOp) {
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    if em.ctx.reads_heap() {
        if emit_operator(em, op).is_none() {
            emit_no_arena(em);
        }
        return;
    }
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
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i64_0),
            Instruction::I32WrapI64,
            Instruction::LocalSet(em.s_i32_0),
            Instruction::LocalGet(em.s_i64_1),
            Instruction::I32WrapI64,
            Instruction::LocalSet(em.s_i32_1),
        ],
    );
    emit_signed_int_arith(em, arith, false);
    emit_box_i32(em);
}

/// Emits wrapping signed arithmetic (`Add`, `Sub`, `Mul`, `Div`, `Rem`) matching
/// `flick_backend_support::numeric::{int_arith,int64_arith}` (`b == 0 -> 0`,
/// `b == -1 -> 0 - a` / `0`). Reads `(s_i32_0, s_i32_1)` or `(s_i64_0, s_i64_1)`.
fn emit_signed_int_arith(em: &mut FnEmitter<'_, '_>, arith: Arith, is_64: bool) {
    let (a_loc, b_loc) = if is_64 {
        (em.s_i64_0, em.s_i64_1)
    } else {
        (em.s_i32_0, em.s_i32_1)
    };
    let binop = match (arith, is_64) {
        (Arith::Add, true) => Instruction::I64Add,
        (Arith::Add, false) => Instruction::I32Add,
        (Arith::Sub, true) => Instruction::I64Sub,
        (Arith::Sub, false) => Instruction::I32Sub,
        (Arith::Mul, true) => Instruction::I64Mul,
        (Arith::Mul, false) => Instruction::I32Mul,
        (Arith::Div | Arith::Rem, _) => {
            emit_signed_int_div_rem(em, arith == Arith::Div, is_64);
            return;
        }
        (Arith::Pow, _) => unreachable!(),
    };
    push_ops(
        em,
        &[
            Instruction::LocalGet(a_loc),
            Instruction::LocalGet(b_loc),
            binop,
        ],
    );
}

fn emit_signed_int_div_rem(em: &mut FnEmitter<'_, '_>, is_div: bool, is_64: bool) {
    let (a_loc, b_loc, vt) = if is_64 {
        (em.s_i64_0, em.s_i64_1, ValType::I64)
    } else {
        (em.s_i32_0, em.s_i32_1, ValType::I32)
    };
    let zero = if is_64 {
        Instruction::I64Const(0)
    } else {
        Instruction::I32Const(0)
    };
    let neg1 = if is_64 {
        Instruction::I64Const(-1)
    } else {
        Instruction::I32Const(-1)
    };
    push_ops(
        em,
        &[
            Instruction::LocalGet(b_loc),
            if is_64 {
                Instruction::I64Eqz
            } else {
                Instruction::I32Eqz
            },
        ],
    );
    em.push_if(BlockType::Result(vt));
    em.f.instruction(&zero);
    em.push_else();
    push_ops(
        em,
        &[
            Instruction::LocalGet(b_loc),
            neg1,
            if is_64 {
                Instruction::I64Eq
            } else {
                Instruction::I32Eq
            },
        ],
    );
    em.push_if(BlockType::Result(vt));
    if is_div {
        push_ops(
            em,
            &[
                zero,
                Instruction::LocalGet(a_loc),
                if is_64 {
                    Instruction::I64Sub
                } else {
                    Instruction::I32Sub
                },
            ],
        );
    } else {
        em.f.instruction(&zero);
    }
    em.push_else();
    push_ops(
        em,
        &[
            Instruction::LocalGet(a_loc),
            Instruction::LocalGet(b_loc),
            match (is_div, is_64) {
                (true, true) => Instruction::I64DivS,
                (true, false) => Instruction::I32DivS,
                (false, true) => Instruction::I64RemS,
                (false, false) => Instruction::I32RemS,
            },
        ],
    );
    em.pop_end();
    em.pop_end();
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
    emit_box_float(em);
    em.pop_end();
}

/// Makes a value of the float on the stack.
pub(super) fn emit_box_float(em: &mut FnEmitter<'_, '_>) {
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
