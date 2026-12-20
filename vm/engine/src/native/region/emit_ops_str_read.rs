//! Inline native Wasm codegen for fused checked string reads (`#2111`, `#2118`):
//! `String.char_code_at`, `String.code_point_at`, `String.char_at`, and `String.at`.

#![cfg(feature = "wasm-region-emit")]

use wasm_encoder::{BlockType, Instruction};

use super::arena::{FN_ARENA_ALLOC, GL_BAILOUT_CODE, mem0};
use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::emit_ops_arith::{IMP_PRIM_INTRINSIC, push_ops};
use super::layout::{
    BAILOUT_GUARD, OBJ_FLAG_STRING_ASCII, OBJ_KIND_MASK, OBJ_STRING, OBJ_UTF16, RegionIntrinsic,
    SCRATCH_ARGS_ADDR, TAG_INT, TAG_MASK, TAG_PTR, TAG_SHIFT,
};
use crate::opcode::StringReadKind;

fn emit_adjust_at_index(em: &mut FnEmitter<'_, '_>, kind: StringReadKind) {
    if kind != StringReadKind::At {
        return;
    }
    // `len` (`s_i32_3`) fits well below `2^31` in the 64 MiB arena, so for any
    // negative `i32` `idx`, `idx + len` never wraps signed `i32` and the
    // subsequent unsigned `idx < len` check rejects `idx < -len`.
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Const(0),
            Instruction::I32LtS,
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_0),
            Instruction::LocalGet(em.s_i32_3),
            Instruction::I32Add,
            Instruction::LocalSet(em.s_i32_0),
        ],
    );
    em.pop_end();
}

/// Allocates a 16-byte arena string for the single UTF-16 code unit in
/// `em.s_i32_0` (ASCII `OBJ_STRING` when `< 128`, `OBJ_UTF16` otherwise) and
/// stores the tagged pointer into `dst_slot`.
fn emit_alloc_single_unit(em: &mut FnEmitter<'_, '_>, dst_slot: usize) {
    push_ops(
        em,
        &[
            Instruction::I32Const(16),
            Instruction::Call(FN_ARENA_ALLOC),
            Instruction::LocalTee(em.s_i32_1),
            Instruction::I32Eqz,
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(em, &[Instruction::I64Const(0), Instruction::Return]);
    em.pop_end();

    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_1),
            Instruction::I32Const(1),
            Instruction::I32Store(mem0(4, 2)),
            Instruction::LocalGet(em.s_i32_1),
            Instruction::I64Const(0),
            Instruction::I64Store(mem0(8, 3)),
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Const(128),
            Instruction::I32LtU,
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_1),
            Instruction::I32Const((OBJ_STRING | OBJ_FLAG_STRING_ASCII) as i32),
            Instruction::I32Store(mem0(0, 2)),
            Instruction::LocalGet(em.s_i32_1),
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Store8(mem0(8, 0)),
        ],
    );
    em.push_else();
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_1),
            Instruction::I32Const(OBJ_UTF16 as i32),
            Instruction::I32Store(mem0(0, 2)),
            Instruction::LocalGet(em.s_i32_1),
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Store16(mem0(8, 1)),
        ],
    );
    em.pop_end();

    let d = em.slot(dst_slot);
    let ptr_tag_bits = (TAG_MASK | (TAG_PTR << TAG_SHIFT)) as i64;
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_1),
            Instruction::I64ExtendI32U,
            Instruction::I64Const(ptr_tag_bits),
            Instruction::I64Or,
            Instruction::LocalSet(d),
        ],
    );
}

fn emit_ascii_payload(em: &mut FnEmitter<'_, '_>, kind: StringReadKind, d_slot: usize) {
    let int_tag_bits = (TAG_MASK | (TAG_INT << TAG_SHIFT)) as i64;
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_1),
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Add,
            Instruction::I32Load8U(mem0(8, 0)),
        ],
    );
    match kind {
        StringReadKind::CharCodeAt | StringReadKind::CodePointAt => {
            let d = em.slot(d_slot);
            push_ops(
                em,
                &[
                    Instruction::I64ExtendI32U,
                    Instruction::I64Const(int_tag_bits),
                    Instruction::I64Or,
                    Instruction::LocalSet(d),
                ],
            );
        }
        StringReadKind::CharAt | StringReadKind::At => {
            em.f.instruction(&Instruction::LocalSet(em.s_i32_0));
            emit_alloc_single_unit(em, d_slot);
        }
    }
}

fn emit_utf16_code_point_at(em: &mut FnEmitter<'_, '_>, d_slot: usize) {
    let int_tag_bits = (TAG_MASK | (TAG_INT << TAG_SHIFT)) as i64;
    // Decode UTF-16 code unit, combining valid surrogate pairs inline.
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_1),
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Const(1),
            Instruction::I32Shl,
            Instruction::I32Add,
            Instruction::I32Load16U(mem0(8, 1)),
            Instruction::LocalTee(em.s_i32_2),
            Instruction::I32Const(0xD800),
            Instruction::I32Sub,
            Instruction::I32Const(0x400),
            Instruction::I32LtU,
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Const(1),
            Instruction::I32Add,
            Instruction::LocalGet(em.s_i32_3),
            Instruction::I32LtU,
            Instruction::I32And,
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_1),
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Const(1),
            Instruction::I32Add,
            Instruction::I32Const(1),
            Instruction::I32Shl,
            Instruction::I32Add,
            Instruction::I32Load16U(mem0(8, 1)),
            Instruction::LocalTee(em.s_i32_0),
            Instruction::I32Const(0xDC00),
            Instruction::I32Sub,
            Instruction::I32Const(0x400),
            Instruction::I32LtU,
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_2),
            Instruction::I32Const(0xD800),
            Instruction::I32Sub,
            Instruction::I32Const(10),
            Instruction::I32Shl,
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Const(0xDC00),
            Instruction::I32Sub,
            Instruction::I32Add,
            Instruction::I32Const(0x10000),
            Instruction::I32Add,
            Instruction::LocalSet(em.s_i32_2),
        ],
    );
    em.pop_end();
    em.pop_end();
    let d = em.slot(d_slot);
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_2),
            Instruction::I64ExtendI32U,
            Instruction::I64Const(int_tag_bits),
            Instruction::I64Or,
            Instruction::LocalSet(d),
        ],
    );
}

fn emit_utf16_payload(em: &mut FnEmitter<'_, '_>, kind: StringReadKind, d_slot: usize) {
    let int_tag_bits = (TAG_MASK | (TAG_INT << TAG_SHIFT)) as i64;
    match kind {
        StringReadKind::CharCodeAt => {
            let d = em.slot(d_slot);
            push_ops(
                em,
                &[
                    Instruction::LocalGet(em.s_i32_1),
                    Instruction::LocalGet(em.s_i32_0),
                    Instruction::I32Const(1),
                    Instruction::I32Shl,
                    Instruction::I32Add,
                    Instruction::I32Load16U(mem0(8, 1)),
                    Instruction::I64ExtendI32U,
                    Instruction::I64Const(int_tag_bits),
                    Instruction::I64Or,
                    Instruction::LocalSet(d),
                ],
            );
        }
        StringReadKind::CodePointAt => emit_utf16_code_point_at(em, d_slot),
        StringReadKind::CharAt | StringReadKind::At => {
            push_ops(
                em,
                &[
                    Instruction::LocalGet(em.s_i32_1),
                    Instruction::LocalGet(em.s_i32_0),
                    Instruction::I32Const(1),
                    Instruction::I32Shl,
                    Instruction::I32Add,
                    Instruction::I32Load16U(mem0(8, 1)),
                    Instruction::LocalSet(em.s_i32_0),
                ],
            );
            emit_alloc_single_unit(em, d_slot);
        }
    }
}

/// Emits a fused bounds-checked string read (`StringCharCodeAtBranch`):
/// inline O(1) fast paths for ASCII `OBJ_STRING` and `OBJ_UTF16` (skipping
/// one-unit string materialization when `dst` is `None`), falling back to
/// `IMP_PRIM_INTRINSIC(StringReadRaw(kind))` for non-ASCII UTF-8 strings.
#[expect(
    clippy::too_many_lines,
    reason = "inline ASCII and UTF-16 fast paths plus UTF-8 host fallback"
)]
pub(crate) fn emit_string_read_branch(
    em: &mut FnEmitter<'_, '_>,
    kind: StringReadKind,
    dst: Option<usize>,
    index: usize,
    string: usize,
    some_pc: usize,
    none_pc: usize,
) {
    let idx_slot = em.slot(index);
    let str_slot = em.slot(string);
    let int_prefix = ((0x3FFF << 4) | TAG_INT) as i64;
    let ptr_prefix = ((0x3FFF << 4) | TAG_PTR) as i64;

    push_ops(
        em,
        &[
            Instruction::LocalGet(idx_slot),
            Instruction::I64Const(46),
            Instruction::I64ShrU,
            Instruction::I64Const(int_prefix),
            Instruction::I64Ne,
        ],
    );
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    push_ops(
        em,
        &[
            Instruction::LocalGet(idx_slot),
            Instruction::I32WrapI64,
            Instruction::LocalSet(em.s_i32_0),
            Instruction::LocalGet(str_slot),
            Instruction::I64Const(46),
            Instruction::I64ShrU,
            Instruction::I64Const(ptr_prefix),
            Instruction::I64Ne,
        ],
    );
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    push_ops(
        em,
        &[
            Instruction::LocalGet(str_slot),
            Instruction::I32WrapI64,
            Instruction::LocalTee(em.s_i32_1),
            Instruction::I32Load(mem0(0, 2)),
            Instruction::LocalTee(em.s_i32_2),
            Instruction::I32Const((OBJ_KIND_MASK | OBJ_FLAG_STRING_ASCII) as i32),
            Instruction::I32And,
            Instruction::I32Const((OBJ_STRING | OBJ_FLAG_STRING_ASCII) as i32),
            Instruction::I32Eq,
        ],
    );
    em.push_if(BlockType::Empty);
    // Fast path 1: ASCII OBJ_STRING — byte index equals UTF-16 code unit index.
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_1),
            Instruction::I32Load(mem0(4, 2)),
            Instruction::LocalSet(em.s_i32_3),
        ],
    );
    emit_adjust_at_index(em, kind);
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_0),
            Instruction::LocalGet(em.s_i32_3),
            Instruction::I32LtU,
        ],
    );
    em.push_if(BlockType::Empty);
    if let Some(d_slot) = dst {
        emit_ascii_payload(em, kind, d_slot);
    }
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(some_pc);
    em.push_else();
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(none_pc);
    em.pop_end();
    em.push_else();
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_2),
            Instruction::I32Const(OBJ_KIND_MASK as i32),
            Instruction::I32And,
            Instruction::LocalTee(em.s_i32_3),
            Instruction::I32Const(OBJ_UTF16 as i32),
            Instruction::I32Eq,
        ],
    );
    em.push_if(BlockType::Empty);
    // Fast path 2: OBJ_UTF16 — direct 16-bit code-unit array.
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_1),
            Instruction::I32Load(mem0(4, 2)),
            Instruction::LocalSet(em.s_i32_3),
        ],
    );
    emit_adjust_at_index(em, kind);
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_0),
            Instruction::LocalGet(em.s_i32_3),
            Instruction::I32LtU,
        ],
    );
    em.push_if(BlockType::Empty);
    if let Some(d_slot) = dst {
        emit_utf16_payload(em, kind, d_slot);
    }
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(some_pc);
    em.push_else();
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(none_pc);
    em.pop_end();
    em.push_else();
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_3),
            Instruction::I32Const(OBJ_STRING as i32),
            Instruction::I32Ne,
        ],
    );
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    // Non-ASCII UTF-8 string fallback via zero-alloc host intrinsic.
    let kidx = em
        .ctx
        .tables
        .intern_intrinsic(RegionIntrinsic::StringReadRaw(kind));
    push_ops(
        em,
        &[
            Instruction::I32Const(SCRATCH_ARGS_ADDR),
            Instruction::LocalGet(idx_slot),
            Instruction::I64Store(mem0(0, 3)),
            Instruction::I32Const(SCRATCH_ARGS_ADDR + 8),
            Instruction::LocalGet(str_slot),
            Instruction::I64Store(mem0(0, 3)),
            Instruction::I32Const(kidx),
            Instruction::I32Const(2),
            Instruction::Call(IMP_PRIM_INTRINSIC),
            Instruction::LocalSet(em.s_i64_0),
            Instruction::GlobalGet(GL_BAILOUT_CODE),
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(em, &[Instruction::I64Const(0), Instruction::Return]);
    em.pop_end();
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i64_0),
            Instruction::I32WrapI64,
            Instruction::LocalTee(em.s_i32_0),
            Instruction::I32Const(0),
            Instruction::I32GeS,
        ],
    );
    em.push_if(BlockType::Empty);
    if let Some(d_slot) = dst {
        match kind {
            StringReadKind::CharCodeAt | StringReadKind::CodePointAt => {
                let d = em.slot(d_slot);
                push_ops(
                    em,
                    &[Instruction::LocalGet(em.s_i64_0), Instruction::LocalSet(d)],
                );
            }
            StringReadKind::CharAt | StringReadKind::At => {
                emit_alloc_single_unit(em, d_slot);
            }
        }
    }
    em.jump_to_pc(some_pc);
    em.push_else();
    em.jump_to_pc(none_pc);
    em.pop_end();
    em.pop_end();
    em.pop_end();
}
