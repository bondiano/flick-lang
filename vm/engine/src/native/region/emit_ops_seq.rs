//! Inline linear-memory list iterator (`SeqOpen` / `SeqNext`) Wasm codegen for native regions.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::memory::{Intrinsic, ValueRep};
use wasm_encoder::{BlockType, Instruction};

use super::arena::{FN_ARENA_ALLOC, GL_BAILOUT_CODE, mem0};
use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::emit_ops_arith::{IMP_PRIM_INTRINSIC, emit_expect_tag_ptr_kind, push_ops};
use super::emit_ops_data::emit_construct_by_tag_id;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::heap::strings::emit_order;
use super::layout::{
    BAILOUT_GUARD, OBJ_KIND_MASK, OBJ_LIST_ITER, OBJ_LIST_SLICE, OBJ_TAGGED, RegionIntrinsic,
    SCRATCH_ARGS_ADDR, TAG_INT, TAG_MASK, TAG_PTR, TAG_SHIFT,
};

/// Validates that `source` is a flat `$list` or `OBJ_LIST_SLICE`, setting
/// `s_i32_1 = backing_ptr`, `s_i32_2 = offset`, and `s_i32_3 = len`.
fn emit_unpack_list_view(em: &mut FnEmitter<'_, '_>, source: usize) {
    let list_tid = i32::try_from(em.ctx.tables.intern_tag("$list")).expect("list tag");
    let s = em.slot(source);
    em.f.instruction(&Instruction::LocalGet(s));
    em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_PTR) as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
    em.f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
    em.f.instruction(&Instruction::I32And);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::I32Const(list_tid));
    em.f.instruction(&Instruction::I32Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::I32Const(0));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_2));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_3));
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(OBJ_LIST_SLICE as i32));
    em.f.instruction(&Instruction::I32Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_2));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_3));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1));
    em.pop_end();
}

pub(crate) fn emit_seq_open(em: &mut FnEmitter<'_, '_>, dst: usize, source: usize) {
    emit_unpack_list_view(em, source);
    // end = offset + len
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_3));

    em.f.instruction(&Instruction::I32Const(16));
    em.f.instruction(&Instruction::Call(FN_ARENA_ALLOC));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(OBJ_LIST_ITER as i32));
    em.f.instruction(&Instruction::I32Store(mem0(0, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I32Store(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Store(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Store(mem0(12, 2)));

    em.f.instruction(&Instruction::I64Const(
        (TAG_MASK | (TAG_PTR << TAG_SHIFT)) as i64,
    ));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I64ExtendI32U);
    em.f.instruction(&Instruction::I64Or);
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
}

pub(crate) fn emit_seq_next(em: &mut FnEmitter<'_, '_>, dst: usize, iterator: usize) {
    emit_fuel_tick(&mut em.f);
    let s = em.slot(iterator);
    em.f.instruction(&Instruction::LocalGet(s));
    emit_expect_tag_ptr_kind(em, OBJ_LIST_ITER);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::I32LtU);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I32Store(mem0(12, 2)));

    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(3));
    em.f.instruction(&Instruction::I32Shl);
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I64Load(mem0(16, 3)));
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
    let some_tid = em.ctx.tables.intern_tag("Prelude.Option.Some");
    emit_construct_by_tag_id(em, dst, some_tid, false, &[dst], &[], ValueRep::Cell);
    em.push_else();
    let none_tid = em.ctx.tables.intern_tag("Prelude.Option.None");
    emit_construct_by_tag_id(em, dst, none_tid, false, &[], &[], ValueRep::Cell);
    em.pop_end();
}

pub(crate) fn emit_list_get_branch(
    em: &mut FnEmitter<'_, '_>,
    dst: Option<usize>,
    index: usize,
    list: usize,
    some_pc: usize,
    none_pc: usize,
) {
    let idx_slot = em.slot(index);
    em.f.instruction(&Instruction::LocalGet(idx_slot));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_INT) as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(idx_slot));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_0));

    emit_unpack_list_view(em, list);

    // Unsigned `idx < len` simultaneously rejects negative `i32` and `>= len`
    // because arena-resident list lengths fit well below `2^31`.
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I32LtU);
    em.push_if(BlockType::Empty);
    if let Some(d_slot) = dst {
        em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
        em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::I32Add);
        em.f.instruction(&Instruction::I32Const(3));
        em.f.instruction(&Instruction::I32Shl);
        em.f.instruction(&Instruction::I32Add);
        em.f.instruction(&Instruction::I64Load(mem0(16, 3)));
        let d = em.slot(d_slot);
        em.f.instruction(&Instruction::LocalSet(d));
    }
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(some_pc);
    em.push_else();
    emit_fuel_tick(&mut em.f);
    em.jump_to_pc(none_pc);
    em.pop_end();
}

/// Goes on where the order of `s_i32_0` and `s_i32_1` says.
fn emit_three_ways(em: &mut FnEmitter<'_, '_>, lt_pc: usize, eq_pc: usize, gt_pc: usize) {
    let both = [
        Instruction::LocalGet(em.s_i32_0),
        Instruction::LocalGet(em.s_i32_1),
    ];
    push_ops(em, &both);
    em.f.instruction(&Instruction::I32LtS);
    em.push_if(BlockType::Empty);
    em.jump_to_pc(lt_pc);
    em.push_else();
    push_ops(em, &both);
    em.f.instruction(&Instruction::I32GtS);
    em.push_if(BlockType::Empty);
    em.jump_to_pc(gt_pc);
    em.push_else();
    em.jump_to_pc(eq_pc);
    em.pop_end();
    em.pop_end();
}

/// Emits a 3-way fused `CompareOrdBranch` inline for `TAG_INT`, falling back to
/// `IMP_PRIM_INTRINSIC(PrimitiveCompare)` for non-`Int` values.
#[expect(
    clippy::too_many_lines,
    reason = "inline 3-way Int comparison fast path plus PrimitiveCompare fallback"
)]
pub(crate) fn emit_compare_ord_branch(
    em: &mut FnEmitter<'_, '_>,
    left: usize,
    right: usize,
    lt_pc: usize,
    eq_pc: usize,
    gt_pc: usize,
) {
    let ls = em.slot(left);
    let rs = em.slot(right);
    let int_prefix = ((0x3FFF << 4) | TAG_INT) as i64;
    push_ops(
        em,
        &[
            Instruction::LocalGet(ls),
            Instruction::LocalTee(em.s_i64_0),
            Instruction::I64Const(46),
            Instruction::I64ShrU,
            Instruction::I64Const(int_prefix),
            Instruction::I64Eq,
            Instruction::LocalGet(rs),
            Instruction::LocalTee(em.s_i64_1),
            Instruction::I64Const(46),
            Instruction::I64ShrU,
            Instruction::I64Const(int_prefix),
            Instruction::I64Eq,
            Instruction::I32And,
        ],
    );
    em.push_if(BlockType::Empty);
    emit_fuel_tick(&mut em.f);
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
    emit_three_ways(em, lt_pc, eq_pc, gt_pc);
    em.push_else();
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    if em.ctx.reads_heap() {
        emit_order(em, em.s_i64_0, em.s_i64_1);
        push_ops(
            em,
            &[
                Instruction::LocalSet(em.s_i32_0),
                Instruction::I32Const(0),
                Instruction::LocalSet(em.s_i32_1),
            ],
        );
        emit_fuel_tick(&mut em.f);
        emit_three_ways(em, lt_pc, eq_pc, gt_pc);
        em.pop_end();
        return;
    }
    let lt_tid = i32::try_from(em.ctx.tables.intern_tag("Prelude.Ordering.LT")).expect("lt tid");
    let gt_tid = i32::try_from(em.ctx.tables.intern_tag("Prelude.Ordering.GT")).expect("gt tid");
    let kidx = em
        .ctx
        .tables
        .intern_intrinsic(RegionIntrinsic::Intrinsic(Intrinsic::PrimitiveCompare));
    push_ops(
        em,
        &[
            Instruction::I32Const(SCRATCH_ARGS_ADDR),
            Instruction::LocalGet(em.s_i64_0),
            Instruction::I64Store(mem0(0, 3)),
            Instruction::I32Const(SCRATCH_ARGS_ADDR + 8),
            Instruction::LocalGet(em.s_i64_1),
            Instruction::I64Store(mem0(0, 3)),
            Instruction::I32Const(kidx),
            Instruction::I32Const(2),
            Instruction::Call(IMP_PRIM_INTRINSIC),
            Instruction::LocalSet(em.s_i64_2),
            Instruction::GlobalGet(GL_BAILOUT_CODE),
        ],
    );
    em.push_if(BlockType::Empty);
    push_ops(em, &[Instruction::I64Const(0), Instruction::Return]);
    em.pop_end();
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i64_2),
            Instruction::I32WrapI64,
            Instruction::I32Load(mem0(4, 2)),
            Instruction::LocalTee(em.s_i32_0),
            Instruction::I32Const(lt_tid),
            Instruction::I32Eq,
        ],
    );
    em.push_if(BlockType::Empty);
    em.jump_to_pc(lt_pc);
    em.push_else();
    push_ops(
        em,
        &[
            Instruction::LocalGet(em.s_i32_0),
            Instruction::I32Const(gt_tid),
            Instruction::I32Eq,
        ],
    );
    em.push_if(BlockType::Empty);
    em.jump_to_pc(gt_pc);
    em.push_else();
    em.jump_to_pc(eq_pc);
    em.pop_end();
    em.pop_end();
    em.pop_end();
}
