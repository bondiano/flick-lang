//! Empty-list completion, callback loop body, and finalization for [`super::emit_list_cb`].

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::memory::ListCallbackIntrinsic;
use wasm_encoder::{BlockType, Instruction};

use super::arena::mem0;
use super::emit::emit_fuel_tick;
use super::emit_call_ops::emit_indirect_apply;
use super::emit_calls::FnEmitter;
use super::emit_list_cb::{
    CbLocals, emit_alloc_checked, emit_alloc_list_header, emit_alloc_tagged_fields,
    emit_decode_seq, emit_expect_bool, emit_store_tagged_ptr, emit_unpack_option,
};
use super::layout::{TAG_INT, TAG_MASK, TAG_SHIFT, val_bool};

pub(super) fn emit_empty_result(
    em: &mut FnEmitter<'_, '_>,
    op: ListCallbackIntrinsic,
    dst_local: u32,
    l: CbLocals,
    list_tid: i32,
) {
    match op {
        ListCallbackIntrinsic::Fold | ListCallbackIntrinsic::FoldRight => {
            em.f.instruction(&Instruction::LocalGet(l.acc));
            em.f.instruction(&Instruction::LocalSet(dst_local));
        }
        ListCallbackIntrinsic::Any => {
            em.f.instruction(&Instruction::I64Const(val_bool(false) as i64));
            em.f.instruction(&Instruction::LocalSet(dst_local));
        }
        ListCallbackIntrinsic::All => {
            em.f.instruction(&Instruction::I64Const(val_bool(true) as i64));
            em.f.instruction(&Instruction::LocalSet(dst_local));
        }
        ListCallbackIntrinsic::Find | ListCallbackIntrinsic::FindIndex => {
            let none_tid =
                i32::try_from(em.ctx.tables.intern_tag("Prelude.Option.None")).expect("none tid");
            emit_alloc_tagged_fields(em, dst_local, none_tid, &[]);
        }
        ListCallbackIntrinsic::MapIndexed
        | ListCallbackIntrinsic::Filter
        | ListCallbackIntrinsic::FilterMap
        | ListCallbackIntrinsic::FlatMap => {
            emit_alloc_list_header(em, em.s_i32_0, None, None, list_tid);
            emit_store_tagged_ptr(em, em.s_i32_0, dst_local);
        }
        ListCallbackIntrinsic::Partition => {
            let tuple_tid = i32::try_from(em.ctx.tables.intern_tag("$tuple")).expect("tuple tid");
            emit_alloc_list_header(em, em.s_i32_1, None, None, list_tid);
            emit_store_tagged_ptr(em, em.s_i32_1, em.s_i64_1);
            emit_alloc_list_header(em, em.s_i32_2, None, None, list_tid);
            emit_store_tagged_ptr(em, em.s_i32_2, em.s_i64_2);
            emit_alloc_tagged_fields(em, dst_local, tuple_tid, &[em.s_i64_1, em.s_i64_2]);
        }
    }
}

pub(super) fn emit_non_empty_loop(
    em: &mut FnEmitter<'_, '_>,
    op: ListCallbackIntrinsic,
    dst_local: u32,
    l: CbLocals,
    list_tid: i32,
) {
    let some_tid =
        i32::try_from(em.ctx.tables.intern_tag("Prelude.Option.Some")).expect("some tid");
    let none_tid =
        i32::try_from(em.ctx.tables.intern_tag("Prelude.Option.None")).expect("none tid");
    let tuple_tid = i32::try_from(em.ctx.tables.intern_tag("$tuple")).expect("tuple tid");

    emit_prealloc(em, op, l, list_tid, tuple_tid);

    if op == ListCallbackIntrinsic::FoldRight {
        em.f.instruction(&Instruction::LocalGet(l.len));
    } else {
        em.f.instruction(&Instruction::I32Const(0));
    }
    em.f.instruction(&Instruction::LocalSet(l.idx));

    em.push_block(BlockType::Empty); // done_block
    em.push_block(BlockType::Empty); // loop_end
    em.push_loop(BlockType::Empty); // loop

    em.f.instruction(&Instruction::LocalGet(l.idx));
    if op == ListCallbackIntrinsic::FoldRight {
        em.f.instruction(&Instruction::I32Eqz);
    } else {
        em.f.instruction(&Instruction::LocalGet(l.len));
        em.f.instruction(&Instruction::I32GeU);
    }
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::Br(2));
    em.pop_end();

    emit_fuel_tick(&mut em.f);

    // Load elem[idx] (or elem[idx - 1] for FoldRight).
    em.f.instruction(&Instruction::LocalGet(l.base));
    em.f.instruction(&Instruction::LocalGet(l.idx));
    if op == ListCallbackIntrinsic::FoldRight {
        em.f.instruction(&Instruction::I32Const(1));
        em.f.instruction(&Instruction::I32Sub);
    }
    em.f.instruction(&Instruction::I32Const(8));
    em.f.instruction(&Instruction::I32Mul);
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I64Load(mem0(0, 3)));
    em.f.instruction(&Instruction::LocalSet(l.elem));

    emit_invoke_cb(em, op, l);
    emit_step_result(em, op, dst_local, l, some_tid);

    em.f.instruction(&Instruction::LocalGet(l.idx));
    em.f.instruction(&Instruction::I32Const(1));
    if op == ListCallbackIntrinsic::FoldRight {
        em.f.instruction(&Instruction::I32Sub);
    } else {
        em.f.instruction(&Instruction::I32Add);
    }
    em.f.instruction(&Instruction::LocalSet(l.idx));
    em.f.instruction(&Instruction::Br(0));
    em.pop_end(); // loop
    em.pop_end(); // loop_end

    emit_finish_loop(em, op, dst_local, l, list_tid, none_tid, tuple_tid);
    em.pop_end(); // done_block
}

fn emit_prealloc(
    em: &mut FnEmitter<'_, '_>,
    op: ListCallbackIntrinsic,
    l: CbLocals,
    list_tid: i32,
    tuple_tid: i32,
) {
    match op {
        ListCallbackIntrinsic::MapIndexed => {
            emit_alloc_list_header(em, l.out, Some(l.len), Some(l.len), list_tid);
        }
        ListCallbackIntrinsic::Filter | ListCallbackIntrinsic::FilterMap => {
            emit_alloc_list_header(em, l.out, Some(l.len), None, list_tid);
        }
        ListCallbackIntrinsic::Partition => {
            emit_alloc_list_header(em, em.s_i32_1, Some(l.len), None, list_tid);
            emit_store_tagged_ptr(em, em.s_i32_1, em.s_i64_1);
            emit_alloc_list_header(em, em.s_i32_2, Some(l.len), None, list_tid);
            emit_store_tagged_ptr(em, em.s_i32_2, em.s_i64_2);
            emit_alloc_tagged_fields(em, em.s_i64_0, tuple_tid, &[em.s_i64_1, em.s_i64_2]);
            em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
            em.f.instruction(&Instruction::I32WrapI64);
            em.f.instruction(&Instruction::LocalSet(l.out));
        }
        ListCallbackIntrinsic::FlatMap => {
            em.f.instruction(&Instruction::LocalGet(l.len));
            em.f.instruction(&Instruction::I32Const(8));
            em.f.instruction(&Instruction::I32Mul);
            emit_alloc_checked(em, l.out);
            em.f.instruction(&Instruction::I64Const(0));
            em.f.instruction(&Instruction::LocalSet(l.acc));
        }
        _ => {}
    }
}

fn emit_invoke_cb(em: &mut FnEmitter<'_, '_>, op: ListCallbackIntrinsic, l: CbLocals) {
    match op {
        ListCallbackIntrinsic::MapIndexed => {
            em.f.instruction(&Instruction::I64Const(
                (TAG_MASK | (TAG_INT << TAG_SHIFT)) as i64,
            ));
            em.f.instruction(&Instruction::LocalGet(l.idx));
            em.f.instruction(&Instruction::I64ExtendI32U);
            em.f.instruction(&Instruction::I64Or);
            em.f.instruction(&Instruction::LocalSet(l.acc));
            emit_indirect_apply(em, l.res, l.cb, l.acc, false);
            emit_indirect_apply(em, l.res, l.res, l.elem, false);
        }
        ListCallbackIntrinsic::Fold => {
            emit_indirect_apply(em, l.res, l.cb, l.acc, false);
            emit_indirect_apply(em, l.res, l.res, l.elem, false);
        }
        ListCallbackIntrinsic::FoldRight => {
            emit_indirect_apply(em, l.res, l.cb, l.elem, false);
            emit_indirect_apply(em, l.res, l.res, l.acc, false);
        }
        _ => emit_indirect_apply(em, l.res, l.cb, l.elem, false),
    }
}

fn emit_append_to_list(em: &mut FnEmitter<'_, '_>, list_ptr_local: u32, val_local: u32) {
    em.f.instruction(&Instruction::LocalGet(list_ptr_local));
    em.f.instruction(&Instruction::LocalGet(list_ptr_local));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(8));
    em.f.instruction(&Instruction::I32Mul);
    em.f.instruction(&Instruction::I32Const(16));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalGet(val_local));
    em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
    em.f.instruction(&Instruction::LocalGet(list_ptr_local));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I32Store(mem0(12, 2)));
}

fn emit_step_result(
    em: &mut FnEmitter<'_, '_>,
    op: ListCallbackIntrinsic,
    dst_local: u32,
    l: CbLocals,
    some_tid: i32,
) {
    match op {
        ListCallbackIntrinsic::MapIndexed => {
            em.f.instruction(&Instruction::LocalGet(l.out));
            em.f.instruction(&Instruction::LocalGet(l.idx));
            em.f.instruction(&Instruction::I32Const(8));
            em.f.instruction(&Instruction::I32Mul);
            em.f.instruction(&Instruction::I32Const(16));
            em.f.instruction(&Instruction::I32Add);
            em.f.instruction(&Instruction::I32Add);
            em.f.instruction(&Instruction::LocalGet(l.res));
            em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
        }
        ListCallbackIntrinsic::Fold | ListCallbackIntrinsic::FoldRight => {
            em.f.instruction(&Instruction::LocalGet(l.res));
            em.f.instruction(&Instruction::LocalSet(l.acc));
        }
        ListCallbackIntrinsic::Filter => {
            emit_expect_bool(em, l.res);
            em.push_if(BlockType::Empty);
            emit_append_to_list(em, l.out, l.elem);
            em.pop_end();
        }
        ListCallbackIntrinsic::Partition => {
            emit_expect_bool(em, l.res);
            em.push_if(BlockType::Empty);
            em.f.instruction(&Instruction::LocalGet(l.out));
            em.f.instruction(&Instruction::I64Load(mem0(16, 3)));
            em.f.instruction(&Instruction::I32WrapI64);
            em.f.instruction(&Instruction::LocalSet(em.s_i32_0));
            emit_append_to_list(em, em.s_i32_0, l.elem);
            em.push_else();
            em.f.instruction(&Instruction::LocalGet(l.out));
            em.f.instruction(&Instruction::I64Load(mem0(24, 3)));
            em.f.instruction(&Instruction::I32WrapI64);
            em.f.instruction(&Instruction::LocalSet(em.s_i32_0));
            emit_append_to_list(em, em.s_i32_0, l.elem);
            em.pop_end();
        }
        ListCallbackIntrinsic::FilterMap => {
            let none_tid =
                i32::try_from(em.ctx.tables.intern_tag("Prelude.Option.None")).expect("none tid");
            emit_unpack_option(em, l.res, some_tid, none_tid, l.elem);
            em.push_if(BlockType::Empty);
            emit_append_to_list(em, l.out, l.elem);
            em.pop_end();
        }
        ListCallbackIntrinsic::Find | ListCallbackIntrinsic::FindIndex => {
            emit_expect_bool(em, l.res);
            em.push_if(BlockType::Empty);
            if op == ListCallbackIntrinsic::FindIndex {
                em.f.instruction(&Instruction::I64Const(
                    (TAG_MASK | (TAG_INT << TAG_SHIFT)) as i64,
                ));
                em.f.instruction(&Instruction::LocalGet(l.idx));
                em.f.instruction(&Instruction::I64ExtendI32U);
                em.f.instruction(&Instruction::I64Or);
                em.f.instruction(&Instruction::LocalSet(l.elem));
            }
            emit_alloc_tagged_fields(em, dst_local, some_tid, &[l.elem]);
            em.f.instruction(&Instruction::Br(3));
            em.pop_end();
        }
        ListCallbackIntrinsic::Any | ListCallbackIntrinsic::All => {
            emit_expect_bool(em, l.res);
            if op == ListCallbackIntrinsic::All {
                em.f.instruction(&Instruction::I32Eqz);
            }
            em.push_if(BlockType::Empty);
            em.f.instruction(&Instruction::I64Const(
                val_bool(op == ListCallbackIntrinsic::Any) as i64,
            ));
            em.f.instruction(&Instruction::LocalSet(dst_local));
            em.f.instruction(&Instruction::Br(3));
            em.pop_end();
        }
        ListCallbackIntrinsic::FlatMap => {
            em.f.instruction(&Instruction::LocalGet(l.out));
            em.f.instruction(&Instruction::LocalGet(l.idx));
            em.f.instruction(&Instruction::I32Const(8));
            em.f.instruction(&Instruction::I32Mul);
            em.f.instruction(&Instruction::I32Add);
            em.f.instruction(&Instruction::LocalGet(l.res));
            em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
            let list_tid = i32::try_from(em.ctx.tables.intern_tag("$list")).expect("list tid");
            let tuple_tid = i32::try_from(em.ctx.tables.intern_tag("$tuple")).expect("tuple tid");
            em.f.instruction(&Instruction::LocalGet(l.res));
            em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
            emit_decode_seq(em, em.s_i32_0, em.s_i32_1, list_tid, Some(tuple_tid));
            em.f.instruction(&Instruction::LocalGet(l.acc));
            em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
            em.f.instruction(&Instruction::I64ExtendI32U);
            em.f.instruction(&Instruction::I64Add);
            em.f.instruction(&Instruction::LocalSet(l.acc));
        }
    }
}

fn emit_finish_loop(
    em: &mut FnEmitter<'_, '_>,
    op: ListCallbackIntrinsic,
    dst_local: u32,
    l: CbLocals,
    list_tid: i32,
    none_tid: i32,
    tuple_tid: i32,
) {
    match op {
        ListCallbackIntrinsic::MapIndexed => emit_store_tagged_ptr(em, l.out, dst_local),
        ListCallbackIntrinsic::Filter | ListCallbackIntrinsic::FilterMap => {
            em.f.instruction(&Instruction::LocalGet(l.out));
            em.f.instruction(&Instruction::LocalGet(l.out));
            em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
            em.f.instruction(&Instruction::I32Store(mem0(8, 2)));
            emit_store_tagged_ptr(em, l.out, dst_local);
        }
        ListCallbackIntrinsic::Partition => {
            for off in [16u64, 24] {
                em.f.instruction(&Instruction::LocalGet(l.out));
                em.f.instruction(&Instruction::I64Load(mem0(off, 3)));
                em.f.instruction(&Instruction::I32WrapI64);
                em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
                em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
                em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
                em.f.instruction(&Instruction::I32Store(mem0(8, 2)));
            }
            emit_store_tagged_ptr(em, l.out, dst_local);
        }
        ListCallbackIntrinsic::Fold | ListCallbackIntrinsic::FoldRight => {
            em.f.instruction(&Instruction::LocalGet(l.acc));
            em.f.instruction(&Instruction::LocalSet(dst_local));
        }
        ListCallbackIntrinsic::Find | ListCallbackIntrinsic::FindIndex => {
            emit_alloc_tagged_fields(em, dst_local, none_tid, &[]);
        }
        ListCallbackIntrinsic::Any | ListCallbackIntrinsic::All => {
            em.f.instruction(&Instruction::I64Const(
                val_bool(op == ListCallbackIntrinsic::All) as i64,
            ));
            em.f.instruction(&Instruction::LocalSet(dst_local));
        }
        ListCallbackIntrinsic::FlatMap => {
            emit_finish_flat_map(em, dst_local, l, list_tid, tuple_tid);
        }
    }
}

fn emit_finish_flat_map(
    em: &mut FnEmitter<'_, '_>,
    dst_local: u32,
    l: CbLocals,
    list_tid: i32,
    tuple_tid: i32,
) {
    em.f.instruction(&Instruction::LocalGet(l.acc));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_0)); // total count
    emit_alloc_list_header(em, l.base, Some(em.s_i32_0), Some(em.s_i32_0), list_tid);
    em.f.instruction(&Instruction::LocalGet(l.base));
    em.f.instruction(&Instruction::I32Const(16));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_3)); // write cursor (safe across decode_seq)

    em.f.instruction(&Instruction::I32Const(0));
    em.f.instruction(&Instruction::LocalSet(l.idx));
    em.push_block(BlockType::Empty);
    em.push_loop(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(l.idx));
    em.f.instruction(&Instruction::LocalGet(l.len));
    em.f.instruction(&Instruction::I32GeU);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::Br(2));
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(l.out));
    em.f.instruction(&Instruction::LocalGet(l.idx));
    em.f.instruction(&Instruction::I32Const(8));
    em.f.instruction(&Instruction::I32Mul);
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I64Load(mem0(0, 3)));
    em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
    emit_decode_seq(em, em.s_i32_0, em.s_i32_1, list_tid, Some(tuple_tid));
    // Inner copy: s_i32_1 remaining elements from s_i32_0 to s_i32_3.
    em.push_block(BlockType::Empty);
    em.push_loop(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::Br(2));
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I64Load(mem0(0, 3)));
    em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(8));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_0));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I32Const(8));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_3));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Sub);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1));
    em.f.instruction(&Instruction::Br(0));
    em.pop_end();
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(l.idx));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalSet(l.idx));
    em.f.instruction(&Instruction::Br(0));
    em.pop_end();
    em.pop_end();
    emit_store_tagged_ptr(em, l.base, dst_local);
}
