//! Linear-memory Wasm codegen for `Intrinsic::ListCallback` in pure regions.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::memory::ListCallbackIntrinsic;
use wasm_encoder::{BlockType, Instruction, ValType};

use super::arena::{FN_ARENA_ALLOC, mem0};
use super::emit_calls::FnEmitter;
use super::emit_list_cb_body::{emit_empty_result, emit_non_empty_loop};
use super::layout::{
    BAILOUT_GUARD, OBJ_KIND_MASK, OBJ_LIST_SLICE, OBJ_TAGGED, TAG_BOOL, TAG_MASK, TAG_NOMINAL,
    TAG_PTR, TAG_SHIFT,
};

#[derive(Clone, Copy)]
pub(super) struct CbLocals {
    pub(super) cb: u32,
    pub(super) acc: u32,
    pub(super) elem: u32,
    pub(super) res: u32,
    pub(super) base: u32,
    pub(super) len: u32,
    pub(super) idx: u32,
    pub(super) out: u32,
}

impl CbLocals {
    fn from_emitter(em: &FnEmitter<'_, '_>) -> Self {
        let [cb, acc, elem, res, base, len, idx, out] =
            em.cb_locals.expect("cb_locals allocated for ListCb");
        Self {
            cb,
            acc,
            elem,
            res,
            base,
            len,
            idx,
            out,
        }
    }
}

pub(crate) fn emit_list_cb(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    op: ListCallbackIntrinsic,
    args: &[usize],
) {
    if args.len() != op.arity() {
        em.emit_bail(BAILOUT_GUARD);
        return;
    }
    let l = CbLocals::from_emitter(em);
    let cb_slot = em.slot(args[0]);
    em.f.instruction(&Instruction::LocalGet(cb_slot));
    em.f.instruction(&Instruction::LocalSet(l.cb));

    let list_arg = if op.callback_arity() == 2 && op != ListCallbackIntrinsic::MapIndexed {
        let seed_slot = em.slot(args[1]);
        em.f.instruction(&Instruction::LocalGet(seed_slot));
        em.f.instruction(&Instruction::LocalSet(l.acc));
        args[2]
    } else {
        args[1]
    };

    let list_tid = i32::try_from(em.ctx.tables.intern_tag("$list")).expect("list tid");
    let allow_tuple = matches!(
        op,
        ListCallbackIntrinsic::Any | ListCallbackIntrinsic::FlatMap
    );
    let tuple_tid =
        allow_tuple.then(|| i32::try_from(em.ctx.tables.intern_tag("$tuple")).expect("tuple tid"));

    let list_slot = em.slot(list_arg);
    em.f.instruction(&Instruction::LocalGet(list_slot));
    em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
    emit_decode_seq(em, l.base, l.len, list_tid, tuple_tid);

    let dst_local = em.slot(dst);
    em.f.instruction(&Instruction::LocalGet(l.len));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    emit_empty_result(em, op, dst_local, l, list_tid);
    em.push_else();
    emit_non_empty_loop(em, op, dst_local, l, list_tid);
    em.pop_end();
}

/// Decodes `em.s_i64_0` (`$list`, `OBJ_LIST_SLICE`, or optional `$tuple`) into
/// linear-memory `(base_local, len_local)` without clobbering `em.s_i32_3`.
pub(super) fn emit_decode_seq(
    em: &mut FnEmitter<'_, '_>,
    base_local: u32,
    len_local: u32,
    list_tid: i32,
    tuple_tid: Option<i32>,
) {
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(i64::from(TAG_SHIFT)));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_PTR) as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
    em.f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
    em.f.instruction(&Instruction::I32And);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(list_tid));
    em.f.instruction(&Instruction::I32Ne);
    if let Some(ttid) = tuple_tid {
        em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
        em.f.instruction(&Instruction::I32Const(ttid));
        em.f.instruction(&Instruction::I32Ne);
        em.f.instruction(&Instruction::I32And);
    }
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(16));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalSet(base_local));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::LocalSet(len_local));
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(OBJ_LIST_SLICE as i32));
    em.f.instruction(&Instruction::I32Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::I32Const(8));
    em.f.instruction(&Instruction::I32Mul);
    em.f.instruction(&Instruction::I32Const(16));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalSet(base_local));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::LocalSet(len_local));
    em.pop_end();
}

pub(super) fn emit_alloc_checked(em: &mut FnEmitter<'_, '_>, dst_i32_local: u32) {
    em.f.instruction(&Instruction::Call(FN_ARENA_ALLOC));
    em.f.instruction(&Instruction::LocalTee(dst_i32_local));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();
}

pub(super) fn emit_alloc_list_header(
    em: &mut FnEmitter<'_, '_>,
    ptr_local: u32,
    cap_local: Option<u32>,
    init_count_local: Option<u32>,
    list_tid: i32,
) {
    match cap_local {
        Some(c) => {
            em.f.instruction(&Instruction::LocalGet(c));
            em.f.instruction(&Instruction::I32Const(8));
            em.f.instruction(&Instruction::I32Mul);
            em.f.instruction(&Instruction::I32Const(16));
            em.f.instruction(&Instruction::I32Add);
        }
        None => {
            em.f.instruction(&Instruction::I32Const(16));
        }
    }
    emit_alloc_checked(em, ptr_local);
    em.f.instruction(&Instruction::LocalGet(ptr_local));
    em.f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    em.f.instruction(&Instruction::I32Store(mem0(0, 2)));
    em.f.instruction(&Instruction::LocalGet(ptr_local));
    em.f.instruction(&Instruction::I32Const(list_tid));
    em.f.instruction(&Instruction::I32Store(mem0(4, 2)));
    for off in [8u64, 12] {
        em.f.instruction(&Instruction::LocalGet(ptr_local));
        if let Some(cnt) = init_count_local {
            em.f.instruction(&Instruction::LocalGet(cnt));
        } else {
            em.f.instruction(&Instruction::I32Const(0));
        }
        em.f.instruction(&Instruction::I32Store(mem0(off, 2)));
    }
}

pub(super) fn emit_store_tagged_ptr(em: &mut FnEmitter<'_, '_>, ptr_local: u32, dst_i64: u32) {
    em.f.instruction(&Instruction::I64Const(
        (TAG_MASK | (TAG_PTR << TAG_SHIFT)) as i64,
    ));
    em.f.instruction(&Instruction::LocalGet(ptr_local));
    em.f.instruction(&Instruction::I64ExtendI32U);
    em.f.instruction(&Instruction::I64Or);
    em.f.instruction(&Instruction::LocalSet(dst_i64));
}

pub(super) fn emit_alloc_tagged_fields(
    em: &mut FnEmitter<'_, '_>,
    dst_i64: u32,
    tid: i32,
    fields: &[u32],
) {
    let bytes = i32::try_from(16 + fields.len() * 8).expect("tagged bytes");
    em.f.instruction(&Instruction::I32Const(bytes));
    emit_alloc_checked(em, em.s_i32_0);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    em.f.instruction(&Instruction::I32Store(mem0(0, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(tid));
    em.f.instruction(&Instruction::I32Store(mem0(4, 2)));
    let cnt = i32::try_from(fields.len()).expect("field cnt");
    for off in [8u64, 12] {
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::I32Const(cnt));
        em.f.instruction(&Instruction::I32Store(mem0(off, 2)));
    }
    for (i, &fld) in fields.iter().enumerate() {
        let off = u64::try_from(16 + i * 8).expect("field off");
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::LocalGet(fld));
        em.f.instruction(&Instruction::I64Store(mem0(off, 3)));
    }
    emit_store_tagged_ptr(em, em.s_i32_0, dst_i64);
}

pub(super) fn emit_expect_bool(em: &mut FnEmitter<'_, '_>, val_local: u32) {
    em.f.instruction(&Instruction::LocalGet(val_local));
    em.f.instruction(&Instruction::I64Const(i64::from(TAG_SHIFT)));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_BOOL) as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(val_local));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32And);
}

pub(super) fn emit_unpack_option(
    em: &mut FnEmitter<'_, '_>,
    val_local: u32,
    some_tid: i32,
    none_tid: i32,
    out_i64: u32,
) {
    em.f.instruction(&Instruction::LocalGet(val_local));
    em.f.instruction(&Instruction::I64Const(i64::from(TAG_SHIFT)));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_NOMINAL) as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.push_if(BlockType::Result(ValType::I32));
    em.f.instruction(&Instruction::LocalGet(val_local));
    em.f.instruction(&Instruction::I64Const(32));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::I32Const(0x3FF));
    em.f.instruction(&Instruction::I32And);
    em.f.instruction(&Instruction::I32Const(some_tid));
    em.f.instruction(&Instruction::I32Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(val_local));
    em.f.instruction(&Instruction::I64Const(0xFFFF_FFFF));
    em.f.instruction(&Instruction::I64And);
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64Or);
    em.f.instruction(&Instruction::LocalGet(val_local));
    em.f.instruction(&Instruction::I64Const(42));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(0xF));
    em.f.instruction(&Instruction::I64And);
    em.f.instruction(&Instruction::I64Const(i64::from(TAG_SHIFT)));
    em.f.instruction(&Instruction::I64Shl);
    em.f.instruction(&Instruction::I64Or);
    em.f.instruction(&Instruction::LocalSet(out_i64));
    em.f.instruction(&Instruction::I32Const(1));
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_PTR) as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(val_local));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
    em.f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
    em.f.instruction(&Instruction::I32And);
    em.f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    em.f.instruction(&Instruction::I32Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(none_tid));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Result(ValType::I32));
    em.f.instruction(&Instruction::I32Const(0));
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Const(some_tid));
    em.f.instruction(&Instruction::I32Ne);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Ne);
    em.f.instruction(&Instruction::I32Or);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I64Load(mem0(16, 3)));
    em.f.instruction(&Instruction::LocalSet(out_i64));
    em.f.instruction(&Instruction::I32Const(1));
    em.pop_end();
    em.pop_end();
}
