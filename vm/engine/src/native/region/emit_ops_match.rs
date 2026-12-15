//! Dictionary, method dispatch, and pattern-matching flag Wasm codegen for native regions.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::{Lit, Pat, Rep};
use wasm_encoder::{BlockType, Instruction, ValType};

use super::arena::{FN_ARENA_ALLOC, mem0};
use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
use super::emit_ops::emit_check_bail;
use super::emit_ops_arith::{IMP_PRIM_MATCH, emit_expect_tag_ptr_kind};
use super::layout::{
    BAILOUT_GUARD, OBJ_CLOSURE, OBJ_DICT, OBJ_KIND_MASK, OBJ_LIST_SLICE, OBJ_TAGGED, TAG_BOOL,
    TAG_INT, TAG_MASK, TAG_NOMINAL, TAG_PTR, TAG_SHIFT, UNKNOWN_TABLE_IDX, val_unit,
};

pub(crate) fn emit_dictionary(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    entries: &[(usize, usize, bool)],
) {
    let byte_size = 8 + i32::try_from(entries.len() * 16).expect("dict bytes");
    em.f.instruction(&Instruction::I32Const(byte_size));
    em.f.instruction(&Instruction::Call(FN_ARENA_ALLOC));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(OBJ_DICT as i32));
    em.f.instruction(&Instruction::I32Store(mem0(0, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(
        i32::try_from(entries.len()).expect("len"),
    ));
    em.f.instruction(&Instruction::I32Store(mem0(4, 2)));

    for (i, &(fid, slot, is_getter)) in entries.iter().enumerate() {
        let base = u64::try_from(8 + i * 16).expect("off");
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::I32Const(i32::try_from(fid).expect("fid")));
        em.f.instruction(&Instruction::I32Store(mem0(base, 2)));
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::I32Const(i32::from(is_getter)));
        em.f.instruction(&Instruction::I32Store(mem0(base + 4, 2)));
        let s = em.slot(slot);
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::LocalGet(s));
        em.f.instruction(&Instruction::I64Store(mem0(base + 8, 3)));
    }

    em.f.instruction(&Instruction::I64Const(
        (TAG_MASK | (TAG_PTR << TAG_SHIFT)) as i64,
    ));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I64ExtendI32U);
    em.f.instruction(&Instruction::I64Or);
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
}

pub(crate) fn emit_method(
    em: &mut FnEmitter<'_, '_>,
    _pc: usize,
    dst: usize,
    dictionary: usize,
    field_id: usize,
) {
    let s = em.slot(dictionary);
    em.f.instruction(&Instruction::LocalGet(s));
    emit_expect_tag_ptr_kind(em, OBJ_DICT);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_0)); // dict_ptr
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1)); // count
    em.f.instruction(&Instruction::I32Const(0));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_2)); // idx

    em.push_block(BlockType::Empty);
    em.push_loop(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32GeU);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(8));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(4));
    em.f.instruction(&Instruction::I32Shl);
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_3));
    em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
    em.f.instruction(&Instruction::I32Const(
        i32::try_from(field_id).expect("fid"),
    ));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Empty);
    // Check is_getter
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.push_if(BlockType::Empty);
    // Getter: invoke closure (getter, dictionary) if in closure table else bail Guard
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I64Load(mem0(8, 3)));
    em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
    // Extract table_idx from TAG_STATIC_CLOSURE or OBJ_CLOSURE
    emit_extract_closure_table_idx(em);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(UNKNOWN_TABLE_IDX as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::LocalGet(s));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    emit_fuel_tick(&mut em.f);
    em.f.instruction(&Instruction::CallIndirect {
        type_index: em.ctx.apply_type_idx,
        table_index: 0,
    });
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
    em.emit_check_bail_or_unwind();
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I64Load(mem0(8, 3)));
    em.f.instruction(&Instruction::LocalSet(d));
    em.pop_end();
    em.f.instruction(&Instruction::Br(2));
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_2));
    em.f.instruction(&Instruction::Br(0));
    em.pop_end();
    em.pop_end();
}

fn emit_extract_closure_table_idx(em: &mut FnEmitter<'_, '_>) {
    // Expects Val64 on stack (also in s_i64_0); returns i32 table_idx or UNKNOWN_TABLE_IDX.
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(
        ((0x3FFF << 4) | super::layout::TAG_STATIC_CLOSURE) as i64,
    ));
    em.f.instruction(&Instruction::I64Eq);
    em.push_if(BlockType::Result(ValType::I32));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(32));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::I32Const(0x3FFF));
    em.f.instruction(&Instruction::I32And);
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(46));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_PTR) as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.push_if(BlockType::Result(ValType::I32));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_3));
    em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
    em.f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
    em.f.instruction(&Instruction::I32And);
    em.f.instruction(&Instruction::I32Const(OBJ_CLOSURE as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Result(ValType::I32));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
    em.push_else();
    em.f.instruction(&Instruction::I32Const(UNKNOWN_TABLE_IDX as i32));
    em.pop_end();
    em.push_else();
    em.f.instruction(&Instruction::I32Const(UNKNOWN_TABLE_IDX as i32));
    em.pop_end();
    em.pop_end();
}

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive simple pattern codegen for inline MatchFlag"
)]
pub(crate) fn emit_match_flag(em: &mut FnEmitter<'_, '_>, object: usize, pattern: &Pat) {
    if !is_simple_flag_pattern(pattern) {
        let pid = em.ctx.tables.intern_pattern(pattern);
        em.f.instruction(&Instruction::I32Const(pid));
        let o = em.slot(object);
        em.f.instruction(&Instruction::LocalGet(o));
        em.f.instruction(&Instruction::I32Const(1));
        em.f.instruction(&Instruction::Call(IMP_PRIM_MATCH));
        em.f.instruction(&Instruction::I32WrapI64);
        em.f.instruction(&Instruction::LocalSet(em.s_i32_0));
        emit_check_bail(em);
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        return;
    }

    let s = em.slot(object);
    match pattern {
        Pat::Wild => {
            em.f.instruction(&Instruction::I32Const(1));
        }
        Pat::Tuple(items) if items.is_empty() => {
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::I64Const(val_unit() as i64));
            em.f.instruction(&Instruction::I64Ne);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            em.f.instruction(&Instruction::I32Const(1));
        }
        Pat::Lit(Lit::Bool(b)) => {
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::I64Const(46));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_BOOL) as i64));
            em.f.instruction(&Instruction::I64Ne);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::I32WrapI64);
            if !b {
                em.f.instruction(&Instruction::I32Eqz);
            }
        }
        Pat::Lit(Lit::Int(n)) => {
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::I64Const(46));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_INT) as i64));
            em.f.instruction(&Instruction::I64Ne);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::I32WrapI64);
            em.f.instruction(&Instruction::I32Const(*n));
            em.f.instruction(&Instruction::I32Eq);
        }
        Pat::List(items, rest) if items.is_empty() && rest.is_none() => {
            let list_tag_id = em.ctx.tables.intern_tag("$list");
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
            em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
            em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
            em.f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
            em.f.instruction(&Instruction::I32And);
            em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
            em.f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
            em.f.instruction(&Instruction::I32Eq);
            em.push_if(BlockType::Result(ValType::I32));
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
            em.f.instruction(&Instruction::I32Const(
                i32::try_from(list_tag_id).expect("list tag"),
            ));
            em.f.instruction(&Instruction::I32Ne);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
            em.f.instruction(&Instruction::I32Eqz);
            em.push_else();
            em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
            em.f.instruction(&Instruction::I32Const(OBJ_LIST_SLICE as i32));
            em.f.instruction(&Instruction::I32Ne);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
            em.f.instruction(&Instruction::I32Eqz);
            em.pop_end();
        }
        Pat::Con(con, items) => {
            let full_tag = format!("{}.{}.{}", con.module, con.ty, con.name);
            let tag_id = em.ctx.tables.intern_tag(&full_tag);
            let exp_ord = i32::try_from(con.arity).expect("arity");
            let exp_tot = i32::try_from(con.arity + con.dicts).expect("tot");
            let exp_items = i32::try_from(items.len()).expect("items");

            em.f.instruction(&Instruction::LocalGet(s));
            em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
            em.f.instruction(&Instruction::I64Const(46));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I64Const(((0x3FFF << 4) | TAG_NOMINAL) as i64));
            em.f.instruction(&Instruction::I64Eq);
            em.push_if(BlockType::Result(ValType::I32));
            em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
            em.f.instruction(&Instruction::I64Const(32));
            em.f.instruction(&Instruction::I64ShrU);
            em.f.instruction(&Instruction::I32WrapI64);
            em.f.instruction(&Instruction::I32Const(0x3FF));
            em.f.instruction(&Instruction::I32And);
            em.f.instruction(&Instruction::I32Const(i32::try_from(tag_id).expect("tid")));
            em.f.instruction(&Instruction::I32Eq);
            em.push_if(BlockType::Result(ValType::I32));
            if exp_items != 1 || exp_ord != 1 || exp_tot != 1 {
                em.emit_bail(BAILOUT_GUARD);
            }
            em.f.instruction(&Instruction::I32Const(1));
            em.push_else();
            em.f.instruction(&Instruction::I32Const(0));
            em.pop_end();
            em.push_else();
            em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
            emit_expect_tag_ptr_kind(em, OBJ_TAGGED);
            em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
            em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
            em.f.instruction(&Instruction::I32Const(i32::try_from(tag_id).expect("tid")));
            em.f.instruction(&Instruction::I32Eq);
            em.push_if(BlockType::Result(ValType::I32));
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
            em.f.instruction(&Instruction::I32Const(exp_ord));
            em.f.instruction(&Instruction::I32Ne);
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
            em.f.instruction(&Instruction::I32Const(exp_tot));
            em.f.instruction(&Instruction::I32Ne);
            em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
            em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
            em.f.instruction(&Instruction::I32Const(exp_items));
            em.f.instruction(&Instruction::I32Ne);
            em.f.instruction(&Instruction::I32Or);
            em.f.instruction(&Instruction::I32Or);
            em.push_if(BlockType::Empty);
            em.emit_bail(BAILOUT_GUARD);
            em.pop_end();
            em.f.instruction(&Instruction::I32Const(1));
            em.push_else();
            em.f.instruction(&Instruction::I32Const(0));
            em.pop_end();
            em.pop_end();
        }
        _ => unreachable!("is_simple_flag_pattern"),
    }
}

pub(crate) fn is_simple_flag_pattern(pattern: &Pat) -> bool {
    match pattern {
        Pat::Wild | Pat::Lit(Lit::Bool(_) | Lit::Int(_)) => true,
        Pat::Tuple(items) => items.is_empty(),
        Pat::List(items, rest) => items.is_empty() && rest.is_none(),
        Pat::Con(con, items) => {
            matches!(con.rep, Rep::Tagged)
                && items.iter().all(|p| matches!(p, Pat::Wild | Pat::Bind(_)))
        }
        _ => false,
    }
}
