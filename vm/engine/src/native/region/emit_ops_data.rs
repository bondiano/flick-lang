//! Constructor, nominal packing, projection, and record Wasm codegen for native regions.

#![cfg(feature = "wasm-region-emit")]

use flick_core::ir::memory::ValueRep;
use wasm_encoder::{BlockType, Instruction, ValType};

use super::arena::{FN_ARENA_ALLOC, mem0};
use super::emit_calls::FnEmitter;
use super::emit_ops::emit_check_bail;
use super::emit_ops_arith::{IMP_PRIM_INTRINSIC, emit_expect_tag_ptr_kind};
use super::layout::{
    BAILOUT_GUARD, MAX_NOMINAL_TAG_ID, OBJ_CLOSURE, OBJ_FLAG_AGGREGATE, OBJ_KIND_MASK,
    OBJ_LIST_SLICE, OBJ_RECORD, OBJ_TAGGED, RegionIntrinsic, SCRATCH_ARGS_ADDR, TAG_EXTERNAL_CELL,
    TAG_INT, TAG_MASK, TAG_NOMINAL, TAG_PTR, TAG_SHIFT,
};

pub(crate) fn emit_construct(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    t1_tag: usize,
    fields: &[usize],
    dicts: &[usize],
    rep: ValueRep,
) {
    let tag_name = em.ctx.bytecode.tags[t1_tag].clone();
    let tag_id = em.ctx.tables.intern_tag(&tag_name);
    emit_construct_by_tag_id(em, dst, tag_id, tag_name == "$list", fields, dicts, rep);
}

pub(crate) fn emit_construct_by_tag_id(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    tag_id: usize,
    is_list: bool,
    fields: &[usize],
    dicts: &[usize],
    rep: ValueRep,
) {
    // 1-word TAG_NOMINAL fast path for single-field, zero-dict, Cell wrappers
    // (excluding internal `$list`, which uses linear-memory OBJ_TAGGED backing for slicing/concat).
    if rep == ValueRep::Cell
        && !is_list
        && fields.len() == 1
        && dicts.is_empty()
        && u32::try_from(tag_id).is_ok_and(|id| id <= MAX_NOMINAL_TAG_ID)
    {
        let fs = em.slot(fields[0]);
        em.f.instruction(&Instruction::LocalGet(fs));
        em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
        // Tagged check + inner_tag in {0, 1, 2, 3, 5}
        em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
        em.f.instruction(&Instruction::I64And);
        em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
        em.f.instruction(&Instruction::I64Eq);
        em.push_if(BlockType::Result(ValType::I64));
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::I64Const(i64::from(TAG_SHIFT)));
        em.f.instruction(&Instruction::I64ShrU);
        em.f.instruction(&Instruction::I64Const(0xF));
        em.f.instruction(&Instruction::I64And);
        em.f.instruction(&Instruction::I32WrapI64);
        em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
        em.f.instruction(&Instruction::I32Const(TAG_INT as i32));
        em.f.instruction(&Instruction::I32LeU);
        em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
        em.f.instruction(&Instruction::I32Const(TAG_PTR as i32));
        em.f.instruction(&Instruction::I32Eq);
        em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
        em.f.instruction(&Instruction::I32Const(TAG_EXTERNAL_CELL as i32));
        em.f.instruction(&Instruction::I32Eq);
        em.f.instruction(&Instruction::I32Or);
        em.f.instruction(&Instruction::I32Or);
        em.push_if(BlockType::Result(ValType::I64));
        // Pack TAG_NOMINAL: TAG_MASK | (TAG_NOMINAL << 46) | (inner_tag << 42) | (tag_id << 32) | payload32
        let prefix = TAG_MASK | (TAG_NOMINAL << TAG_SHIFT) | ((tag_id as u64) << 32);
        em.f.instruction(&Instruction::I64Const(prefix as i64));
        em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
        em.f.instruction(&Instruction::I64ExtendI32U);
        em.f.instruction(&Instruction::I64Const(42));
        em.f.instruction(&Instruction::I64Shl);
        em.f.instruction(&Instruction::I64Or);
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::I64Const(0xFFFF_FFFF));
        em.f.instruction(&Instruction::I64And);
        em.f.instruction(&Instruction::I64Or);
        em.push_else();
        emit_alloc_tagged_obj(em, tag_id, fields, dicts, rep);
        em.pop_end();
        em.push_else();
        emit_alloc_tagged_obj(em, tag_id, fields, dicts, rep);
        em.pop_end();
        let d = em.slot(dst);
        em.f.instruction(&Instruction::LocalSet(d));
        return;
    }

    emit_alloc_tagged_obj(em, tag_id, fields, dicts, rep);
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
}

fn emit_alloc_tagged_obj(
    em: &mut FnEmitter<'_, '_>,
    tag_id: usize,
    fields: &[usize],
    dicts: &[usize],
    rep: ValueRep,
) {
    let total = fields.len() + dicts.len();
    let byte_size = 16 + i32::try_from(total * 8).expect("tagged bytes");
    em.f.instruction(&Instruction::I32Const(byte_size));
    em.f.instruction(&Instruction::Call(FN_ARENA_ALLOC));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();

    let hdr0 = OBJ_TAGGED
        | if rep == ValueRep::Aggregate {
            OBJ_FLAG_AGGREGATE
        } else {
            0
        };
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(hdr0 as i32));
    em.f.instruction(&Instruction::I32Store(mem0(0, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(
        i32::try_from(tag_id).expect("tag_id"),
    ));
    em.f.instruction(&Instruction::I32Store(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(
        i32::try_from(fields.len()).expect("ord"),
    ));
    em.f.instruction(&Instruction::I32Store(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(i32::try_from(total).expect("tot")));
    em.f.instruction(&Instruction::I32Store(mem0(12, 2)));

    for (i, &slot) in fields.iter().chain(dicts.iter()).enumerate() {
        let s = em.slot(slot);
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::LocalGet(s));
        em.f.instruction(&Instruction::I64Store(mem0(
            16 + u64::try_from(i * 8).expect("off"),
            3,
        )));
    }
    em.f.instruction(&Instruction::I64Const(
        (TAG_MASK | (TAG_PTR << TAG_SHIFT)) as i64,
    ));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I64ExtendI32U);
    em.f.instruction(&Instruction::I64Or);
}

pub(crate) fn emit_project(em: &mut FnEmitter<'_, '_>, dst: usize, object: usize, field: usize) {
    let s = em.slot(object);
    em.f.instruction(&Instruction::LocalGet(s));
    em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64And);
    em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    em.f.instruction(&Instruction::I64Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(i64::from(TAG_SHIFT)));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I64Const(0xF));
    em.f.instruction(&Instruction::I64And);
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_0));

    if field == 0 {
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::I32Const(TAG_NOMINAL as i32));
        em.f.instruction(&Instruction::I32Eq);
        em.push_if(BlockType::Result(ValType::I64));
        // Unpack TAG_NOMINAL: TAG_MASK | (inner_tag << 46) | payload32
        em.f.instruction(&Instruction::I64Const(TAG_MASK as i64));
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::I64Const(42));
        em.f.instruction(&Instruction::I64ShrU);
        em.f.instruction(&Instruction::I64Const(0xF));
        em.f.instruction(&Instruction::I64And);
        em.f.instruction(&Instruction::I64Const(i64::from(TAG_SHIFT)));
        em.f.instruction(&Instruction::I64Shl);
        em.f.instruction(&Instruction::I64Or);
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::I64Const(0xFFFF_FFFF));
        em.f.instruction(&Instruction::I64And);
        em.f.instruction(&Instruction::I64Or);
        em.push_else();
        emit_project_ptr(em, field);
        em.pop_end();
    } else {
        emit_project_ptr(em, field);
    }

    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
}

fn emit_project_ptr(em: &mut FnEmitter<'_, '_>, field: usize) {
    // s_i32_0 holds tag, s_i64_0 holds Val64.
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(TAG_PTR as i32));
    em.f.instruction(&Instruction::I32Ne);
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

    let idx_i32 = i32::try_from(field).expect("field fits i32");
    let off_u64 = 16 + u64::try_from(field * 8).expect("off fits u64");

    // OBJ_TAGGED or OBJ_CLOSURE
    em.f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(OBJ_CLOSURE as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.f.instruction(&Instruction::I32Or);
    em.push_if(BlockType::Result(ValType::I64));
    em.f.instruction(&Instruction::I32Const(idx_i32));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Result(ValType::I32));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2)));
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.pop_end();
    em.f.instruction(&Instruction::I32GeU);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I64Load(mem0(off_u64, 3)));
    em.push_else();

    // OBJ_LIST_SLICE
    em.f.instruction(&Instruction::LocalGet(em.s_i32_2));
    em.f.instruction(&Instruction::I32Const(OBJ_LIST_SLICE as i32));
    em.f.instruction(&Instruction::I32Ne);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::I32Const(idx_i32));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2))); // len
    em.f.instruction(&Instruction::I32GeU);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(8, 2))); // backing_ptr
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(12, 2))); // offset
    em.f.instruction(&Instruction::I32Const(idx_i32));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I32Const(3));
    em.f.instruction(&Instruction::I32Shl);
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::I64Load(mem0(16, 3)));
    em.pop_end();
}

pub(crate) fn emit_record(em: &mut FnEmitter<'_, '_>, dst: usize, fields: &[(String, usize)]) {
    let entries: Vec<(usize, usize)> = fields
        .iter()
        .map(|(name, slot)| (em.ctx.tables.record_field_ids[name], *slot))
        .collect();

    let byte_size = 8 + i32::try_from(entries.len() * 16).expect("record bytes");
    em.f.instruction(&Instruction::I32Const(byte_size));
    em.f.instruction(&Instruction::Call(FN_ARENA_ALLOC));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(OBJ_RECORD as i32));
    em.f.instruction(&Instruction::I32Store(mem0(0, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(
        i32::try_from(entries.len()).expect("len"),
    ));
    em.f.instruction(&Instruction::I32Store(mem0(4, 2)));

    for (i, (fid, slot)) in entries.iter().enumerate() {
        let base = u64::try_from(8 + i * 16).expect("off");
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::I32Const(i32::try_from(*fid).expect("fid")));
        em.f.instruction(&Instruction::I32Store(mem0(base, 2)));
        let s = em.slot(*slot);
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

pub(crate) fn emit_field(em: &mut FnEmitter<'_, '_>, dst: usize, object: usize, field: &str) {
    if field == "_tag" {
        let kidx = em.ctx.tables.intern_intrinsic(RegionIntrinsic::FieldTag);
        let s = em.slot(object);
        em.f.instruction(&Instruction::I32Const(SCRATCH_ARGS_ADDR));
        em.f.instruction(&Instruction::LocalGet(s));
        em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
        em.f.instruction(&Instruction::I32Const(kidx));
        em.f.instruction(&Instruction::I32Const(1));
        em.f.instruction(&Instruction::Call(IMP_PRIM_INTRINSIC));
        let d = em.slot(dst);
        em.f.instruction(&Instruction::LocalSet(d));
        emit_check_bail(em);
        return;
    }
    let fid = em.ctx.tables.record_field_ids[field];
    emit_record_field_lookup(em, dst, object, fid);
}

pub(crate) fn emit_field_slot(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    object: usize,
    field: &str,
    slot: usize,
) {
    let fid = em.ctx.tables.record_field_ids[field];
    let s = em.slot(object);
    em.f.instruction(&Instruction::LocalGet(s));
    emit_expect_tag_ptr_kind(em, OBJ_RECORD);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_0)); // rec_ptr
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1)); // count

    if let (Ok(slot_i32), Some(byte_off)) = (
        i32::try_from(slot),
        slot.checked_mul(16).and_then(|o| o.checked_add(8)),
    ) && let Ok(base_off) = u64::try_from(byte_off)
    {
        em.f.instruction(&Instruction::I32Const(slot_i32));
        em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
        em.f.instruction(&Instruction::I32LtU);
        em.push_if(BlockType::Empty);
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::I32Load(mem0(base_off, 2)));
        em.f.instruction(&Instruction::I32Const(i32::try_from(fid).expect("fid")));
        em.f.instruction(&Instruction::I32Eq);
        em.push_if(BlockType::Empty);
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::I64Load(mem0(base_off + 8, 3)));
        let d = em.slot(dst);
        em.f.instruction(&Instruction::LocalSet(d));
        em.push_else();
        emit_record_field_scan(em, dst, fid);
        em.pop_end();
        em.push_else();
        emit_record_field_scan(em, dst, fid);
        em.pop_end();
    } else {
        emit_record_field_scan(em, dst, fid);
    }
}

fn emit_record_field_lookup(em: &mut FnEmitter<'_, '_>, dst: usize, object: usize, fid: usize) {
    let s = em.slot(object);
    em.f.instruction(&Instruction::LocalGet(s));
    emit_expect_tag_ptr_kind(em, OBJ_RECORD);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_0)); // rec_ptr
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1)); // count
    emit_record_field_scan(em, dst, fid);
}

/// Loads the field `fid` of the record in the wasm local `object` into the
/// wasm local `into`, bailing out when there is none.
#[cfg(all(
    feature = "vm-plugins",
    feature = "native-regions",
    not(target_arch = "wasm32")
))]
pub(crate) fn emit_record_field_into(
    em: &mut FnEmitter<'_, '_>,
    object: u32,
    fid: usize,
    into: u32,
) {
    em.f.instruction(&Instruction::LocalGet(object));
    emit_expect_tag_ptr_kind(em, OBJ_RECORD);
    em.f.instruction(&Instruction::LocalSet(em.s_i32_0)); // rec_ptr
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Load(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalSet(em.s_i32_1)); // count
    emit_record_field_scan_into(em, into, fid);
}

fn emit_record_field_scan(em: &mut FnEmitter<'_, '_>, dst: usize, fid: usize) {
    let d = em.slot(dst);
    emit_record_field_scan_into(em, d, fid);
}

fn emit_record_field_scan_into(em: &mut FnEmitter<'_, '_>, into: u32, fid: usize) {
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
    em.f.instruction(&Instruction::I32Const(i32::try_from(fid).expect("fid")));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(em.s_i32_3));
    em.f.instruction(&Instruction::I64Load(mem0(8, 3)));
    em.f.instruction(&Instruction::LocalSet(into));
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
