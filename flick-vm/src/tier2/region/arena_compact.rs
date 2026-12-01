//! Survivor promotion and watermark compaction Wasm helpers for Tier-2 pure regions.

#![cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]

use wasm_encoder::{BlockType, Function, Instruction, ValType};

use super::arena::{FN_ARENA_ALLOC, FN_PROMOTE_VAL, mem0};
use super::layout::{
    OBJ_BOXED_AGG, OBJ_BOXED_F64, OBJ_CLOSURE, OBJ_DICT, OBJ_FLAG_FORWARDED, OBJ_I64,
    OBJ_KIND_MASK, OBJ_LIST_ITER, OBJ_LIST_SLICE, OBJ_RECORD, OBJ_STRING, OBJ_TAGGED, OBJ_U64,
    OBJ_UTF16, OBJ_VAR_CELL, TAG_MASK, TAG_NOMINAL, TAG_PTR, TAG_SHIFT,
};

/// Emits `$promote_val(val: i64, mark: i32, temp_start: i32) -> i64`:
/// Relocates any reachable heap object with `ptr >= mark` to `temp_start..`
/// using `OBJ_FLAG_FORWARDED` forwarding pointers for DAG preservation.
#[allow(clippy::too_many_lines)]
pub(crate) fn build_promote_val() -> Function {
    // params: 0: val (i64), 1: mark (i32), 2: temp_start (i32)
    // locals:
    //   i32: 3: old_ptr, 4: is_nominal, 5: hdr0, 6: aux, 7: kind, 8: byte_size,
    //        9: new_temp, 10: reloc, 11: idx, 12: count
    //   i64: 13: tag_bits, 14: child
    let mut f = Function::new([(10, ValType::I32), (2, ValType::I64)]);

    // Check tagged: (val & TAG_MASK) == TAG_MASK
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    f.instruction(&Instruction::I64And);
    f.instruction(&Instruction::I64Const(TAG_MASK as i64));
    f.instruction(&Instruction::I64Ne);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

    // Extract top tag: (val >> 46) & 0xF
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::I64Const(i64::from(TAG_SHIFT)));
    f.instruction(&Instruction::I64ShrU);
    f.instruction(&Instruction::I64Const(0xF));
    f.instruction(&Instruction::I64And);
    f.instruction(&Instruction::I32WrapI64);
    f.instruction(&Instruction::LocalSet(7)); // tag

    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(TAG_PTR as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::LocalSet(4));
    f.instruction(&Instruction::Else);
    // Check TAG_NOMINAL with inner_tag == TAG_PTR
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(TAG_NOMINAL as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::I64Const(42));
    f.instruction(&Instruction::I64ShrU);
    f.instruction(&Instruction::I64Const(0xF));
    f.instruction(&Instruction::I64And);
    f.instruction(&Instruction::I32WrapI64);
    f.instruction(&Instruction::I32Const(TAG_PTR as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(1));
    f.instruction(&Instruction::LocalSet(4));
    f.instruction(&Instruction::Else);
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::Else);
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::End);

    // old_ptr = val as i32; if old_ptr < mark, return val.
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::I32WrapI64);
    f.instruction(&Instruction::LocalTee(3));
    f.instruction(&Instruction::LocalGet(1));
    f.instruction(&Instruction::I32LtU);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

    // Check forwarding bit on hdr0
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::I32Load(mem0(0, 2)));
    f.instruction(&Instruction::LocalTee(5));
    f.instruction(&Instruction::I32Const(OBJ_FLAG_FORWARDED as i32));
    f.instruction(&Instruction::I32And);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::I32Load(mem0(4, 2)));
    f.instruction(&Instruction::LocalSet(10));
    emit_repack_ptr(&mut f, 0, 10);
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

    // Compute byte_size from kind & aux.
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::I32Load(mem0(4, 2)));
    f.instruction(&Instruction::LocalSet(6)); // aux
    f.instruction(&Instruction::LocalGet(5));
    f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
    f.instruction(&Instruction::I32And);
    f.instruction(&Instruction::LocalSet(7)); // kind

    emit_compute_obj_byte_size(&mut f);

    // new_temp = $arena_alloc(byte_size)
    f.instruction(&Instruction::LocalGet(8));
    f.instruction(&Instruction::Call(FN_ARENA_ALLOC));
    f.instruction(&Instruction::LocalTee(9));
    f.instruction(&Instruction::I32Eqz);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

    // memory.copy(new_temp, old_ptr, byte_size)
    f.instruction(&Instruction::LocalGet(9));
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::LocalGet(8));
    f.instruction(&Instruction::MemoryCopy {
        src_mem: 0,
        dst_mem: 0,
    });

    // reloc = (new_temp - temp_start) + mark
    f.instruction(&Instruction::LocalGet(9));
    f.instruction(&Instruction::LocalGet(2));
    f.instruction(&Instruction::I32Sub);
    f.instruction(&Instruction::LocalGet(1));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(10));

    // Mark old_ptr forwarded before recursing.
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::LocalGet(5));
    f.instruction(&Instruction::I32Const(OBJ_FLAG_FORWARDED as i32));
    f.instruction(&Instruction::I32Or);
    f.instruction(&Instruction::I32Store(mem0(0, 2)));
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::LocalGet(10));
    f.instruction(&Instruction::I32Store(mem0(4, 2)));

    // Recursively promote child Val64 fields inside new_temp.
    emit_promote_children(&mut f);

    emit_repack_ptr(&mut f, 0, 10);
    f.instruction(&Instruction::End);
    f
}

fn emit_repack_ptr(f: &mut Function, orig_val_local: u32, ptr_local: u32) {
    // Keep high 32 bits of orig_val_local (either TAG_PTR or TAG_NOMINAL+inner_tag+tag_id),
    // replace low 32 bits with ptr_local.
    f.instruction(&Instruction::LocalGet(orig_val_local));
    f.instruction(&Instruction::I64Const(-0x1_0000_0000_i64));
    f.instruction(&Instruction::I64And);
    f.instruction(&Instruction::LocalGet(ptr_local));
    f.instruction(&Instruction::I64ExtendI32U);
    f.instruction(&Instruction::I64Or);
}

fn emit_compute_obj_byte_size(f: &mut Function) {
    // kind in local 7, aux in local 6, old_ptr in local 3 -> writes byte_size into local 8.
    f.instruction(&Instruction::I32Const(16));
    f.instruction(&Instruction::LocalSet(8));

    // OBJ_STRING: 8 + aux
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_STRING as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(8));
    f.instruction(&Instruction::LocalGet(6));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(8));
    f.instruction(&Instruction::End);

    // OBJ_UTF16: 8 + aux * 2
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_UTF16 as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(8));
    f.instruction(&Instruction::LocalGet(6));
    f.instruction(&Instruction::I32Const(1));
    f.instruction(&Instruction::I32Shl);
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(8));
    f.instruction(&Instruction::End);

    // OBJ_TAGGED: 16 + i32.load(old_ptr + 12) * 8
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(16));
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::I32Load(mem0(12, 2)));
    f.instruction(&Instruction::I32Const(3));
    f.instruction(&Instruction::I32Shl);
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(8));
    f.instruction(&Instruction::End);

    // OBJ_RECORD / OBJ_DICT: 8 + aux * 16
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_RECORD as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_DICT as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::I32Or);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(8));
    f.instruction(&Instruction::LocalGet(6));
    f.instruction(&Instruction::I32Const(4));
    f.instruction(&Instruction::I32Shl);
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(8));
    f.instruction(&Instruction::End);

    // OBJ_CLOSURE: 16 + aux * 8
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_CLOSURE as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(16));
    f.instruction(&Instruction::LocalGet(6));
    f.instruction(&Instruction::I32Const(3));
    f.instruction(&Instruction::I32Shl);
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(8));
    f.instruction(&Instruction::End);

    // OBJ_VAR_CELL | OBJ_BOXED_AGG | OBJ_LIST_SLICE | OBJ_I64 | OBJ_U64 | OBJ_BOXED_F64: 16
    let _ = (
        OBJ_VAR_CELL,
        OBJ_BOXED_AGG,
        OBJ_LIST_SLICE,
        OBJ_I64,
        OBJ_U64,
        OBJ_BOXED_F64,
    );
}

fn emit_promote_children(f: &mut Function) {
    // locals: 7=kind, 9=new_temp, 6=aux, 11=idx, 12=count, 13=addr/tmp, 14=child
    f.instruction(&Instruction::Block(BlockType::Empty));

    // OBJ_TAGGED (16 + i*8) or OBJ_CLOSURE (16 + i*8)
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_CLOSURE as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::I32Or);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_TAGGED as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::If(BlockType::Result(ValType::I32)));
    f.instruction(&Instruction::LocalGet(9));
    f.instruction(&Instruction::I32Load(mem0(12, 2)));
    f.instruction(&Instruction::Else);
    f.instruction(&Instruction::LocalGet(6));
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::LocalSet(12));
    emit_promote_strided_loop(f, 16, 8);
    f.instruction(&Instruction::Br(1));
    f.instruction(&Instruction::End);

    // OBJ_RECORD or OBJ_DICT (16 + i*16, i.e., +8 header +8 key + i*16)
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_RECORD as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_DICT as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::I32Or);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(6));
    f.instruction(&Instruction::LocalSet(12));
    emit_promote_strided_loop(f, 16, 16);
    f.instruction(&Instruction::Br(1));
    f.instruction(&Instruction::End);

    // OBJ_VAR_CELL or OBJ_BOXED_AGG (single Val64 at +8)
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_VAR_CELL as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_BOXED_AGG as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::I32Or);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(9));
    f.instruction(&Instruction::LocalGet(9));
    f.instruction(&Instruction::I64Load(mem0(8, 3)));
    f.instruction(&Instruction::LocalGet(1));
    f.instruction(&Instruction::LocalGet(2));
    f.instruction(&Instruction::Call(FN_PROMOTE_VAL));
    f.instruction(&Instruction::I64Store(mem0(8, 3)));
    f.instruction(&Instruction::Br(1));
    f.instruction(&Instruction::End);

    // OBJ_LIST_SLICE or OBJ_LIST_ITER (backing_ptr at +8 as i32)
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_LIST_SLICE as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I32Const(OBJ_LIST_ITER as i32));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::I32Or);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(9));
    f.instruction(&Instruction::I64Const(
        TAG_MASK as i64 | ((TAG_PTR as i64) << TAG_SHIFT),
    ));
    f.instruction(&Instruction::LocalGet(9));
    f.instruction(&Instruction::I32Load(mem0(8, 2)));
    f.instruction(&Instruction::I64ExtendI32U);
    f.instruction(&Instruction::I64Or);
    f.instruction(&Instruction::LocalGet(1));
    f.instruction(&Instruction::LocalGet(2));
    f.instruction(&Instruction::Call(FN_PROMOTE_VAL));
    f.instruction(&Instruction::I32WrapI64);
    f.instruction(&Instruction::I32Store(mem0(8, 2)));
    f.instruction(&Instruction::End);

    f.instruction(&Instruction::End);
}

fn emit_promote_strided_loop(f: &mut Function, base_off: i32, stride: i32) {
    // local 9 = new_temp, local 12 = count, local 11 = idx, local 1 = mark, local 2 = temp_start
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::LocalSet(11));
    f.instruction(&Instruction::Block(BlockType::Empty));
    f.instruction(&Instruction::Loop(BlockType::Empty));
    f.instruction(&Instruction::LocalGet(11));
    f.instruction(&Instruction::LocalGet(12));
    f.instruction(&Instruction::I32GeU);
    f.instruction(&Instruction::BrIf(1));

    // addr = new_temp + base_off + idx * stride (put in local 7 since kind no longer needed)
    f.instruction(&Instruction::LocalGet(9));
    f.instruction(&Instruction::I32Const(base_off));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalGet(11));
    f.instruction(&Instruction::I32Const(stride));
    f.instruction(&Instruction::I32Mul);
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalTee(7));

    f.instruction(&Instruction::LocalGet(7));
    f.instruction(&Instruction::I64Load(mem0(0, 3)));
    f.instruction(&Instruction::LocalGet(1));
    f.instruction(&Instruction::LocalGet(2));
    f.instruction(&Instruction::Call(FN_PROMOTE_VAL));
    f.instruction(&Instruction::I64Store(mem0(0, 3)));

    f.instruction(&Instruction::LocalGet(11));
    f.instruction(&Instruction::I32Const(1));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(11));
    f.instruction(&Instruction::Br(0));
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::End);
}
