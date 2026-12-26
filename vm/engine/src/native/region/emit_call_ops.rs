//! Call, closure, apply, global, self-tail-call, and loop lowering for native regions.

#![cfg(feature = "wasm-region-emit")]

use wasm_encoder::{BlockType, Instruction, ValType};

use super::arena::{
    FN_COMPACT_ARRAY, GL_ARENA_PTR, GL_BAILOUT_CODE, GL_STACK_BUDGET, GL_UNWIND_HAS_VAL,
    GL_UNWIND_LOOP, GL_UNWIND_VAL, mem0,
};
use super::emit::emit_fuel_tick;
use super::emit_calls::FnEmitter;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::heap;
use super::layout::{
    BAILOUT_GUARD, OBJ_CLOSURE, OBJ_KIND_MASK, SCRATCH_ARGS_ADDR, TAG_MASK, TAG_PTR, TAG_SHIFT,
    TAG_STATIC_CLOSURE, UNKNOWN_TABLE_IDX, val_initializing, val_static_closure, val_uninit,
};

pub(super) fn emit_stack_enter(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&Instruction::GlobalGet(GL_STACK_BUDGET));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Sub);
    em.f.instruction(&Instruction::GlobalSet(GL_STACK_BUDGET));
    em.f.instruction(&Instruction::GlobalGet(GL_STACK_BUDGET));
    em.f.instruction(&Instruction::I32Const(0));
    em.f.instruction(&Instruction::I32LtS);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();
}

pub(super) fn emit_stack_leave(em: &mut FnEmitter<'_, '_>) {
    em.f.instruction(&Instruction::GlobalGet(GL_STACK_BUDGET));
    em.f.instruction(&Instruction::I32Const(1));
    em.f.instruction(&Instruction::I32Add);
    em.f.instruction(&Instruction::GlobalSet(GL_STACK_BUDGET));
}

pub(crate) fn emit_direct_call(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    target_code: usize,
    args: &[usize],
) {
    emit_fuel_tick(&mut em.f);
    emit_stack_enter(em);
    for &arg in args {
        let s = em.slot(arg);
        em.f.instruction(&Instruction::LocalGet(s));
    }
    let fn_idx = em.ctx.func_index_by_code[&target_code];
    em.f.instruction(&Instruction::Call(fn_idx));
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
    emit_stack_leave(em);
    em.emit_check_bail_or_unwind();
}

pub(crate) fn emit_tail_call(em: &mut FnEmitter<'_, '_>, target_code: usize, args: &[usize]) {
    emit_fuel_tick(&mut em.f);
    for &arg in args {
        let s = em.slot(arg);
        em.f.instruction(&Instruction::LocalGet(s));
    }
    let fn_idx = em.ctx.func_index_by_code[&target_code];
    em.f.instruction(&Instruction::ReturnCall(fn_idx));
}

pub(crate) fn emit_self_tail_call(em: &mut FnEmitter<'_, '_>, args: &[usize]) {
    emit_fuel_tick(&mut em.f);
    if em.ctx.reads_heap() {
        for &arg in args {
            em.f.instruction(&Instruction::LocalGet(em.slot(arg)));
        }
        let params = em.ctx.bytecode.functions[em.code].params.clone();
        for &slot in params.iter().rev() {
            em.f.instruction(&Instruction::LocalSet(em.slot(slot)));
        }
        emit_restart(em);
        return;
    }
    let count = i32::try_from(args.len()).expect("args len fits i32");
    for (i, &arg) in args.iter().enumerate() {
        let s = em.slot(arg);
        em.f.instruction(&Instruction::I32Const(
            SCRATCH_ARGS_ADDR + i32::try_from(i * 8).expect("arg off"),
        ));
        em.f.instruction(&Instruction::LocalGet(s));
        em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
    }

    // Compact arena allocations made during this iteration when arena grew past mark_local.
    em.f.instruction(&Instruction::GlobalGet(GL_ARENA_PTR));
    em.f.instruction(&Instruction::LocalGet(em.mark_local));
    em.f.instruction(&Instruction::I32GtU);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::LocalGet(em.mark_local));
    em.f.instruction(&Instruction::GlobalGet(GL_ARENA_PTR));
    em.f.instruction(&Instruction::I32Const(count));
    em.f.instruction(&Instruction::I32Const(count));
    em.f.instruction(&Instruction::Call(FN_COMPACT_ARRAY));
    em.f.instruction(&Instruction::GlobalGet(GL_BAILOUT_CODE));
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();
    em.pop_end();

    let params = em.ctx.bytecode.functions[em.code].params.clone();
    for (i, slot) in params.iter().enumerate() {
        em.f.instruction(&Instruction::I32Const(
            SCRATCH_ARGS_ADDR + i32::try_from(i * 8).expect("arg off"),
        ));
        em.f.instruction(&Instruction::I64Load(mem0(0, 3)));
        em.f.instruction(&Instruction::LocalSet(em.slot(*slot)));
    }
    emit_restart(em);
}

/// Goes back to the first block of the function.
fn emit_restart(em: &mut FnEmitter<'_, '_>) {
    if em.blocks_count > 1 {
        em.f.instruction(&Instruction::I32Const(0));
        em.f.instruction(&Instruction::LocalSet(em.pc_local));
    }
    em.f.instruction(&Instruction::Br(em.self_tail_loop_depth));
}

pub(crate) fn emit_closure(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    target_code: usize,
    captures: &[usize],
) {
    let table_idx = em
        .ctx
        .tables
        .closure_table_index
        .get(&target_code)
        .copied()
        .map_or(UNKNOWN_TABLE_IDX, |idx| {
            u32::try_from(idx).unwrap_or(UNKNOWN_TABLE_IDX)
        });
    if captures.is_empty() {
        let v = val_static_closure(
            u32::try_from(target_code).expect("code fits u32"),
            table_idx,
        );
        em.f.instruction(&Instruction::I64Const(v as i64));
        let d = em.slot(dst);
        em.f.instruction(&Instruction::LocalSet(d));
        return;
    }
    let byte_size = 16 + i32::try_from(captures.len() * 8).expect("captures bytes");
    em.f.instruction(&Instruction::I32Const(byte_size));
    em.f.instruction(&Instruction::Call(super::arena::FN_ARENA_ALLOC));
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Eqz);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();

    // Header: kind=OBJ_CLOSURE, aux=capture_count, +8: table_idx, +12: code_idx
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(OBJ_CLOSURE as i32));
    em.f.instruction(&Instruction::I32Store(mem0(0, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(
        i32::try_from(captures.len()).expect("cap len"),
    ));
    em.f.instruction(&Instruction::I32Store(mem0(4, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(table_idx as i32));
    em.f.instruction(&Instruction::I32Store(mem0(8, 2)));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(
        i32::try_from(target_code).expect("code fits i32"),
    ));
    em.f.instruction(&Instruction::I32Store(mem0(12, 2)));

    for (i, &cap) in captures.iter().enumerate() {
        let s = em.slot(cap);
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::LocalGet(s));
        em.f.instruction(&Instruction::I64Store(mem0(
            16 + u64::try_from(i * 8).expect("cap off"),
            3,
        )));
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

pub(crate) fn emit_apply(
    em: &mut FnEmitter<'_, '_>,
    pc: usize,
    dst: usize,
    function: usize,
    argument: usize,
    is_tail: bool,
) {
    if let Some(&target_code) = em.ctx.facts.devirtualized_apply.get(&(em.code, pc)) {
        if is_tail && target_code == em.code && em.has_self_tail {
            emit_self_tail_call(em, &[function, argument]);
            return;
        }
        if is_tail {
            emit_tail_call(em, target_code, &[function, argument]);
            return;
        }
        emit_direct_call(em, dst, target_code, &[function, argument]);
        return;
    }

    let d = em.slot(dst);
    let f = em.slot(function);
    let a = em.slot(argument);
    emit_indirect_apply(em, d, f, a, is_tail);
}

/// Leaves the place in the table of the closure in `s_i64_0`, or
/// `UNKNOWN_TABLE_IDX` when the region has no code for it.
fn emit_table_index(em: &mut FnEmitter<'_, '_>) {
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    if em.ctx.reads_heap() {
        heap::emit::emit_closure_index(em, em.s_i64_0);
        return;
    }
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));

    // Must be tagged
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
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));

    em.f.instruction(&Instruction::I32Const(TAG_STATIC_CLOSURE as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Result(ValType::I32));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(32));
    em.f.instruction(&Instruction::I64ShrU);
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::I32Const(0x3FFF));
    em.f.instruction(&Instruction::I32And);
    em.push_else();
    em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(TAG_PTR as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Result(ValType::I32));
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I32WrapI64);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(0, 2)));
    em.f.instruction(&Instruction::I32Const(OBJ_KIND_MASK as i32));
    em.f.instruction(&Instruction::I32And);
    em.f.instruction(&Instruction::I32Const(OBJ_CLOSURE as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Result(ValType::I32));
    em.f.instruction(&Instruction::LocalGet(em.s_i32_1));
    em.f.instruction(&Instruction::I32Load(mem0(8, 2)));
    em.push_else();
    em.f.instruction(&Instruction::I32Const(UNKNOWN_TABLE_IDX as i32));
    em.pop_end();
    em.push_else();
    em.f.instruction(&Instruction::I32Const(UNKNOWN_TABLE_IDX as i32));
    em.pop_end();
    em.pop_end();
}

pub(crate) fn emit_indirect_apply(
    em: &mut FnEmitter<'_, '_>,
    dst_local: u32,
    fn_local: u32,
    arg_local: u32,
    is_tail: bool,
) {
    emit_fuel_tick(&mut em.f);
    em.f.instruction(&Instruction::LocalGet(fn_local));
    em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
    emit_table_index(em);
    em.f.instruction(&Instruction::LocalTee(em.s_i32_0));
    em.f.instruction(&Instruction::I32Const(UNKNOWN_TABLE_IDX as i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();

    if is_tail {
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::LocalGet(arg_local));
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::ReturnCallIndirect {
            type_index: em.ctx.apply_type_idx,
            table_index: 0,
        });
    } else {
        emit_stack_enter(em);
        em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
        em.f.instruction(&Instruction::LocalGet(arg_local));
        em.f.instruction(&Instruction::LocalGet(em.s_i32_0));
        em.f.instruction(&Instruction::CallIndirect {
            type_index: em.ctx.apply_type_idx,
            table_index: 0,
        });
        em.f.instruction(&Instruction::LocalSet(dst_local));
        emit_stack_leave(em);
        em.emit_check_bail_or_unwind();
    }
}

pub(crate) fn emit_global_load(em: &mut FnEmitter<'_, '_>, dst: usize, global_idx: usize) {
    let gl_slot = em.ctx.global_slot_by_idx[&global_idx];
    em.f.instruction(&Instruction::GlobalGet(gl_slot));
    em.f.instruction(&Instruction::LocalTee(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(val_initializing() as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.push_if(BlockType::Empty);
    em.emit_bail(BAILOUT_GUARD);
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::I64Const(val_uninit() as i64));
    em.f.instruction(&Instruction::I64Eq);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(val_initializing() as i64));
    em.f.instruction(&Instruction::GlobalSet(gl_slot));
    emit_stack_enter(em);
    let init_code = em.ctx.bytecode.globals[global_idx];
    let init_fn = em.ctx.func_index_by_code[&init_code];
    em.f.instruction(&Instruction::Call(init_fn));
    em.f.instruction(&Instruction::LocalSet(em.s_i64_0));
    emit_stack_leave(em);
    em.emit_check_bail_or_unwind();
    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    em.f.instruction(&Instruction::GlobalSet(gl_slot));
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    if em.ctx.reads_heap() {
        heap::emit::emit_evaluated(em);
    }
    em.pop_end();

    em.f.instruction(&Instruction::LocalGet(em.s_i64_0));
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
}

pub(crate) fn emit_loop(
    em: &mut FnEmitter<'_, '_>,
    dst: usize,
    loop_id: usize,
    body_code: usize,
    args: &[usize],
) {
    let mark_loc = em.loop_marks[em.next_loop_idx];
    em.next_loop_idx += 1;
    em.f.instruction(&Instruction::GlobalGet(GL_ARENA_PTR));
    em.f.instruction(&Instruction::LocalSet(mark_loc));

    let body_fn = em.ctx.func_index_by_code[&body_code];
    let id_i32 = i32::try_from(loop_id).expect("loop id fits i32");
    let argc_i32 = i32::try_from(args.len()).expect("args len fits i32");

    em.push_block(BlockType::Empty);
    em.push_loop(BlockType::Empty);
    emit_fuel_tick(&mut em.f);

    emit_stack_enter(em);
    for &arg in args {
        let s = em.slot(arg);
        em.f.instruction(&Instruction::LocalGet(s));
    }
    em.f.instruction(&Instruction::Call(body_fn));
    em.f.instruction(&Instruction::Drop);
    emit_stack_leave(em);

    em.f.instruction(&Instruction::GlobalGet(GL_BAILOUT_CODE));
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();

    // Check $unwind_loop
    em.f.instruction(&Instruction::GlobalGet(GL_UNWIND_LOOP));
    em.f.instruction(&Instruction::I32Const(id_i32));
    em.f.instruction(&Instruction::I32Eq);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I32Const(-1));
    em.f.instruction(&Instruction::GlobalSet(GL_UNWIND_LOOP));

    // Break with value? (`LoopExit { value: None }` means `continue` -> fall out to loop restart.)
    em.f.instruction(&Instruction::GlobalGet(GL_UNWIND_HAS_VAL));
    em.push_if(BlockType::Empty);
    emit_compact_loop_args(em, mark_loc, args, true);
    em.f.instruction(&Instruction::I32Const(SCRATCH_ARGS_ADDR + argc_i32 * 8));
    em.f.instruction(&Instruction::I64Load(mem0(0, 3)));
    let d = em.slot(dst);
    em.f.instruction(&Instruction::LocalSet(d));
    em.f.instruction(&Instruction::Br(3)); // out of If(has_val) -> If(unwind==id) -> Loop -> Block
    em.pop_end();
    em.pop_end();

    // Unwinding an outer loop?
    em.f.instruction(&Instruction::GlobalGet(GL_UNWIND_LOOP));
    em.f.instruction(&Instruction::I32Const(0));
    em.f.instruction(&Instruction::I32GeS);
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();

    // Continue loop: compact arena and branch back to Loop header.
    emit_compact_loop_args(em, mark_loc, args, false);
    em.f.instruction(&Instruction::Br(0));
    em.pop_end(); // Loop
    em.pop_end(); // Block
}

fn emit_compact_loop_args(
    em: &mut FnEmitter<'_, '_>,
    mark_loc: u32,
    args: &[usize],
    has_ret_val: bool,
) {
    let arg_len = i32::try_from(args.len()).expect("arg_len");
    em.f.instruction(&Instruction::GlobalGet(GL_ARENA_PTR));
    em.f.instruction(&Instruction::LocalGet(mark_loc));
    em.f.instruction(&Instruction::I32GtU);
    em.push_if(BlockType::Empty);

    for (i, &arg) in args.iter().enumerate() {
        let s = em.slot(arg);
        em.f.instruction(&Instruction::I32Const(
            SCRATCH_ARGS_ADDR + i32::try_from(i * 8).expect("off"),
        ));
        em.f.instruction(&Instruction::LocalGet(s));
        em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
    }
    if has_ret_val {
        em.f.instruction(&Instruction::I32Const(SCRATCH_ARGS_ADDR + arg_len * 8));
        em.f.instruction(&Instruction::GlobalGet(GL_UNWIND_VAL));
        em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
    }
    em.f.instruction(&Instruction::LocalGet(mark_loc));
    em.f.instruction(&Instruction::GlobalGet(GL_ARENA_PTR));
    em.f.instruction(&Instruction::I32Const(arg_len + i32::from(has_ret_val)));
    em.f.instruction(&Instruction::I32Const(arg_len));
    em.f.instruction(&Instruction::Call(FN_COMPACT_ARRAY));

    em.f.instruction(&Instruction::GlobalGet(GL_BAILOUT_CODE));
    em.push_if(BlockType::Empty);
    em.f.instruction(&Instruction::I64Const(0));
    em.f.instruction(&Instruction::Return);
    em.pop_end();

    em.push_else();
    if has_ret_val {
        em.f.instruction(&Instruction::I32Const(SCRATCH_ARGS_ADDR + arg_len * 8));
        em.f.instruction(&Instruction::GlobalGet(GL_UNWIND_VAL));
        em.f.instruction(&Instruction::I64Store(mem0(0, 3)));
    }
    em.pop_end();
}
