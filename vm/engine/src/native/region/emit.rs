//! What the emitters of a region module share, and the functions around its code.

#![cfg(feature = "wasm-region-emit")]

use std::collections::BTreeMap;

use wasm_encoder::{BlockType, Instruction};

use super::body::Body;
use super::emit_calls::FnEmitter;
use super::facts::RegionFacts;
use super::heap::emit::bail_if;
use super::heap::{HeapContext, IMP_KEEP};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::hot::HotCall;
use super::layout::{
    BAILOUT_GUARD, GL_BAILOUT_CODE, GL_CACHE_BASE, GL_CALL, GL_EXECUTION, GL_FUEL, GL_HANDLER,
    GL_HOOK_FLAGS, GL_ITEMS, GL_STACK_BUDGET, GL_STATE, GL_UNWIND_LOOP, HOOK_FORCE_GUARD,
    HOOK_FORCE_TRAP, val_uninit,
};
use crate::opcode::Prepared as EnginePrepared;

pub(crate) struct EmitContext<'a> {
    pub(crate) bytecode: &'a EnginePrepared,
    pub(crate) facts: &'a RegionFacts,
    pub(crate) func_index_by_code: &'a BTreeMap<usize, u32>,
    pub(crate) global_slot_by_idx: &'a BTreeMap<usize, u32>,
    pub(crate) apply_type_idx: u32,
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) hot: Vec<HotCall>,
    pub(crate) heap: HeapContext<'a>,
}

/// The parameters are the values of the first globals: the execution, the state,
/// the fuel, the hook flags and the stack budget.
pub(super) fn build_reset_state(user_global_count: usize) -> Body {
    let mut f = Body::new(5, []);
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::GlobalSet(GL_EXECUTION));
    f.instruction(&Instruction::LocalGet(1));
    f.instruction(&Instruction::GlobalSet(GL_STATE));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I32Const(-1));
    f.instruction(&Instruction::GlobalSet(GL_UNWIND_LOOP));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::GlobalSet(GL_HANDLER));
    f.instruction(&Instruction::LocalGet(2));
    f.instruction(&Instruction::GlobalSet(GL_FUEL));
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::GlobalSet(GL_HOOK_FLAGS));
    f.instruction(&Instruction::LocalGet(4));
    f.instruction(&Instruction::GlobalSet(GL_STACK_BUDGET));
    f.instruction(&Instruction::GlobalGet(GL_CALL));
    f.instruction(&Instruction::I64Const(1 << 32));
    f.instruction(&Instruction::I64Add);
    f.instruction(&Instruction::GlobalSet(GL_CALL));
    for i in 0..u32::try_from(user_global_count).expect("global count fits u32") {
        f.instruction(&Instruction::I64Const(val_uninit() as i64));
        f.instruction(&Instruction::GlobalSet(GL_CACHE_BASE + i));
    }
    f.instruction(&Instruction::End);
    f
}

/// The function that the machine calls. If it `yields`, the machine gets the list of
/// the items as the last value the call keeps, or 0 when there is none.
pub(super) fn build_entry_wrapper(target_fn: u32, param_count: usize, yields: bool) -> Body {
    let mut f = Body::new(param_count, []);
    f.instruction(&Instruction::GlobalGet(GL_HOOK_FLAGS));
    f.instruction(&Instruction::I32Const(HOOK_FORCE_TRAP));
    f.instruction(&Instruction::I32And);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::Unreachable);
    f.instruction(&Instruction::End);

    f.instruction(&Instruction::GlobalGet(GL_HOOK_FLAGS));
    f.instruction(&Instruction::I32Const(HOOK_FORCE_GUARD));
    f.instruction(&Instruction::I32And);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(BAILOUT_GUARD));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I64Const(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

    emit_is_out_of_fuel(&mut f);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(BAILOUT_GUARD));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I64Const(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);
    emit_use_fuel(&mut f);

    for i in 0..u32::try_from(param_count).expect("param_count fits u32") {
        f.instruction(&Instruction::LocalGet(i));
    }
    if yields {
        f.instruction(&Instruction::I64Const(0));
        f.instruction(&Instruction::GlobalSet(GL_ITEMS));
    }
    f.instruction(&Instruction::Call(target_fn));
    if yields {
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::GlobalGet(GL_ITEMS));
        f.instruction(&Instruction::I64Const(0));
        f.instruction(&Instruction::Call(IMP_KEEP));
        f.instruction(&Instruction::Drop);
    }
    f.instruction(&Instruction::End);
    f
}

/// Uses a unit of fuel, or leaves the function when there is none.
pub(crate) fn emit_fuel_tick(em: &mut FnEmitter<'_, '_>) {
    emit_is_out_of_fuel(&mut em.f);
    bail_if(em);
    emit_use_fuel(&mut em.f);
}

fn emit_is_out_of_fuel(f: &mut Body) {
    f.instruction(&Instruction::GlobalGet(GL_FUEL));
    f.instruction(&Instruction::I64Const(0));
    f.instruction(&Instruction::I64LeS);
}

fn emit_use_fuel(f: &mut Body) {
    f.instruction(&Instruction::GlobalGet(GL_FUEL));
    f.instruction(&Instruction::I64Const(i64::MAX));
    f.instruction(&Instruction::I64Ne);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::GlobalGet(GL_FUEL));
    f.instruction(&Instruction::I64Const(1));
    f.instruction(&Instruction::I64Sub);
    f.instruction(&Instruction::GlobalSet(GL_FUEL));
    f.instruction(&Instruction::End);
}
