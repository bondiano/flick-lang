//! The table that leads from a closure to its code.

use std::collections::BTreeMap;

use flick_vm_core::flat::UNKNOWN_TABLE_IDX;
use wasm_encoder::{
    BlockType, ConstExpr, ElementSection, Elements, Function, Instruction, RefType, TableSection,
    TableType, ValType,
};

use super::super::layout::{
    BAILOUT_LEAVE, GL_BAILOUT_CODE, GL_HEAP_BASE, TAG_MASK, TAG_SHIFT, TAG_STATIC_CLOSURE, mem0,
};
use super::item_views::{Kind, Version};
use super::select::HeapPlan;
use super::{FN_NO_CODE, IMP_CLOSURE_CODE, IMP_KEEP, emit};

/// The function of each code, and after them the `versions` for items in lists.
pub(super) fn closure_table(
    plan: &HeapPlan,
    func_index_by_code: &BTreeMap<usize, u32>,
    versions: &BTreeMap<Kind, Version>,
) -> (TableSection, ElementSection) {
    let bytecode = &plan.bytecode;
    // every code has a place, so a closure leads to its own without a search
    let functions = bytecode.functions.len();
    let table_len = u64::try_from(2 * functions).expect("functions fit u64");
    let mut tables = TableSection::new();
    tables.table(TableType {
        element_type: RefType::FUNCREF,
        minimum: table_len,
        maximum: Some(table_len),
        table64: false,
        shared: false,
    });
    let mut targets: Vec<u32> = (bytecode.functions.iter().enumerate())
        .map(|(code, function)| match func_index_by_code.get(&code) {
            Some(&index) if plan.rests.contains(code) => index,
            Some(&index) if function.params.len() == 2 && !plan.cut.at_start.contains(&code) => {
                index
            }
            _ => FN_NO_CODE,
        })
        .collect();
    targets.resize(2 * functions, FN_NO_CODE);
    for (kind, version) in versions {
        if kind.is_applied() && bytecode.functions[kind.code].params.len() == 2 {
            targets[functions + kind.code] = version.function;
        }
    }
    let mut elements = ElementSection::new();
    elements.active(
        Some(0),
        &ConstExpr::i32_const(0),
        Elements::Functions(targets.into()),
    );
    (tables, elements)
}

/// What a closure runs whose function is not compiled: the interpreter goes on at
/// the start of that. Its number is that of its place, as `exits::first_places`
/// has them.
pub(super) fn no_code() -> Function {
    let (closure, argument) = (0, 1);
    let mut function = Function::new([]);
    for instruction in [
        Instruction::I32Const(BAILOUT_LEAVE),
        Instruction::GlobalSet(GL_BAILOUT_CODE),
        Instruction::LocalGet(closure),
        Instruction::I64Const(i64::from(TAG_SHIFT)),
        Instruction::I64ShrU,
        Instruction::I64Const(((TAG_MASK >> TAG_SHIFT) | TAG_STATIC_CLOSURE).cast_signed()),
        Instruction::I64Eq,
        Instruction::If(BlockType::Result(ValType::I32)),
        Instruction::LocalGet(closure),
        Instruction::I32WrapI64,
        Instruction::Else,
        Instruction::LocalGet(closure),
        Instruction::I32WrapI64,
        // a pointer counts words
        Instruction::I32Const(3),
        Instruction::I32Shl,
        // which `Body` adds in the other functions
        Instruction::GlobalGet(GL_HEAP_BASE),
        Instruction::I32Add,
        Instruction::I32Load(mem0(emit::AUX, 2)),
        Instruction::Call(IMP_CLOSURE_CODE),
        Instruction::End,
        Instruction::LocalGet(closure),
        Instruction::LocalGet(argument),
        Instruction::ReturnCall(IMP_KEEP),
        Instruction::End,
    ] {
        function.instruction(&instruction);
    }
    function
}

/// The place in the table of closures whose code the image does not have.
pub(super) const NO_CODE: u32 = UNKNOWN_TABLE_IDX;
