//! Encodes the regions over the heap into one module.

use std::collections::BTreeMap;

use flick_vm_core::flat::UNKNOWN_TABLE_IDX;
use wasm_encoder::{
    CodeSection, ConstExpr, ElementSection, Elements, EntityType, ExportKind, ExportSection,
    Function, FunctionSection, GlobalSection, GlobalType, ImportSection, Instruction,
    MemorySection, MemoryType, Module, RefType, TableSection, TableType, TypeSection, ValType,
};
use wasmparser::{Operator, Parser, Payload, Validator};

use super::super::arena::{GL_BAILOUT_CODE, GL_CACHE_BASE, GL_FUEL, GL_UNWIND_LOOP};
use super::super::emit::{EmitContext, build_entry_wrapper, build_reset_state};
use super::super::emit_calls::emit_function_body;
use super::super::facts::RegionFacts;
use super::super::layout::{BAILOUT_GUARD, RegionTables, val_uninit};
use super::super::select::RegionPlan;
use super::{IMP_CLOSURE_CODE, IMP_FIELD_SLOT};
use crate::opcode::Prepared as EnginePrepared;

const TY_FIELD_SLOT: u32 = 0;
const TY_CLOSURE_CODE: u32 = 1;
const TY_APPLY: u32 = 2;
const TY_RESET: u32 = 3;

/// What a closure without code here runs; it follows the imports.
const FN_NO_CODE: u32 = IMP_CLOSURE_CODE + 1;
const FN_FIRST: u32 = FN_NO_CODE + 1;

/// The heap commits its own pages, so the module may reach all of them.
const HEAP_PAGES: u64 = 1 << 16;

/// Encodes `plan`, whose `facts` were found.
///
/// # Errors
///
/// When the module is invalid or writes memory, which is a bug of the emitters.
pub(super) fn encode(
    bytecode: &EnginePrepared,
    plan: &RegionPlan,
    facts: &RegionFacts,
) -> Result<Vec<u8>, String> {
    let mut types = fixed_types();
    let mut type_by_arity = BTreeMap::from([(2, TY_APPLY)]);
    let mut type_of = |types: &mut TypeSection, arity: usize| {
        let next = TY_RESET + u32::try_from(type_by_arity.len()).expect("types fit u32");
        *type_by_arity.entry(arity).or_insert_with(|| {
            types
                .ty()
                .function(vec![ValType::I64; arity], [ValType::I64]);
            next
        })
    };

    let mut imports = ImportSection::new();
    debug_assert_eq!((IMP_FIELD_SLOT, IMP_CLOSURE_CODE), (0, 1));
    for (name, ty) in [
        ("field_slot", TY_FIELD_SLOT),
        ("closure_code", TY_CLOSURE_CODE),
    ] {
        imports.import("flick_vm", name, EntityType::Function(ty));
    }

    let mut functions = FunctionSection::new();
    functions.function(TY_APPLY);
    let mut func_index_by_code = BTreeMap::new();
    for (at, &code) in plan.pure_funcs.iter().enumerate() {
        func_index_by_code.insert(code, index(FN_FIRST, at));
        functions.function(type_of(&mut types, bytecode.functions[code].params.len()));
    }
    let entry_base = index(FN_FIRST, plan.pure_funcs.len());
    for entry in &plan.entries {
        functions.function(type_of(&mut types, entry.param_count));
    }
    let reset = index(entry_base, plan.entries.len());
    functions.function(TY_RESET);

    let (tables, elements) = closure_table(bytecode, &func_index_by_code);
    let mut memories = MemorySection::new();
    memories.memory(MemoryType {
        minimum: 0,
        maximum: Some(HEAP_PAGES),
        memory64: false,
        shared: false,
        page_size_log2: None,
    });

    let global_slot_by_idx: BTreeMap<usize, u32> = (plan.referenced_globals.iter().enumerate())
        .map(|(at, &global)| (global, index(GL_CACHE_BASE, at)))
        .collect();
    let first_cache = index(GL_CACHE_BASE, plan.referenced_globals.len());

    let mut code = CodeSection::new();
    code.function(&no_code());
    let mut tables_of_names = RegionTables::build(bytecode, plan);
    let mut ctx = EmitContext {
        bytecode,
        facts,
        tables: &mut tables_of_names,
        func_index_by_code: &func_index_by_code,
        global_slot_by_idx: &global_slot_by_idx,
        apply_type_idx: TY_APPLY,
        hot: Vec::new(),
        hot_budget: 0,
        heap_caches: Some(first_cache),
    };
    for &function in &plan.pure_funcs {
        code.function(&emit_function_body(&mut ctx, function));
    }
    let end_of_caches = ctx.heap_caches.unwrap_or(first_cache);
    for entry in &plan.entries {
        code.function(&build_entry_wrapper(
            func_index_by_code[&entry.code],
            entry.param_count,
        ));
    }
    code.function(&build_reset_state(plan.referenced_globals.len()));

    let exports = exports(plan, &global_slot_by_idx, entry_base, reset);
    let mut module = Module::new();
    module
        .section(&types)
        .section(&imports)
        .section(&functions)
        .section(&tables)
        .section(&memories)
        .section(&globals(plan.referenced_globals.len(), end_of_caches))
        .section(&exports)
        .section(&elements)
        .section(&code);
    let bytes = module.finish();
    Validator::new()
        .validate_all(&bytes)
        .map_err(|err| format!("generated heap region is invalid: {err}"))?;
    expect_only_reads(&bytes)?;
    Ok(bytes)
}

/// The types whose indices are constants.
fn fixed_types() -> TypeSection {
    let mut types = TypeSection::new();
    types
        .ty()
        .function([ValType::I32, ValType::I32], [ValType::I32]);
    types.ty().function([ValType::I32], [ValType::I32]);
    types
        .ty()
        .function([ValType::I64, ValType::I64], [ValType::I64]);
    types.ty().function(
        [
            ValType::I32,
            ValType::I32,
            ValType::I64,
            ValType::I32,
            ValType::I32,
        ],
        [],
    );
    types
}

fn index(base: u32, at: usize) -> u32 {
    base + u32::try_from(at).expect("indices fit u32")
}

fn closure_table(
    bytecode: &EnginePrepared,
    func_index_by_code: &BTreeMap<usize, u32>,
) -> (TableSection, ElementSection) {
    // every code has a place, so a closure leads to its own without a search
    let table_len = u64::try_from(bytecode.functions.len()).expect("functions fit u64");
    let mut tables = TableSection::new();
    tables.table(TableType {
        element_type: RefType::FUNCREF,
        minimum: table_len,
        maximum: Some(table_len),
        table64: false,
        shared: false,
    });
    let targets: Vec<u32> = (bytecode.functions.iter().enumerate())
        .map(|(code, function)| match func_index_by_code.get(&code) {
            Some(&index) if function.params.len() == 2 => index,
            _ => FN_NO_CODE,
        })
        .collect();
    let mut elements = ElementSection::new();
    elements.active(
        Some(0),
        &ConstExpr::i32_const(0),
        Elements::Functions(targets.into()),
    );
    (tables, elements)
}

fn exports(
    plan: &RegionPlan,
    global_slot_by_idx: &BTreeMap<usize, u32>,
    entry_base: u32,
    reset: u32,
) -> ExportSection {
    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    exports.export("__reset_state", ExportKind::Func, reset);
    exports.export("__bailout_code", ExportKind::Global, GL_BAILOUT_CODE);
    exports.export("__unwind_loop", ExportKind::Global, GL_UNWIND_LOOP);
    exports.export("__fuel", ExportKind::Global, GL_FUEL);
    for (global, slot) in global_slot_by_idx {
        exports.export(&format!("__g_{global}"), ExportKind::Global, *slot);
    }
    for (at, entry) in plan.entries.iter().enumerate() {
        exports.export(
            &format!("entry_{}", entry.code),
            ExportKind::Func,
            index(entry_base, at),
        );
    }
    exports
}

/// The globals every region has, in the order of `arena`, then the globals of
/// the program and the caches.
fn globals(program_globals: usize, end: u32) -> GlobalSection {
    let mut section = GlobalSection::new();
    let mut add = |val_type: ValType, value: &ConstExpr| {
        let ty = GlobalType {
            val_type,
            mutable: true,
            shared: false,
        };
        section.global(ty, value);
    };
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_EXECUTION
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_ARENA_END, unused
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_BAILOUT_CODE
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_FUEL
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_HOOK_FLAGS
    add(ValType::I32, &ConstExpr::i32_const(-1)); // GL_UNWIND_LOOP
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_UNWIND_HAS_VAL
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_UNWIND_VAL
    add(ValType::I32, &ConstExpr::i32_const(i32::MAX)); // GL_STACK_BUDGET
    for _ in 0..program_globals {
        add(
            ValType::I64,
            &ConstExpr::i64_const(val_uninit().cast_signed()),
        );
    }
    let first_cache = GL_CACHE_BASE as usize + program_globals;
    for _ in first_cache..end as usize {
        // no shape and no code has this key
        add(ValType::I64, &ConstExpr::i64_const(-1));
    }
    section
}

fn no_code() -> Function {
    let mut function = Function::new([]);
    for instruction in [
        Instruction::I32Const(BAILOUT_GUARD),
        Instruction::GlobalSet(GL_BAILOUT_CODE),
        Instruction::I64Const(0),
        Instruction::End,
    ] {
        function.instruction(&instruction);
    }
    function
}

/// The place in the table of closures whose code the image does not have.
pub(super) const NO_CODE: u32 = UNKNOWN_TABLE_IDX;

/// A write would corrupt the heap: its counts and its free blocks are not known
/// to this module. The emitters share code with those of the arena, which store.
fn expect_only_reads(bytes: &[u8]) -> Result<(), String> {
    for payload in Parser::new(0).parse_all(bytes) {
        let Payload::CodeSectionEntry(body) = payload.map_err(|err| err.to_string())? else {
            continue;
        };
        for operator in body.get_operators_reader().map_err(|err| err.to_string())? {
            let operator = operator.map_err(|err| err.to_string())?;
            if writes(&operator) {
                return Err(format!("a heap region writes memory: {operator:?}"));
            }
        }
    }
    Ok(())
}

const fn writes(operator: &Operator<'_>) -> bool {
    matches!(
        operator,
        Operator::I32Store { .. }
            | Operator::I32Store8 { .. }
            | Operator::I32Store16 { .. }
            | Operator::I64Store { .. }
            | Operator::I64Store8 { .. }
            | Operator::I64Store16 { .. }
            | Operator::I64Store32 { .. }
            | Operator::F32Store { .. }
            | Operator::F64Store { .. }
            | Operator::MemoryGrow { .. }
            | Operator::MemoryFill { .. }
            | Operator::MemoryCopy { .. }
            | Operator::MemoryInit { .. }
    )
}
