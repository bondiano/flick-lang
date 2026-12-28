//! Encodes the regions of a program into one module.

use std::collections::BTreeMap;
use std::sync::Arc;

use flick_vm_core::flat::{TagId, UNKNOWN_TABLE_IDX};
use wasm_encoder::{
    BlockType, BranchHints, CodeSection, ConstExpr, ElementSection, Elements, EntityType,
    ExportKind, ExportSection, Function, FunctionSection, GlobalSection, GlobalType, ImportSection,
    Instruction, MemorySection, MemoryType, Module, RefType, TableSection, TableType, TypeSection,
    ValType,
};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use wasmparser::{Operator, Parser, Payload, Validator};

use super::super::body::SHARES_MEMORY;
use super::super::emit::{EmitContext, build_entry_wrapper, build_reset_state};
use super::super::emit_calls::emit_function_body;
use super::super::facts::RegionFacts;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::super::hot::HotCall;
use super::super::layout::{
    BAILOUT_LEAVE, GL_BAILOUT_CODE, GL_CACHE_BASE, GL_FUEL, GL_HEAP_BASE, GL_NOTES, GL_UNWIND_LOOP,
    TAG_MASK, TAG_SHIFT, TAG_STATIC_CLOSURE, mem0, val_uninit,
};
use super::super::select::RegionPlan;
use super::exits::{self, Place};
use super::host::RegionHost;
use super::select::HeapPlan;
use super::{
    FN_ADD, FN_ALLOC, FN_APPEND, FN_BOX, FN_EMPTY, FN_EQUAL, FN_FITS, FN_FLATTEN, FN_ITEM, FN_JOIN,
    FN_LOG_CELL, FN_NO_CODE, FN_PUT, FN_RELEASE, FN_REUSE, FN_SPLIT, FN_START, FN_STRING,
    FN_UNIQUE, FN_WIDE, HeapContext, IMP_CLOSURE_CODE, IMP_FIELD_SLOT, IMP_GROW, IMP_KEEP,
    IMP_LOG_FULL, IMP_METHOD, IMP_NUMBER, IMP_TEXT, cells, emit, equality, flat_items, flat_lists,
    lists, objects, strings, wide,
};
use crate::flat_tables::sorted_tags;
use crate::native::backend::RegionImage;
use crate::opcode::Prepared;

const TY_FIELD_SLOT: u32 = 0;
/// From one number to another: `alloc` and most imports.
const TY_NUMBER: u32 = 1;
const TY_APPLY: u32 = 2;
const TY_RESET: u32 = 3;
const TY_RELEASE: u32 = 4;
const TY_EMPTY: u32 = 5;
const TY_REUSE: u32 = 6;
const TY_UNIQUE: u32 = 7;
const TY_TEXT: u32 = 8;
const TY_ORDER: u32 = 9;
const TY_STRING: u32 = 10;
const TY_NUMBER_OP: u32 = 11;
const TY_WIDE: u32 = 12;
const TY_ITEM: u32 = 13;
const TY_SPLIT: u32 = 14;
const TY_PUT: u32 = 15;
const TYPES: u32 = 16;

/// The heap commits its own pages, so the module may reach all of them.
const HEAP_PAGES: u64 = 1 << 16;

/// Encodes the regions of a plan, and tells where their functions can be left.
///
/// # Errors
///
/// When the module is invalid or writes memory where it must not, which is a bug
/// of the emitters.
#[expect(clippy::too_many_lines, reason = "the sections share their indices")]
#[cfg_attr(
    not(all(feature = "native-regions", not(target_arch = "wasm32"))),
    expect(clippy::unnecessary_wraps, reason = "`check` needs the native engine")
)]
pub(crate) fn encode(heap_plan: &HeapPlan) -> Result<(RegionImage, Vec<Place>), String> {
    let bytecode = &*heap_plan.bytecode;
    let plan = &heap_plan.regions;
    let facts = &RegionFacts::analyze(&heap_plan.program, bytecode, plan, &heap_plan.cut);
    let helpers = if heap_plan.makers.is_empty() {
        Vec::new()
    } else {
        helpers(bytecode)
    };
    let first = index(FN_EQUAL + 1, helpers.len());
    let mut types = fixed_types();
    let mut type_by_arity = BTreeMap::new();
    type_by_arity.insert(2, TY_APPLY);
    let mut type_of = |types: &mut TypeSection, arity: usize| {
        let next = index(TYPES, type_by_arity.len() - 1);
        *type_by_arity.entry(arity).or_insert_with(|| {
            types
                .ty()
                .function(vec![ValType::I64; arity], [ValType::I64]);
            next
        })
    };

    let mut functions = FunctionSection::new();
    functions
        .function(TY_APPLY)
        .function(TY_ORDER)
        .function(TY_ORDER);
    for (_, ty, _) in &helpers {
        functions.function(*ty);
    }
    let mut func_index_by_code = BTreeMap::new();
    for (at, &code) in plan.functions.iter().enumerate() {
        func_index_by_code.insert(code, index(first, at));
        functions.function(type_of(&mut types, bytecode.functions[code].params.len()));
    }
    let entry_base = index(first, plan.functions.len());
    for entry in &plan.entries {
        functions.function(type_of(&mut types, entry.param_count));
    }
    let reset = index(entry_base, plan.entries.len());
    functions.function(TY_RESET);

    let (table, elements) = closure_table(heap_plan, &func_index_by_code);
    let mut global_slot_by_idx: BTreeMap<usize, u32> = BTreeMap::new();
    for (at, &global) in plan.referenced_globals.iter().enumerate() {
        global_slot_by_idx.insert(global, index(GL_CACHE_BASE, at));
    }
    let first_cache = index(GL_CACHE_BASE, plan.referenced_globals.len());
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    let (hot, first_cache) = {
        // their types and functions follow those of the region
        let bases = (index(TYPES, type_by_arity.len() - 1), reset + 1);
        let hot = hot_calls(plan, bases, first_cache);
        (hot, first_cache + u32::from(!plan.hot.is_empty()))
    };

    let mut code = CodeSection::new();
    code.function(&no_code());
    code.raw(&strings::order(!helpers.is_empty()).finish());
    code.raw(&equality::equal().finish());
    for (_, _, helper) in &helpers {
        code.raw(helper);
    }
    let mut ctx = EmitContext {
        bytecode,
        facts,
        func_index_by_code: &func_index_by_code,
        global_slot_by_idx: &global_slot_by_idx,
        apply_type_idx: TY_APPLY,
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        hot,
        heap: HeapContext {
            next_cache: first_cache,
            counting: &heap_plan.counting,
            making: &heap_plan.making,
            getters: &heap_plan.getters,
            leaving: &heap_plan.leaving,
            first_loop: heap_plan.first_loop,
            yielding: &heap_plan.yielding,
            raising: &heap_plan.raising,
            cut: &heap_plan.cut,
            stores: 0,
            origins: &heap_plan.origins,
            places: exits::closure_places(bytecode),
            host: RegionHost::new(bytecode),
        },
    };
    let mut hints = BranchHints::new();
    for (at, &function) in plan.functions.iter().enumerate() {
        let body = emit_function_body(&mut ctx, function);
        hints.function_hints(index(first, at), body.hints());
        code.raw(&body.finish());
    }
    let heap = ctx.heap;
    for entry in &plan.entries {
        let target = func_index_by_code[&entry.code];
        code.raw(&build_entry_wrapper(target, entry.param_count, entry.yields).finish());
    }
    code.raw(&build_reset_state(plan.referenced_globals.len()).finish());
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    for call in &ctx.hot {
        (call.function).splice(
            &mut types,
            &mut functions,
            &mut code,
            call.bases,
            call.budget,
        );
    }

    let exports = exports(plan, &global_slot_by_idx, entry_base, reset);
    let mut module = Module::new();
    module
        .section(&types)
        .section(&imports())
        .section(&functions)
        .section(&table);
    if !SHARES_MEMORY {
        let mut memories = MemorySection::new();
        memories.memory(memory(Some(HEAP_PAGES)));
        module.section(&memories);
    }
    module
        .section(&globals(plan.referenced_globals.len(), heap.next_cache))
        .section(&exports)
        .section(&elements)
        .section(&hints)
        .section(&code);
    let wasm = module.finish();
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    check(&wasm, helpers.len() + 3, heap.stores)?;
    let image = RegionImage {
        wasm: Arc::new(wasm),
        entries: (plan.entries.iter())
            .map(|entry| (entry.code, entry.param_count))
            .collect(),
        globals: plan.referenced_globals.clone(),
        host: heap.host,
    };
    Ok((image, heap.places))
}

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
fn hot_calls(plan: &RegionPlan, mut bases: (u32, u32), budget: u32) -> Vec<HotCall> {
    let calls = plan.hot.iter().map(|(plugin, name, function)| {
        let (types, functions) = function.counts();
        let call = HotCall {
            plugin: plugin.clone(),
            name: name.clone(),
            function: Arc::clone(function),
            bases,
            budget,
        };
        bases = (bases.0 + types, bases.1 + functions);
        call
    });
    calls.collect()
}

const fn memory(maximum: Option<u64>) -> MemoryType {
    MemoryType {
        minimum: 0,
        maximum,
        memory64: false,
        shared: false,
        page_size_log2: None,
    }
}

fn imports() -> ImportSection {
    debug_assert_eq!((IMP_FIELD_SLOT, IMP_CLOSURE_CODE), (0, 1));
    debug_assert_eq!((IMP_GROW, IMP_LOG_FULL), (2, 3));
    debug_assert_eq!((IMP_METHOD, IMP_TEXT, IMP_NUMBER, IMP_KEEP), (4, 5, 6, 7));
    let mut imports = ImportSection::new();
    for (name, ty) in [
        ("field_slot", TY_FIELD_SLOT),
        ("closure_code", TY_NUMBER),
        ("grow", TY_NUMBER),
        ("log_full", TY_NUMBER),
        ("method", TY_FIELD_SLOT),
        ("text", TY_TEXT),
        ("number", TY_NUMBER_OP),
        ("keep", TY_NUMBER_OP),
    ] {
        imports.import("flick_vm", name, EntityType::Function(ty));
    }
    if SHARES_MEMORY {
        imports.import("flick_vm", "memory", memory(None));
    }
    imports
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
    types.ty().function([ValType::I32], []);
    types.ty().function([ValType::I64], [ValType::I64]);
    types
        .ty()
        .function([ValType::I64, ValType::I32], [ValType::I32]);
    types.ty().function([ValType::I64], [ValType::I32]);
    types
        .ty()
        .function([ValType::I32, ValType::I64, ValType::I64], [ValType::I32]);
    types
        .ty()
        .function([ValType::I64, ValType::I64], [ValType::I32]);
    types.ty().function([ValType::I32], [ValType::I64]);
    types
        .ty()
        .function([ValType::I32, ValType::I64, ValType::I64], [ValType::I64]);
    types
        .ty()
        .function([ValType::I64, ValType::I32], [ValType::I64]);
    types.ty().function([ValType::I32; 3], [ValType::I64]);
    types.ty().function([ValType::I64, ValType::I32], []);
    types
        .ty()
        .function([ValType::I64, ValType::I32, ValType::I64], [ValType::I64]);
    types
}

/// The constructors of `bytecode` that are the only one of their type, in the order
/// of their numbers, or `None` when all lists have to hold objects.
fn used_sole_tags(bytecode: &Prepared) -> Option<Vec<TagId>> {
    let used = sorted_tags(&bytecode.tags);
    // `cut` leaves out the code that says whether there are any
    let sole = bytecode.flat_tables.sole_tags.as_ref()?;
    let used = sole.iter().filter(|tag| used.binary_search(tag).is_ok());
    Some(used.copied().collect())
}

/// The functions that manage blocks: the index, the type and the body of each.
fn helpers(bytecode: &Prepared) -> Vec<(u32, u32, Vec<u8>)> {
    let helpers = [
        (FN_ALLOC, TY_NUMBER, objects::alloc()),
        (FN_RELEASE, TY_RELEASE, objects::release()),
        (FN_EMPTY, TY_EMPTY, objects::empty()),
        (FN_REUSE, TY_REUSE, objects::reuse()),
        (FN_UNIQUE, TY_UNIQUE, objects::unique()),
        (FN_STRING, TY_STRING, strings::string()),
        (FN_JOIN, TY_APPLY, strings::join()),
        (FN_APPEND, TY_APPLY, lists::append()),
        (FN_ADD, TY_APPLY, lists::add()),
        (FN_WIDE, TY_WIDE, wide::wide()),
        (FN_LOG_CELL, TY_RELEASE, cells::log()),
        (FN_ITEM, TY_ITEM, flat_items::item()),
        (FN_FITS, TY_REUSE, flat_items::fits()),
        (FN_SPLIT, TY_SPLIT, flat_items::split()),
        (
            FN_START,
            TY_REUSE,
            flat_lists::start(used_sole_tags(bytecode).as_deref()),
        ),
        (FN_BOX, TY_NUMBER, flat_lists::boxed()),
        (FN_PUT, TY_PUT, flat_lists::put()),
        (FN_FLATTEN, TY_EMPTY, flat_lists::flattened()),
    ]
    .map(|(at, ty, body)| (at, ty, body.finish()));
    debug_assert!(
        (FN_ALLOC..)
            .zip(&helpers)
            .all(|(at, helper)| at == helper.0)
    );
    helpers.into()
}

fn index(base: u32, at: usize) -> u32 {
    base + u32::try_from(at).expect("indices fit u32")
}

fn closure_table(
    plan: &HeapPlan,
    func_index_by_code: &BTreeMap<usize, u32>,
) -> (TableSection, ElementSection) {
    let bytecode = &plan.bytecode;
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
            Some(&index) if function.params.len() == 2 && !plan.cut.at_start.contains(&code) => {
                index
            }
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
    exports.export("__notes", ExportKind::Global, GL_NOTES);
    if SHARES_MEMORY {
        exports.export("__heap_base", ExportKind::Global, GL_HEAP_BASE);
    }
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

/// The globals every region has, in the order of `layout`, then the globals of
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
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_STATE
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_BAILOUT_CODE
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_FUEL
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_HOOK_FLAGS
    add(ValType::I32, &ConstExpr::i32_const(-1)); // GL_UNWIND_LOOP
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_UNWIND_HAS_VAL
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_UNWIND_VAL
    add(ValType::I32, &ConstExpr::i32_const(i32::MAX)); // GL_STACK_BUDGET
    add(ValType::I32, &ConstExpr::i32_const(0)); // GL_HEAP_BASE
    add(ValType::I64, &ConstExpr::i64_const(0)); // GL_ITEMS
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

/// What a closure runs whose function is not compiled: the interpreter goes on at
/// the start of that. Its number is that of its place, as `exits::closure_places`
/// has them.
fn no_code() -> Function {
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

/// Checks a module. A store to a wrong address would corrupt the heap, so all
/// stores after the first `known` functions have to be the `expected` ones.
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
fn check(bytes: &[u8], known: usize, expected: usize) -> Result<(), String> {
    Validator::new()
        .validate_all(bytes)
        .map_err(|err| format!("generated region is invalid: {err}"))?;
    let mut stores = 0;
    let mut at = 0;
    for payload in Parser::new(0).parse_all(bytes) {
        let Payload::CodeSectionEntry(body) = payload.map_err(|err| err.to_string())? else {
            continue;
        };
        at += 1;
        if at <= known {
            continue;
        }
        for operator in body.get_operators_reader().map_err(|err| err.to_string())? {
            stores += usize::from(writes(&operator.map_err(|err| err.to_string())?));
        }
    }
    if stores == expected {
        Ok(())
    } else {
        Err(format!("a heap region has {stores} stores, not {expected}"))
    }
}

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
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
