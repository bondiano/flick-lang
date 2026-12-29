//! Encodes the regions of a program into one module.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use wasm_encoder::{
    BranchHints, CodeSection, ConstExpr, EntityType, ExportKind, ExportSection, FunctionSection,
    GlobalSection, GlobalType, ImportSection, Instruction, MemorySection, MemoryType, Module,
    TypeSection, ValType,
};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use wasmparser::{Operator, Parser, Payload, Validator};

use super::super::body::{Body, SHARES_MEMORY};
use super::super::emit::{EmitContext, build_entry_wrapper, build_reset_state};
use super::super::emit_calls::emit_function_body;
use super::super::facts::RegionFacts;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::super::hot::HotCall;
use super::super::layout::{
    GL_BAILOUT_CODE, GL_CACHE_BASE, GL_FUEL, GL_HEAP_BASE, GL_NOTES, GL_UNWIND_LOOP, val_uninit,
};
use super::super::select::RegionPlan;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::FN_NO_CODE;
use super::closures::{closure_table, no_code};
use super::exits::{self, Place};
use super::host::RegionHost;
use super::item_views::{self, Kind, Takes, Version};
use super::select::HeapPlan;
use super::{
    FN_ADD, FN_ALLOC, FN_APPEND, FN_BOX, FN_COPY, FN_EMPTY, FN_FITS, FN_FLATTEN, FN_ITEM, FN_JOIN,
    FN_LIST_ITEM, FN_LOG_CELL, FN_PICK, FN_PUT, FN_RELEASE, FN_REUSE, FN_SPLIT, FN_START,
    FN_STRING, FN_UNIQUE, FN_VERSION, FN_WIDE, HeapContext, IMP_CLOSURE_CODE, IMP_FIELD_SLOT,
    IMP_GROW, IMP_KEEP, IMP_LOG_FULL, IMP_METHOD, IMP_NUMBER, IMP_TEXT, cells, equality,
    flat_items, flat_lists, item_calls, joins, lists, objects, projects, strings, wide,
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
const TY_PICK: u32 = 16;
const TYPES: u32 = 17;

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
    let mut versions = item_views::versions(heap_plan);
    let helpers = if heap_plan.makers.is_empty() {
        Vec::new()
    } else {
        helpers(bytecode, &versions)
    };
    let first = index(FN_LIST_ITEM + 1, helpers.len());
    let first_version = index(first, plan.functions.len());
    for (version, function) in versions.values_mut().zip(first_version..) {
        version.function = function;
    }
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
        .function(TY_ORDER)
        .function(TY_WIDE);
    for (_, ty, _) in &helpers {
        functions.function(*ty);
    }
    let mut func_index_by_code = BTreeMap::new();
    for (at, &code) in plan.functions.iter().enumerate() {
        func_index_by_code.insert(code, index(first, at));
        functions.function(type_of(&mut types, bytecode.functions[code].params.len()));
    }
    for kind in versions.keys() {
        let arity = bytecode.functions[kind.code].params.len();
        functions.function(type_of(&mut types, arity));
    }
    let entry_base = index(first_version, versions.len());
    for entry in &plan.entries {
        functions.function(type_of(&mut types, entry.param_count));
    }
    let reset = index(entry_base, plan.entries.len());
    functions.function(TY_RESET);

    let (table, elements) = closure_table(heap_plan, &func_index_by_code, &versions);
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
            with_values: projects::with_values(bytecode),
            versions: &versions,
            stores: 0,
            origins: &heap_plan.origins,
            places: exits::closure_places(bytecode),
            host: RegionHost::new(bytecode),
        },
    };
    let mut hints = BranchHints::new();
    let makes = !helpers.is_empty();
    let known = [
        strings::order(makes),
        equality::equal(),
        projects::list_item(makes),
    ];
    let mut calls: BTreeSet<u32> = known.iter().flat_map(|body| &body.calls).copied().collect();
    let mut bodies = Vec::new();
    let own = plan.functions.iter().map(|&code| (code, Takes::default()));
    let others = (versions.iter()).map(|(kind, version)| (kind.code, version.takes.clone()));
    for (at, (function, takes)) in own.chain(others).enumerate() {
        let body = emit_function_body(&mut ctx, function, takes);
        hints.function_hints(index(first, at), body.hints());
        calls.extend(&body.calls);
        bodies.push(body);
    }
    let heap = ctx.heap;
    let mut code = CodeSection::new();
    code.function(&no_code());
    for body in known
        .into_iter()
        .chain(called(helpers, calls))
        .chain(bodies)
    {
        code.raw(&body.finish());
    }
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
    check(&wasm, first - FN_NO_CODE, heap.stores)?;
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
        .ty()
        .function([ValType::I64, ValType::I32, ValType::I32], [ValType::I64]);
    types
}

/// The constructors of `bytecode` that are the only one of their type, in the order
/// of their numbers, or `None` when all lists have to hold objects.
fn used_sole_tags(bytecode: &Prepared) -> Option<Vec<u32>> {
    let used = sorted_tags(&bytecode.tags);
    // `cut` leaves out the code that says whether there are any
    let sole = bytecode.flat_tables.sole_tags.as_ref()?;
    let used = sole.iter().filter(|tag| used.binary_search(tag).is_ok());
    Some(used.map(|tag| tag.raw()).collect())
}

/// The bodies of the `helpers`, without that of one that no function with these
/// `calls` leads to. It would only take time to compile.
fn called(helpers: Vec<(u32, u32, Body)>, mut calls: BTreeSet<u32>) -> impl Iterator<Item = Body> {
    let mut known = 0;
    while known < calls.len() {
        known = calls.len();
        for (at, _, body) in &helpers {
            if calls.contains(at) {
                calls.extend(&body.calls);
            }
        }
    }
    helpers.into_iter().map(move |(at, _, body)| {
        if calls.contains(&at) {
            return body;
        }
        let mut nothing = Body::new(0, []);
        nothing
            .instruction(&Instruction::Unreachable)
            .instruction(&Instruction::End);
        nothing
    })
}

/// The functions that manage blocks: the index, the type and the body of each.
fn helpers(bytecode: &Prepared, versions: &BTreeMap<Kind, Version>) -> Vec<(u32, u32, Body)> {
    let [reading, changing] = [false, true].map(|changes| {
        (versions.iter())
            .filter(|(kind, version)| kind.item && !kind.closure && version.changes == changes)
            .map(|(kind, _)| index(0, kind.code))
            .collect::<Vec<_>>()
    });
    let helpers = [
        (FN_ALLOC, TY_NUMBER, objects::alloc()),
        (FN_RELEASE, TY_RELEASE, objects::release()),
        (FN_EMPTY, TY_EMPTY, objects::empty()),
        (FN_REUSE, TY_REUSE, objects::reuse()),
        (FN_UNIQUE, TY_UNIQUE, objects::unique()),
        (FN_STRING, TY_STRING, strings::string()),
        (FN_JOIN, TY_APPLY, strings::join()),
        (FN_APPEND, TY_APPLY, joins::append()),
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
        (FN_PICK, TY_PICK, flat_items::pick()),
        (FN_COPY, TY_EMPTY, joins::copied()),
        (
            FN_VERSION,
            TY_NUMBER,
            item_calls::version(&reading, &changing),
        ),
    ];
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

/// Checks a module. A store to a wrong address would corrupt the heap, so all
/// stores after the first `known` functions have to be the `expected` ones.
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
fn check(bytes: &[u8], known: u32, expected: usize) -> Result<(), String> {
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
