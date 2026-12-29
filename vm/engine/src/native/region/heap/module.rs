//! Encodes the regions of a program into one module.

use std::collections::BTreeMap;
use std::sync::Arc;

use flick_vm_core::flat::UNKNOWN_TABLE_IDX;
use wasm_encoder::{
    BlockType, BranchHints, CodeSection, Function, FunctionSection, Instruction, MemorySection,
    Module, TypeSection, ValType,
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
    BAILOUT_LEAVE, GL_BAILOUT_CODE, GL_CACHE_BASE, GL_HEAP_BASE, TAG_MASK, TAG_SHIFT,
    TAG_STATIC_CLOSURE, mem0,
};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::super::select::RegionPlan;
use super::exits::{self, Place};
use super::host::RegionHost;
use super::sections::{
    HEAP_PAGES, TY_APPLY, TY_EMPTY, TY_NUMBER, TY_ORDER, TY_RELEASE, TY_RESET, TY_REUSE, TY_SETTLE,
    TY_SORT, TY_STRING, TY_UNIQUE, TY_WIDE, TYPES, closure_table, exports, fixed_types, globals,
    imports, index, memory,
};
use super::select::HeapPlan;
use super::{
    FN_ADD, FN_ALLOC, FN_ANSWER, FN_APPEND, FN_EMPTY, FN_EQUAL, FN_FIND, FN_JOIN, FN_LOG_CELL,
    FN_RELEASE, FN_RESUME, FN_REUSE, FN_SETTLE, FN_STRING, FN_UNIQUE, FN_WIDE, HeapContext,
    IMP_CLOSURE_CODE, IMP_KEEP, cells, comparers, emit, equality, lists, objects, resume, sorts,
    strings, wide,
};
use crate::native::backend::RegionImage;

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
    let facts = &RegionFacts::analyze(
        &heap_plan.program,
        bytecode,
        plan,
        &heap_plan.cut,
        &heap_plan.rests,
    );
    let places = exits::first_places(bytecode);
    let helpers = if heap_plan.makers.is_empty() {
        Vec::new()
    } else {
        // the last place is that of a part of a continuation
        helpers((!heap_plan.handlers.is_empty()).then_some(places.len() - 1))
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
        functions.function(if heap_plan.rests.contains(code) {
            TY_APPLY
        } else {
            type_of(&mut types, bytecode.functions[code].params.len())
        });
    }
    let entry_base = index(first, plan.functions.len());
    for entry in &plan.entries {
        functions.function(type_of(&mut types, entry.param_count));
    }
    let reset = index(entry_base, plan.entries.len());
    functions.function(TY_RESET);
    let sorting = sorts::sorting(bytecode, &plan.functions);
    if sorting.is_some() {
        functions.function(type_of(&mut types, 4)).function(TY_SORT);
    }

    let (table, elements) = closure_table(heap_plan, &func_index_by_code);
    let mut global_slot_by_idx: BTreeMap<usize, u32> = BTreeMap::new();
    for (at, &global) in plan.referenced_globals.iter().enumerate() {
        global_slot_by_idx.insert(global, index(GL_CACHE_BASE, at));
    }
    let first_cache = index(GL_CACHE_BASE, plan.referenced_globals.len());
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    let (hot, first_cache) = {
        // their types and functions follow those of the region
        let own = reset + 1 + 2 * u32::from(sorting.is_some());
        let bases = (index(TYPES, type_by_arity.len() - 1), own);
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
            getters: &heap_plan.getters,
            leaving: &heap_plan.leaving,
            loops: heap_plan.first_loop..heap_plan.first_loop + heap_plan.loops.len(),
            handlers: &heap_plan.handlers,
            rests: &heap_plan.rests,
            yielding: &heap_plan.yielding,
            raising: &heap_plan.raising,
            cut: &heap_plan.cut,
            comparers: &heap_plan.comparers,
            compare: reset + 1,
            sort: reset + 2,
            stores: 0,
            origins: &heap_plan.origins,
            places,
            host: RegionHost::new(bytecode),
        },
    };
    let mut hints = BranchHints::new();
    for (at, &function) in plan.functions.iter().enumerate() {
        let body = emit_function_body(&mut ctx, function);
        hints.function_hints(index(first, at), body.hints());
        code.raw(&body.finish());
    }
    let sort = sorting.map(|code| sorts::sort(&mut ctx, code));
    let mut heap = ctx.heap;
    for entry in &plan.entries {
        let target = func_index_by_code[&entry.code];
        code.raw(&build_entry_wrapper(target, entry.param_count, entry.yields).finish());
    }
    code.raw(&build_reset_state(plan.referenced_globals.len()).finish());
    if let Some(sort) = sort {
        let (compare, stores) = comparers::compare(&heap_plan.comparers, &func_index_by_code);
        hints.function_hints(heap.sort, sort.hints());
        code.raw(&compare.finish()).raw(&sort.finish());
        heap.stores += stores;
    }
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

/// The functions that manage blocks: the index, the type and the body of each. With them
/// come those for handlers, if there are any: their parts are left at `place`.
fn helpers(place: Option<usize>) -> Vec<(u32, u32, Vec<u8>)> {
    let mut helpers = vec![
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
    ];
    if let Some(place) = place {
        let place = i32::try_from(place).expect("places fit i32");
        helpers.extend([
            (FN_FIND, TY_NUMBER, resume::find()),
            (FN_ANSWER, TY_STRING, resume::answer()),
            (FN_SETTLE, TY_SETTLE, resume::settle(place)),
            (FN_RESUME, TY_APPLY, resume::resume(place)),
        ]);
    }
    debug_assert!(
        (FN_ALLOC..)
            .zip(&helpers)
            .all(|(at, helper)| at == helper.0)
    );
    (helpers.into_iter())
        .map(|(at, ty, body)| (at, ty, body.finish()))
        .collect()
}

/// What a closure runs whose function is not compiled: the interpreter goes on at
/// the start of that. Its number is that of its place, as `exits::first_places` has
/// them.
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
