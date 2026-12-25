//! Core WebAssembly module emitter (`wasm-encoder` + `wasmparser` validation)
//! for native pure regions.

#![cfg(feature = "wasm-region-emit")]

use std::collections::BTreeMap;

use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, DataSection, ElementSection, Elements, ExportKind,
    ExportSection, Function, FunctionSection, GlobalSection, GlobalType, ImportSection,
    Instruction, MemorySection, MemoryType, Module, RefType, TableSection, TableType, TypeSection,
    ValType,
};
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use wasmparser::Validator;

use super::arena::{
    FN_ARENA_ALLOC, FN_BASE, GL_ARENA_END, GL_ARENA_PTR, GL_BAILOUT_CODE, GL_CACHE_BASE, GL_FUEL,
    GL_HOOK_FLAGS, GL_STACK_BUDGET, GL_UNWIND_LOOP, build_arena_alloc,
};
use super::arena_compact::build_promote_val;
use super::arena_compact_array::build_compact_array;
use super::emit_calls::emit_function_body;
use super::facts::RegionFacts;
#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::heap::HeapContext;
use super::layout::{
    ARENA_INITIAL_PAGES, ARENA_MAX_PAGES, ARENA_START, BAILOUT_GUARD, HOOK_FORCE_GUARD,
    HOOK_FORCE_TRAP, OBJ_FLAG_STRING_ASCII, OBJ_STRING, RegionTables, val_uninit,
};
use super::select::RegionPlan;
use crate::opcode::Prepared as EnginePrepared;

pub(crate) struct EmitContext<'a> {
    pub(crate) bytecode: &'a EnginePrepared,
    pub(crate) facts: &'a RegionFacts,
    pub(crate) tables: &'a mut RegionTables,
    pub(crate) func_index_by_code: &'a BTreeMap<usize, u32>,
    pub(crate) global_slot_by_idx: &'a BTreeMap<usize, u32>,
    pub(crate) apply_type_idx: u32,
    /// The function of each hot intrinsic: `(plugin, intrinsic, index)`.
    #[cfg_attr(
        not(all(
            feature = "vm-plugins",
            feature = "native-regions",
            not(target_arch = "wasm32")
        )),
        allow(
            dead_code,
            reason = "only native builds with VM plugins link hot intrinsics"
        )
    )]
    pub(crate) hot: Vec<(String, String, u32)>,
    /// The global holding the budget of the hot intrinsic called last.
    #[cfg_attr(
        not(all(
            feature = "vm-plugins",
            feature = "native-regions",
            not(target_arch = "wasm32")
        )),
        allow(
            dead_code,
            reason = "only native builds with VM plugins link hot intrinsics"
        )
    )]
    pub(crate) hot_budget: u32,
    /// What a module over the heap needs; `None` in a module with an arena.
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    pub(crate) heap: Option<HeapContext<'a>>,
}

impl EmitContext<'_> {
    /// Whether the memory of the module is the VM heap.
    #[cfg_attr(
        not(all(feature = "native-regions", not(target_arch = "wasm32"))),
        expect(clippy::unused_self, reason = "only native builds have the field")
    )]
    pub(crate) const fn reads_heap(&self) -> bool {
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        return self.heap.is_some();
        #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
        false
    }
}

#[cfg_attr(
    not(all(feature = "native-regions", not(target_arch = "wasm32"))),
    expect(
        clippy::unnecessary_wraps,
        reason = "returns Result for wasmparser validation on native-regions"
    )
)]
pub(crate) fn encode_and_validate_region_module(
    bytecode: &EnginePrepared,
    plan: &RegionPlan,
    facts: &RegionFacts,
    tables: &mut RegionTables,
) -> Result<Vec<u8>, String> {
    let bytes = encode_module(bytecode, plan, facts, tables);
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    Validator::new()
        .validate_all(&bytes)
        .map_err(|err| format!("generated native region wasm failed validation: {err}"))?;
    Ok(bytes)
}

#[expect(
    clippy::too_many_lines,
    reason = "single-pass Wasm module section encoder"
)]
fn encode_module(
    bytecode: &EnginePrepared,
    plan: &RegionPlan,
    facts: &RegionFacts,
    tables: &mut RegionTables,
) -> Vec<u8> {
    let mut types = TypeSection::new();
    // Type 0: prim_binary(i32, i64, i64) -> i64
    types
        .ty()
        .function([ValType::I32, ValType::I64, ValType::I64], [ValType::I64]);
    // Type 1: prim_intrinsic(i32, i32) -> i64
    types
        .ty()
        .function([ValType::I32, ValType::I32], [ValType::I64]);
    // Type 2: prim_match(i32, i64, i32) -> i64
    types
        .ty()
        .function([ValType::I32, ValType::I64, ValType::I32], [ValType::I64]);
    // Type 3: prim_record_update(i32, i64, i32) -> i64
    types
        .ty()
        .function([ValType::I32, ValType::I64, ValType::I32], [ValType::I64]);
    // Type 4: arena_alloc(i32) -> i32
    types.ty().function([ValType::I32], [ValType::I32]);
    // Type 5: promote_val(i64, i32, i32) -> i64
    types
        .ty()
        .function([ValType::I64, ValType::I32, ValType::I32], [ValType::I64]);
    // Type 6: compact_array(i32, i32, i32, i32) -> ()
    types
        .ty()
        .function([ValType::I32, ValType::I32, ValType::I32, ValType::I32], []);
    // Type 7: closure apply(i64, i64) -> i64
    let apply_type_idx = 7;
    types
        .ty()
        .function([ValType::I64, ValType::I64], [ValType::I64]);
    // Type 8: __reset_state(arena_ptr: i32, arena_end: i32, fuel: i64, hook_flags: i32, stack_budget: i32) -> ()
    let reset_type_idx = 8;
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

    let mut type_by_arity: BTreeMap<usize, u32> = BTreeMap::new();
    type_by_arity.insert(2, apply_type_idx);
    let mut next_type_idx = 9_u32;
    let mut ensure_fn_type = |types: &mut TypeSection, arity: usize| -> u32 {
        if let Some(&tid) = type_by_arity.get(&arity) {
            return tid;
        }
        let params = vec![ValType::I64; arity];
        types.ty().function(params, [ValType::I64]);
        let tid = next_type_idx;
        next_type_idx += 1;
        type_by_arity.insert(arity, tid);
        tid
    };

    // Imports strictly in "flick_vm" namespace.
    let mut imports = ImportSection::new();
    imports.import(
        "flick_vm",
        "prim_binary",
        wasm_encoder::EntityType::Function(0),
    );
    imports.import(
        "flick_vm",
        "prim_intrinsic",
        wasm_encoder::EntityType::Function(1),
    );
    imports.import(
        "flick_vm",
        "prim_match",
        wasm_encoder::EntityType::Function(2),
    );
    imports.import(
        "flick_vm",
        "prim_record_update",
        wasm_encoder::EntityType::Function(3),
    );

    let mut functions = FunctionSection::new();
    functions.function(4); // FN_ARENA_ALLOC
    functions.function(5); // FN_PROMOTE_VAL
    functions.function(6); // FN_COMPACT_ARRAY

    let mut func_index_by_code = BTreeMap::new();
    let pure_codes: Vec<usize> = plan.pure_funcs.iter().copied().collect();
    for (idx, &code) in pure_codes.iter().enumerate() {
        let fn_idx = FN_BASE + u32::try_from(idx).expect("func index fits u32");
        func_index_by_code.insert(code, fn_idx);
        let arity = bytecode.functions[code].params.len();
        let tid = ensure_fn_type(&mut types, arity);
        functions.function(tid);
    }

    let entry_fn_base = FN_BASE + u32::try_from(pure_codes.len()).expect("entry base fits u32");
    let mut entry_fn_indices = Vec::with_capacity(plan.entries.len());
    for (idx, entry) in plan.entries.iter().enumerate() {
        let fn_idx = entry_fn_base + u32::try_from(idx).expect("entry index fits u32");
        entry_fn_indices.push((entry.code, fn_idx));
        let tid = ensure_fn_type(&mut types, entry.param_count);
        functions.function(tid);
    }
    let reset_fn_idx =
        entry_fn_base + u32::try_from(plan.entries.len()).expect("reset idx fits u32");
    functions.function(reset_type_idx);

    // The functions of hot intrinsics follow the region's own, their types
    // the region's types.
    let hot_budget =
        GL_CACHE_BASE + u32::try_from(plan.referenced_globals.len()).expect("global idx fits u32");
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    let (hot_bases, hot) = {
        let mut hot_bases = Vec::with_capacity(plan.hot.len());
        let mut hot = Vec::with_capacity(plan.hot.len());
        let mut bases = (next_type_idx, reset_fn_idx + 1);
        for (plugin, name, function) in &plan.hot {
            hot_bases.push(bases);
            hot.push((plugin.clone(), name.clone(), function.entry(bases.1)));
            let (types, functions) = function.counts();
            bases = (bases.0 + types, bases.1 + functions);
        }
        (hot_bases, hot)
    };
    #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
    let hot: Vec<(String, String, u32)> = Vec::new();

    // Closure indirect call table.
    let mut tables_sec = TableSection::new();
    let table_len = u64::try_from(plan.closure_targets.len().max(1)).expect("table len fits u64");
    tables_sec.table(TableType {
        element_type: RefType::FUNCREF,
        minimum: table_len,
        maximum: Some(table_len),
        table64: false,
        shared: false,
    });

    // Static string data segment starting at ARENA_START (0x1000).
    let (static_data, arena_base_addr) = build_static_string_data(tables);
    let min_pages = ARENA_INITIAL_PAGES
        .max(u32::try_from((arena_base_addr + 65_535) / 65_536).unwrap_or(ARENA_INITIAL_PAGES));
    let mut memories = MemorySection::new();
    memories.memory(MemoryType {
        minimum: u64::from(min_pages),
        maximum: Some(u64::from(ARENA_MAX_PAGES)),
        memory64: false,
        shared: false,
        page_size_log2: None,
    });

    // Globals
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(arena_base_addr),
    ); // GL_ARENA_PTR
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const((min_pages * 65_536) as i32),
    ); // GL_ARENA_END
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(0),
    ); // GL_BAILOUT_CODE
    globals.global(
        GlobalType {
            val_type: ValType::I64,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i64_const(0),
    ); // GL_FUEL
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(0),
    ); // GL_HOOK_FLAGS
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(-1),
    ); // GL_UNWIND_LOOP
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(0),
    ); // GL_UNWIND_HAS_VAL
    globals.global(
        GlobalType {
            val_type: ValType::I64,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i64_const(0),
    ); // GL_UNWIND_VAL
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(i32::MAX),
    ); // GL_STACK_BUDGET

    let mut global_slot_by_idx = BTreeMap::new();
    let mut export_globals = Vec::new();
    for (idx, &gid) in plan.referenced_globals.iter().enumerate() {
        let slot = GL_CACHE_BASE + u32::try_from(idx).expect("global cache idx fits u32");
        global_slot_by_idx.insert(gid, slot);
        export_globals.push((gid, slot));
        globals.global(
            GlobalType {
                val_type: ValType::I64,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i64_const(val_uninit() as i64),
        );
    }

    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    if !plan.hot.is_empty() {
        globals.global(
            GlobalType {
                val_type: ValType::I64,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i64_const(0),
        );
    }

    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    exports.export("__arena_alloc", ExportKind::Func, FN_ARENA_ALLOC);
    exports.export("__reset_state", ExportKind::Func, reset_fn_idx);
    exports.export("__arena_ptr", ExportKind::Global, GL_ARENA_PTR);
    exports.export("__bailout_code", ExportKind::Global, GL_BAILOUT_CODE);
    exports.export("__unwind_loop", ExportKind::Global, GL_UNWIND_LOOP);
    exports.export("__fuel", ExportKind::Global, GL_FUEL);
    for (gid, slot) in &export_globals {
        exports.export(&format!("__g_{gid}"), ExportKind::Global, *slot);
    }
    for &(code, fn_idx) in &entry_fn_indices {
        exports.export(&format!("entry_{code}"), ExportKind::Func, fn_idx);
    }

    let mut elems = ElementSection::new();
    if !plan.closure_targets.is_empty() {
        let func_indices: Vec<u32> = plan
            .closure_targets
            .iter()
            .map(|c| func_index_by_code[c])
            .collect();
        elems.active(
            Some(0),
            &ConstExpr::i32_const(0),
            Elements::Functions(func_indices.into()),
        );
    }

    let mut code_sec = CodeSection::new();
    code_sec.function(&build_arena_alloc());
    code_sec.function(&build_promote_val());
    code_sec.function(&build_compact_array(plan.referenced_globals.len()));

    {
        let mut ctx = EmitContext {
            bytecode,
            facts,
            tables,
            func_index_by_code: &func_index_by_code,
            global_slot_by_idx: &global_slot_by_idx,
            apply_type_idx,
            hot,
            hot_budget,
            #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
            heap: None,
        };
        for &code in &pure_codes {
            let func = emit_function_body(&mut ctx, code);
            code_sec.function(&func);
        }
    }

    for entry in &plan.entries {
        let target_fn = func_index_by_code[&entry.code];
        let wrapper = build_entry_wrapper(target_fn, entry.param_count);
        code_sec.function(&wrapper);
    }
    code_sec.function(&build_reset_state(plan.referenced_globals.len()));
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    for ((_, _, function), bases) in plan.hot.iter().zip(hot_bases) {
        function.splice(&mut types, &mut functions, &mut code_sec, bases, hot_budget);
    }

    let mut data_sec = DataSection::new();
    if !static_data.is_empty() {
        data_sec.active(0, &ConstExpr::i32_const(ARENA_START), static_data);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&imports)
        .section(&functions)
        .section(&tables_sec)
        .section(&memories)
        .section(&globals)
        .section(&exports)
        .section(&elems)
        .section(&code_sec)
        .section(&data_sec);
    module.finish()
}

fn build_static_string_data(tables: &mut RegionTables) -> (Vec<u8>, i32) {
    let mut data = Vec::new();
    let mut offsets = Vec::with_capacity(tables.strings.len());
    for s in &tables.strings {
        let offset = u32::try_from(ARENA_START as usize + data.len()).expect("static offset u32");
        offsets.push(offset);
        let bytes = s.as_bytes();
        let len_u32 = u32::try_from(bytes.len()).expect("static string len u32");
        let hdr = if s.is_ascii() {
            OBJ_STRING | OBJ_FLAG_STRING_ASCII
        } else {
            OBJ_STRING
        };
        data.extend_from_slice(&hdr.to_le_bytes());
        data.extend_from_slice(&len_u32.to_le_bytes());
        data.extend_from_slice(bytes);
        while data.len() % 8 != 0 {
            data.push(0);
        }
    }
    tables.string_offsets = offsets;
    let end = i32::try_from(ARENA_START as usize + data.len()).expect("arena base fits i32");
    (data, end)
}

pub(super) fn build_reset_state(user_global_count: usize) -> Function {
    // params: 0: arena_ptr (i32), 1: arena_end (i32), 2: fuel (i64), 3: hook_flags (i32), 4: stack_budget (i32)
    let mut f = Function::new([]);
    f.instruction(&Instruction::LocalGet(0));
    f.instruction(&Instruction::GlobalSet(GL_ARENA_PTR));
    f.instruction(&Instruction::LocalGet(1));
    f.instruction(&Instruction::GlobalSet(GL_ARENA_END));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I32Const(-1));
    f.instruction(&Instruction::GlobalSet(GL_UNWIND_LOOP));
    f.instruction(&Instruction::LocalGet(2));
    f.instruction(&Instruction::GlobalSet(GL_FUEL));
    f.instruction(&Instruction::LocalGet(3));
    f.instruction(&Instruction::GlobalSet(GL_HOOK_FLAGS));
    f.instruction(&Instruction::LocalGet(4));
    f.instruction(&Instruction::GlobalSet(GL_STACK_BUDGET));
    for i in 0..u32::try_from(user_global_count).expect("global count fits u32") {
        f.instruction(&Instruction::I64Const(val_uninit() as i64));
        f.instruction(&Instruction::GlobalSet(GL_CACHE_BASE + i));
    }
    f.instruction(&Instruction::End);
    f
}

pub(super) fn build_entry_wrapper(target_fn: u32, param_count: usize) -> Function {
    let mut f = Function::new([]);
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

    emit_fuel_tick(&mut f);

    for i in 0..u32::try_from(param_count).expect("param_count fits u32") {
        f.instruction(&Instruction::LocalGet(i));
    }
    f.instruction(&Instruction::Call(target_fn));
    f.instruction(&Instruction::End);
    f
}

pub(crate) fn emit_fuel_tick(f: &mut Function) {
    f.instruction(&Instruction::GlobalGet(GL_FUEL));
    f.instruction(&Instruction::I64Const(0));
    f.instruction(&Instruction::I64LeS);
    f.instruction(&Instruction::If(BlockType::Empty));
    f.instruction(&Instruction::I32Const(BAILOUT_GUARD));
    f.instruction(&Instruction::GlobalSet(GL_BAILOUT_CODE));
    f.instruction(&Instruction::I64Const(0));
    f.instruction(&Instruction::Return);
    f.instruction(&Instruction::End);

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
