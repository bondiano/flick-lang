//! Deterministic corpus builders and mutation harnesses for fuzzing
//! [`crate::verify_bytecode`] from integration tests.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::BinOp;
use flick_core::ir::memory::{
    CliIntrinsic, HostServiceIntrinsic, Intrinsic, LocalArrayIntrinsic, Name, ValueRep,
};
use flick_core::numeric::{Arith, Num};
use flick_core::types::OpClass;

use crate::block_table::compute_block_lengths;
use crate::flat_tables::FlatPreparedTables;
use crate::functions::Functions;
use crate::opcode::{
    CompiledFunction, CompiledHandlerOp, FunctionDebug, Immediate, Instr, MAX_TAIL_ARGS, Prepared,
    PreparedOp, ValueSource,
};
use crate::opcode_meta::ALL_KINDS;
use crate::verify_bytecode::{BytecodeVerifyError, verify_bytecode};
use flick_vm_core::DictLabelId;

fn minimal_valid_prepared() -> Prepared {
    Prepared {
        record_read_sites: 0,
        functions: vec![CompiledFunction {
            params: vec![],
            slots: 2,
            instructions: vec![
                Instr::Literal {
                    dst: 0,
                    value: Immediate::Int(42),
                },
                Instr::Return { value: 0 },
            ],
            spans: vec![None, None],
            reserve: None,
            block_len: Box::from([1u16, 1]),
            debug: FunctionDebug::default(),
        }]
        .into(),
        ir_codes: vec![0],
        code_indices: BTreeMap::from([(0, 0)]),
        globals: vec![0],
        held: BTreeSet::new(),
        global_names: vec![Name::new("Test", "main")],
        entry: 0,
        root: None,
        tags: vec!["Box".into()],
        dictionary_fields: vec!["show".into()],
        dictionary_label_ids: vec![DictLabelId::intern("show")],
        loops: vec!["L0".into()],
        operations: vec![PreparedOp {
            effect: "Eff".into(),
            op: "op".into(),
            console_fallback: None,
        }],
        #[cfg(not(target_arch = "wasm32"))]
        native_calls: Vec::new(),
        dict_pool: Vec::new(),
        spec_origins: BTreeMap::new(),
        spec_recipes: BTreeMap::new(),
        scalar_arms: BTreeMap::new(),
        scalar_try_callees: BTreeMap::new(),
        pure_unit_arms: BTreeMap::new(),
        binary_closures: BTreeMap::new(),
        c_structs: Vec::new(),
        sole_tags: Vec::new(),
        arena_plans: BTreeMap::new(),
        arena_report: super::opt_auto_arena::VmArenaReport::default(),
        flat_tables: FlatPreparedTables::default(),
    }
}

fn with_first_instr(instr: Instr) -> Prepared {
    let mut p = minimal_valid_prepared();
    p.functions[0].instructions[0] = instr;
    p
}

/// Returns a deterministic corpus of malformed [`Prepared`] bytecode images,
/// each violating a specific verifier invariant.
#[must_use]
pub fn malformed_bytecode_corpus() -> Vec<(&'static str, Prepared)> {
    let mut cases = Vec::new();
    cases.push((
        "local_array_missing_value",
        with_first_instr(Instr::LocalArray {
            dst: 0,
            op: LocalArrayIntrinsic::Store,
            args: vec![0, 1],
        }),
    ));
    cases.push((
        "local_array_wrong_opcode",
        with_first_instr(Instr::Primitive {
            dst: 0,
            kind: Intrinsic::LocalArray(LocalArrayIntrinsic::Load),
            args: vec![0, 1],
        }),
    ));
    push_structural_corpus(&mut cases);
    push_table_corpus(&mut cases);
    push_handler_and_record_corpus(&mut cases);
    push_duplicate_loop_arg_case(&mut cases);
    cases
}

fn push_structural_corpus(cases: &mut Vec<(&'static str, Prepared)>) {
    let mut p = minimal_valid_prepared();
    p.functions = Functions::default();
    cases.push(("empty_functions", p));

    let mut p = minimal_valid_prepared();
    p.entry = 99;
    cases.push(("oob_entry_global", p));

    let mut p = minimal_valid_prepared();
    p.globals[0] = 5;
    cases.push(("oob_global_init", p));

    let mut p = minimal_valid_prepared();
    p.functions[0].params = vec![0];
    cases.push(("global_init_with_params", p));

    cases.push((
        "oob_dst_slot",
        with_first_instr(Instr::Literal {
            dst: 99,
            value: Immediate::Int(1),
        }),
    ));
    cases.push((
        "oob_var_slot",
        with_first_instr(Instr::UpdateCell {
            var: 50,
            op: BinOp::Arith(Arith::Add, Num::Int),
            right: ValueSource::Immediate(Immediate::Int(1)),
        }),
    ));

    let mut p = minimal_valid_prepared();
    p.functions[0].instructions = vec![
        Instr::Literal {
            dst: 0,
            value: Immediate::Bool(true),
        },
        Instr::Branch {
            condition: 0,
            then_pc: 0,
            else_pc: 99,
        },
    ];
    cases.push(("oob_branch_pc", p));

    let mut p = minimal_valid_prepared();
    p.functions[0].instructions.pop();
    p.functions[0].spans.pop();
    cases.push(("missing_terminator", p));

    let mut p = minimal_valid_prepared();
    p.functions[0].spans.pop();
    cases.push(("mismatched_spans_len", p));

    cases.push((
        "oob_call_code",
        with_first_instr(Instr::Call {
            dst: 0,
            code: 7,
            args: vec![],
        }),
    ));
    cases.push((
        "call_arity_mismatch",
        with_first_instr(Instr::Call {
            dst: 0,
            code: 0,
            args: vec![0],
        }),
    ));

    let mut p = minimal_valid_prepared();
    p.functions.push(CompiledFunction {
        params: (0..=MAX_TAIL_ARGS).collect(),
        slots: MAX_TAIL_ARGS + 2,
        instructions: vec![Instr::ReturnUnit],
        spans: vec![None],
        reserve: None,
        block_len: Box::from([1u16]),
        debug: FunctionDebug::default(),
    });
    p.ir_codes.push(1);
    p.code_indices.insert(1, 1);
    p.functions[0].slots = MAX_TAIL_ARGS + 2;
    p.functions[0].instructions[0] = Instr::TailCall {
        dst: 0,
        code: 1,
        args: (0..=MAX_TAIL_ARGS).collect(),
    };
    cases.push(("tail_call_too_many_args", p));
}

fn push_table_corpus(cases: &mut Vec<(&'static str, Prepared)>) {
    cases.push((
        "oob_tag_index",
        with_first_instr(Instr::Construct {
            dst: 0,
            tag: 42,
            fields: vec![],
            dicts: vec![],
            rep: ValueRep::Cell,
            layout: None,
        }),
    ));
    cases.push((
        "oob_dict_field",
        with_first_instr(Instr::Method {
            dst: 0,
            dictionary: 0,
            field: 9,
        }),
    ));
    cases.push((
        "oob_loop_id",
        with_first_instr(Instr::Loop {
            dst: 0,
            id: 12,
            code: 0,
            args: vec![],
        }),
    ));
    cases.push((
        "oob_global_index",
        with_first_instr(Instr::Global { dst: 0, global: 4 }),
    ));
    cases.push((
        "oob_perform_op_id",
        with_first_instr(Instr::Perform {
            dst: 0,
            op_id: 99,
            dicts: vec![],
            args: vec![],
        }),
    ));
}

fn push_handler_and_record_corpus(cases: &mut Vec<(&'static str, Prepared)>) {
    cases.push((
        "duplicate_handler_op",
        with_first_instr(Instr::Handle {
            dst: 0,
            body: 0,
            operations: vec![
                CompiledHandlerOp {
                    op_id: 0,
                    class: OpClass::Tail,
                    dicts: 0,
                    arity: 1,
                    record: false,
                    function: 0,
                },
                CompiledHandlerOp {
                    op_id: 0,
                    class: OpClass::Abort,
                    dicts: 0,
                    arity: 1,
                    record: false,
                    function: 1,
                },
            ],
            ret: None,
            errors: None,
        }),
    ));
    cases.push((
        "oob_handler_return_slot",
        with_first_instr(Instr::Handle {
            dst: 0,
            body: 0,
            operations: vec![],
            ret: Some(55),
            errors: None,
        }),
    ));

    let mut p = minimal_valid_prepared();
    p.operations[0].console_fallback = Some(Intrinsic::Raise);
    cases.push(("non_console_fallback", p));

    cases.push((
        "host_service_arity_mismatch",
        with_first_instr(Instr::HostService {
            dst: 0,
            op: HostServiceIntrinsic::FsReadFile,
            args: vec![0, 1],
        }),
    ));
    cases.push((
        "cli_arity_mismatch",
        with_first_instr(Instr::Cli {
            dst: 0,
            op: CliIntrinsic::RunVersion,
            args: vec![0],
        }),
    ));
    cases.push((
        "closure_bad_param_count",
        with_first_instr(Instr::Closure {
            dst: 0,
            code: 0,
            captures: vec![],
        }),
    ));
    let mut p = with_first_instr(Instr::Field {
        dst: 1,
        object: 0,
        field: "x".into(),
        site: 1,
    });
    p.record_read_sites = 1;
    cases.push(("invalid_record_site", p));

    let mut p = minimal_valid_prepared();
    p.record_read_sites = 1;
    cases.push(("missing_record_site", p));

    cases.push((
        "duplicate_record_field",
        with_first_instr(Instr::Record {
            dst: 0,
            fields: vec![("x".into(), 0), ("x".into(), 1)],
            rep: ValueRep::Cell,
        }),
    ));
    cases.push((
        "update_labels_values_mismatch",
        with_first_instr(Instr::Update {
            dst: 0,
            object: 0,
            labels: vec!["a".into(), "b".into()],
            values: vec![0],
        }),
    ));

    let mut p = minimal_valid_prepared();
    p.code_indices.insert(999, 0);
    cases.push(("corrupt_code_indices", p));
}

fn push_duplicate_loop_arg_case(cases: &mut Vec<(&'static str, Prepared)>) {
    let mut p = minimal_valid_prepared();
    p.functions[0].slots = 3;
    p.functions[0].instructions = vec![
        Instr::Literal {
            dst: 0,
            value: Immediate::Int(1),
        },
        Instr::VarMake { dst: 1, src: 0 },
        Instr::Loop {
            dst: 2,
            id: 0,
            code: 1,
            args: vec![1, 1],
        },
        Instr::Return { value: 1 },
    ];
    p.functions[0].spans = vec![None, None, None, None];
    p.functions[0].block_len = compute_block_lengths(&p.functions[0].instructions);
    let body_instrs = vec![
        Instr::Literal {
            dst: 2,
            value: Immediate::Int(99),
        },
        Instr::VarSet {
            dst: 2,
            var: 0,
            value: 2,
        },
        Instr::ReturnUnit,
    ];
    let body_blocks = compute_block_lengths(&body_instrs);
    p.functions.push(CompiledFunction {
        params: vec![0, 1],
        slots: 3,
        instructions: body_instrs,
        spans: vec![None, None, None],
        reserve: None,
        block_len: body_blocks,
        debug: FunctionDebug::default(),
    });
    p.ir_codes.push(1);
    p.code_indices.insert(1, 1);
    cases.push(("duplicate_loop_arg_slot", p));
}

/// Applies deterministic pseudo-random structural mutations derived from `seed`
/// to a clone of `base` and runs [`verify_bytecode`]. Used by `fuzz_vm.rs`.
pub fn fuzz_mutate_and_verify_bytecode(
    base: &Prepared,
    mut rng_state: u64,
) -> Result<(), BytecodeVerifyError> {
    let mut next = || -> u64 {
        rng_state ^= rng_state >> 12;
        rng_state ^= rng_state << 25;
        rng_state ^= rng_state >> 27;
        rng_state.wrapping_mul(0x2545_f491_4f6c_dd1d)
    };
    let mut mutated = clone_prepared(base);
    let mutations = 1 + usize::try_from(next() % 4).unwrap_or(0);
    for _ in 0..mutations {
        let pick = next() % 19;
        let wild = usize::try_from(next() % 512).unwrap_or(0);
        apply_bytecode_mutation(&mut mutated, pick, wild);
    }
    verify_bytecode(&mutated)
}

fn apply_bytecode_mutation(mutated: &mut Prepared, pick: u64, wild: usize) {
    let fn_len = mutated.functions.len();
    match pick {
        0 => mutated.entry = wild,
        1 if !mutated.globals.is_empty() => {
            let i = wild % mutated.globals.len();
            mutated.globals[i] = wild;
        }
        2 => {
            mutated.ir_codes.pop();
        }
        3 => {
            mutated
                .code_indices
                .insert(u32::try_from(wild).unwrap_or(0), wild);
        }
        4 if fn_len > 0 => mutated.functions[wild % fn_len].slots = wild % 4,
        5 if fn_len > 0 => mutated.functions[wild % fn_len].params.push(wild),
        6 if fn_len > 0 => {
            mutated.functions[wild % fn_len].spans.pop();
        }
        7 if fn_len > 0 => {
            let f = &mut mutated.functions[wild % fn_len];
            f.instructions.pop();
            f.spans.pop();
        }
        8..=17 if fn_len > 0 => {
            let f = &mut mutated.functions[wild % fn_len];
            let ilen = f.instructions.len();
            if ilen > 0 {
                f.instructions[wild % ilen] = mutated_instr(pick, wild);
            }
        }
        _ => {
            mutated.tags.clear();
            mutated.loops.clear();
            mutated.dictionary_fields.clear();
        }
    }
}

fn mutated_instr(pick: u64, wild: usize) -> Instr {
    let salt = usize::try_from(pick).unwrap_or(0);
    let kind = ALL_KINDS[wild.wrapping_add(salt.wrapping_mul(37)) % ALL_KINDS.len()];
    kind.sample(wild.wrapping_add(salt).max(1))
}

fn clone_prepared(src: &Prepared) -> Prepared {
    Prepared {
        record_read_sites: src.record_read_sites,
        functions: src
            .functions
            .iter()
            .map(|f| CompiledFunction {
                params: f.params.clone(),
                slots: f.slots,
                instructions: f.instructions.clone(),
                spans: f.spans.clone(),
                reserve: f.reserve,
                block_len: f.block_len.clone(),
                debug: f.debug.clone(),
            })
            .collect(),
        ir_codes: src.ir_codes.clone(),
        code_indices: src.code_indices.clone(),
        globals: src.globals.clone(),
        held: src.held.clone(),
        global_names: src.global_names.clone(),
        entry: src.entry,
        root: src.root,
        tags: src.tags.clone(),
        dictionary_fields: src.dictionary_fields.clone(),
        dictionary_label_ids: src.dictionary_label_ids.clone(),
        loops: src.loops.clone(),
        operations: src.operations.clone(),
        #[cfg(not(target_arch = "wasm32"))]
        native_calls: src.native_calls.clone(),
        dict_pool: src.dict_pool.clone(),
        spec_origins: src.spec_origins.clone(),
        spec_recipes: src.spec_recipes.clone(),
        scalar_arms: src.scalar_arms.clone(),
        scalar_try_callees: src.scalar_try_callees.clone(),
        pure_unit_arms: src.pure_unit_arms.clone(),
        binary_closures: src.binary_closures.clone(),
        c_structs: src.c_structs.clone(),
        sole_tags: src.sole_tags.clone(),
        arena_plans: src.arena_plans.clone(),
        arena_report: src.arena_report,
        flat_tables: src.flat_tables.clone(),
    }
}
