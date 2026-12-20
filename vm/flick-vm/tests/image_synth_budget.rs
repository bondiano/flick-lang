//! Regression tests for #2251: `engine::prepare` and `verify_image` share one
//! authoritative upper bound on preparation-synthesized functions across all
//! optimization passes (`opt_closure_spec`, `opt_direct_call`,
//! `populate_binary_closures`, `opt_scalarize_call`/`ret`, and `opt_dict_spec`).

use std::collections::BTreeMap;

use flick_core::ir::memory::{
    Block, CodeId, Exit, Function, Global, Instruction, Intrinsic, Name, Operation, Program,
    ValueRep,
};
use flick_core::ir::{BinOp, Lit};
use flick_core::numeric::{Arith, Num};
use flick_vm::engine::{self, MAX_SPEC_FUNCTIONS, MAX_SYNTH_FUNCTIONS};
use flick_vm::image::{build_static_image, execute_image_main_engine_with_sink};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::{verify_bytecode, verify_image, verify_image_bytes};
use flick_vm::stdlib::ConsoleSink;

#[derive(Debug, Default)]
struct NullSink;

impl ConsoleSink for NullSink {
    fn write_stdout(&mut self, _text: &str) {}
    fn write_stderr(&mut self, _text: &str) {}
}

fn let_op(binding: u32, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

fn int_add(left: u32, right: u32) -> Operation {
    Operation::Binary {
        op: BinOp::Arith(Arith::Add, Num::Int),
        left,
        right,
    }
}

fn fn_def(params: Vec<u32>, instructions: Vec<Instruction>, ret: u32) -> Function {
    Function {
        params,
        body: Block {
            instructions,
            exit: Exit::Return(ret),
        },
    }
}

fn add_curried_globals(
    direct_count: i32,
    functions: &mut BTreeMap<CodeId, Function>,
    globals: &mut Vec<Global>,
    next_code: &mut CodeId,
) -> Vec<Name> {
    let mut direct_names = Vec::new();
    for i in 0..direct_count {
        let leaf_code = *next_code;
        *next_code += 1;
        let outer_code = *next_code;
        *next_code += 1;
        let init_code = *next_code;
        *next_code += 1;

        // `leaf(self_clo, y) = (capture(self_clo, 0) + y) + i + 0...` with >14
        // instructions even after `AddImm` folding so `opt_direct_call` runs.
        let mut leaf_instrs = vec![
            let_op(
                2,
                Operation::Project {
                    object: 0,
                    field: 0,
                    rep: ValueRep::Cell,
                },
            ),
            Instruction::Drop(0),
            let_op(3, int_add(2, 1)),
            let_op(4, Operation::Literal(Lit::Int(i))),
            let_op(5, int_add(3, 4)),
        ];
        let mut cur = 5u32;
        for _ in 0..16 {
            let z = cur + 1;
            let next = cur + 2;
            leaf_instrs.push(let_op(z, Operation::Literal(Lit::Int(0))));
            leaf_instrs.push(let_op(next, int_add(cur, z)));
            cur = next;
        }
        functions.insert(leaf_code, fn_def(vec![0, 1], leaf_instrs, cur));
        functions.insert(
            outer_code,
            fn_def(
                vec![0, 1],
                vec![
                    Instruction::Drop(0),
                    let_op(
                        2,
                        Operation::Closure {
                            code: leaf_code,
                            captures: vec![1],
                        },
                    ),
                ],
                2,
            ),
        );
        functions.insert(
            init_code,
            fn_def(
                vec![],
                vec![let_op(
                    0,
                    Operation::Closure {
                        code: outer_code,
                        captures: vec![],
                    },
                )],
                0,
            ),
        );
        let name = Name::new("Synth", &format!("add_{i}"));
        globals.push(Global {
            name: name.clone(),
            initializer: init_code,
        });
        direct_names.push(name);
    }
    direct_names
}

fn add_spec_body(functions: &mut BTreeMap<CodeId, Function>, next_code: &mut CodeId) -> CodeId {
    let spec_body_code = *next_code;
    *next_code += 1;
    functions.insert(
        spec_body_code,
        fn_def(
            vec![0, 1],
            vec![
                let_op(
                    2,
                    Operation::Project {
                        object: 0,
                        field: 0,
                        rep: ValueRep::Cell,
                    },
                ),
                Instruction::Drop(0),
                let_op(3, int_add(2, 1)),
            ],
            3,
        ),
    );
    spec_body_code
}

/// Builds a valid `memory::Program` whose `opt_direct_call` (curried 2-arg
/// globals) and `opt_closure_spec` (closures capturing distinct literals)
/// together synthesize `direct_count + spec_count` functions (> 256).
fn combined_synth_program(direct_count: i32, spec_count: i32) -> (Program, Name, i32) {
    let mut functions = BTreeMap::new();
    let mut globals = Vec::new();
    let mut next_code: CodeId = 0;

    let direct_names =
        add_curried_globals(direct_count, &mut functions, &mut globals, &mut next_code);
    let spec_body_code = add_spec_body(&mut functions, &mut next_code);

    let main_code = next_code;
    let mut instrs = vec![let_op(0, Operation::Literal(Lit::Int(0)))];
    let mut reg: u32 = 1;
    let mut acc: u32 = 0;
    let mut expected: i32 = 0;

    for (i, gname) in (0..direct_count).zip(&direct_names) {
        let (f_reg, x_reg, p_reg, y_reg, r_reg, next_acc) =
            (reg, reg + 1, reg + 2, reg + 3, reg + 4, reg + 5);
        reg += 6;
        instrs.push(let_op(f_reg, Operation::Global(gname.clone())));
        instrs.push(let_op(x_reg, Operation::Literal(Lit::Int(1))));
        instrs.push(let_op(
            p_reg,
            Operation::Apply {
                function: f_reg,
                argument: x_reg,
            },
        ));
        instrs.push(let_op(y_reg, Operation::Literal(Lit::Int(2))));
        instrs.push(let_op(
            r_reg,
            Operation::Apply {
                function: p_reg,
                argument: y_reg,
            },
        ));
        instrs.push(let_op(next_acc, int_add(acc, r_reg)));
        acc = next_acc;
        expected += 1 + 2 + i;
    }

    for i in 0..spec_count {
        let (cap_reg, clo_reg, arg_reg, r_reg, next_acc) =
            (reg, reg + 1, reg + 2, reg + 3, reg + 4);
        reg += 5;
        instrs.push(let_op(cap_reg, Operation::Literal(Lit::Int(i + 1))));
        instrs.push(let_op(
            clo_reg,
            Operation::Closure {
                code: spec_body_code,
                captures: vec![cap_reg],
            },
        ));
        instrs.push(let_op(arg_reg, Operation::Literal(Lit::Int(10))));
        instrs.push(let_op(
            r_reg,
            Operation::Apply {
                function: clo_reg,
                argument: arg_reg,
            },
        ));
        instrs.push(let_op(next_acc, int_add(acc, r_reg)));
        acc = next_acc;
        expected += (i + 1) + 10;
    }

    functions.insert(main_code, fn_def(vec![], instrs, acc));
    let entry = Name::new("Synth", "main");
    globals.push(Global {
        name: entry.clone(),
        initializer: main_code,
    });

    (
        Program {
            functions,
            globals,
            op_spans: BTreeMap::new(),
            ..Default::default()
        },
        entry,
        expected,
    )
}

#[test]
fn image_with_over_256_combined_synthesized_functions_verifies_and_runs() {
    let (program, entry, expected) = combined_synth_program(200, 100);
    let base_fns = program.functions.len();
    let prepared = engine::prepare(&program, &entry).expect("prepare succeeds");
    let stats = prepared.stats();
    assert!(
        stats.spec_functions > MAX_SPEC_FUNCTIONS,
        "test must exceed legacy MAX_SPEC_FUNCTIONS ({MAX_SPEC_FUNCTIONS}), got {}",
        stats.spec_functions
    );
    assert!(
        stats.functions > base_fns + MAX_SPEC_FUNCTIONS,
        "prepared function count {} must exceed base ({base_fns}) + {MAX_SPEC_FUNCTIONS}",
        stats.functions
    );
    verify_bytecode(&prepared).expect("verify_bytecode accepts prepared program");

    let image = build_static_image(program, Vec::new(), Some(entry.clone()), None)
        .expect("build_static_image succeeds");
    verify_image(&image).expect("verify_image accepts >256 combined synthesized functions");

    let bytes = image.encode().expect("encode image");
    let decoded = verify_image_bytes(&bytes).expect("verify_image_bytes accepts encoded image");

    let mut heap = Heap::new();
    let mut sink = NullSink;
    let report = execute_image_main_engine_with_sink(
        &mut heap,
        &decoded,
        &entry,
        u64::MAX,
        HostMode::Deterministic,
        Vec::new(),
        &mut sink,
    )
    .expect("execute decoded image on Engine");
    match report.outcome {
        ProgramOutcome::Returned(val) => {
            assert_eq!(val, Value::Int(expected));
            heap.drop_value(val).expect("drop result");
        }
        other => panic!("expected Int({expected}), got {other:?}"),
    }
    heap.finish().expect("zero leaks");
}

#[test]
fn binary_closure_and_direct_call_synthesis_stay_within_shared_budget() {
    let (mut program, entry, _) = combined_synth_program(300, 0);
    let sort_code = program.functions.keys().next_back().copied().unwrap_or(0) + 1;
    let cmp_name = Name::new("Synth", "add_0");
    program.functions.insert(
        sort_code,
        fn_def(
            vec![],
            vec![
                let_op(0, Operation::Global(cmp_name)),
                let_op(1, Operation::Literal(Lit::Int(0))),
                let_op(2, Operation::Literal(Lit::Int(0))),
                let_op(
                    3,
                    Operation::Intrinsic {
                        kind: Intrinsic::ListRange,
                        args: vec![1, 2],
                    },
                ),
                let_op(
                    4,
                    Operation::Intrinsic {
                        kind: Intrinsic::ListSortBy,
                        args: vec![0, 3],
                    },
                ),
            ],
            4,
        ),
    );
    program.globals.push(Global {
        name: Name::new("Synth", "sort_unused"),
        initializer: sort_code,
    });

    let prepared = engine::prepare(&program, &entry).expect("prepare succeeds");
    assert!(
        prepared.stats().spec_functions <= MAX_SYNTH_FUNCTIONS,
        "synthesized count {} exceeded MAX_SYNTH_FUNCTIONS ({MAX_SYNTH_FUNCTIONS})",
        prepared.stats().spec_functions
    );
    verify_bytecode(&prepared).expect("verify_bytecode accepts capped synthesis");

    let image = build_static_image(program, Vec::new(), Some(entry), None)
        .expect("build_static_image succeeds");
    verify_image(&image).expect("verify_image accepts capped synthesis");
}

#[test]
fn verify_bytecode_rejects_spec_origins_above_shared_budget() {
    let (program, entry, _) = combined_synth_program(2, 1);
    let mut prepared = engine::prepare(&program, &entry).expect("prepare succeeds");
    let template = prepared.functions[0].clone();
    while prepared.spec_origins.len() <= MAX_SYNTH_FUNCTIONS {
        let idx = prepared.functions.len();
        prepared.functions.push(template.clone());
        let synth_id = 0xE000_0000 + CodeId::try_from(idx).expect("fits CodeId");
        prepared.ir_codes.push(synth_id);
        prepared.spec_origins.insert(idx, 0);
    }

    let err = verify_bytecode(&prepared)
        .expect_err("verify_bytecode must reject spec_origins above MAX_SYNTH_FUNCTIONS");
    assert!(
        err.to_string().contains("MAX_SYNTH_FUNCTIONS"),
        "expected MAX_SYNTH_FUNCTIONS error, got: {err}"
    );
}
