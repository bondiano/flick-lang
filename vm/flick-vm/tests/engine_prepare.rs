//! Preparation, unsupported-operation span, intra-block fusion, tail-call
//! frame reuse, and zero-leak integration tests for `flick_vm::engine`.

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{
    Block, Exit, ForeignCallSpec, Function, Global, Instruction, MemorySpan, Name, Operation,
    Program, ValueRep, WireHint,
};
use flick_core::ir::{Adapter, ForeignMode, Lit, Pat};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::{self, PrepareError};
use flick_vm::reference::{self, Error, Heap, HostMode, ProgramOutcome, Value};

fn main_name() -> Name {
    Name::new("Test", "main")
}

fn let_op(binding: u32, value: Operation) -> Instruction {
    Instruction::Let { binding, value }
}

fn single_op_program(ops: Vec<Instruction>, ret: u32) -> Program {
    let raw = Function {
        params: vec![],
        body: Block {
            instructions: ops,
            exit: Exit::Return(ret),
        },
    };
    Program {
        functions: BTreeMap::from([(0, perceus::insert(&raw).expect("valid ownership"))]),
        globals: vec![Global {
            name: main_name(),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    }
}

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/Main.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

fn lower_source(src: &str, entry: &Name) -> (Program, SourceMap) {
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(src),
        &mut sources,
        None,
        &[PathBuf::from("/Main.fl")],
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let modules: Vec<_> = comp
        .modules
        .iter()
        .map(|m| (*m.ir).clone())
        .chain(build::builtin_modules().iter().cloned())
        .collect();
    let decls: Vec<_> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .chain(build::builtin_declarations().iter().map(AsRef::as_ref))
        .collect();
    let program = perceus::lower_roots_with_declarations(modules.iter(), decls, &[entry])
        .expect("perceus lower");
    (program, sources)
}

fn dummy_foreign_call(name: &str) -> Operation {
    Operation::ForeignCall {
        spec: Box::new(ForeignCallSpec {
            module: "Test".to_owned(),
            source_dir: None,
            from: Some("node:fs".to_owned()),
            name: name.to_owned(),
            mode: ForeignMode::Pure,
            dicts: 0,
            arity: 0,
            taken: 0,
            runtime: false,
            has_catch: false,
            adapter: Adapter::default(),
            arg_hints: Vec::new(),
            result_hint: WireHint::Any,
            remaining_stages: Vec::new(),
            native_abi: None,
            decl_span: None,
        }),
        args: Vec::new(),
    }
}

#[test]
fn unsupported_reachable_operations_report_name_and_source_span() {
    let source = "\
module App.Main exposing (main)

main : Unit ->{} Int
let main () =
  await (task { 42 })
";
    let entry = Name::new("App.Main", "main");
    let (program, _sources) = lower_source(source, &entry);
    let mut heap = Heap::new();
    let exec = engine::execute_main_program(&mut heap, &program, &entry, 10_000)
        .expect("engine prepares task/await")
        .expect("task/await executes");
    assert_eq!(exec.value, Value::Int(42));
    heap.drop_value(exec.value).expect("drop");
    heap.finish().expect("zero leaks");

    let mut foreign_prog =
        single_op_program(vec![let_op(0, dummy_foreign_call("readFileSync"))], 0);
    foreign_prog.op_spans.insert(
        (0, 0),
        MemorySpan {
            file: 3,
            start: 10,
            end: 24,
        },
    );
    let err = engine::prepare(&foreign_prog, &main_name())
        .expect_err("ForeignCall must fail engine prepare");
    let PrepareError::Unsupported {
        operation,
        span: Some(MemorySpan { file, start, end }),
        ..
    } = err
    else {
        panic!("expected Unsupported with source span, got {err:?}");
    };
    assert_eq!(operation, "ForeignCall(readFileSync)");
    assert_eq!((file, start, end), (3, 10, 24));
}

#[test]
fn unreachable_unsupported_global_does_not_block_pure_entry() {
    let mut program = single_op_program(vec![let_op(0, Operation::Literal(Lit::Int(7)))], 0);
    let bad = perceus::insert(&Function {
        params: vec![],
        body: Block {
            instructions: vec![let_op(0, dummy_foreign_call("nativeHook"))],
            exit: Exit::Return(0),
        },
    })
    .expect("valid bad fn");
    program.functions.insert(1, bad);
    program.globals.push(Global {
        name: Name::new("Test", "unused_foreign"),
        initializer: 1,
    });

    assert!(engine::prepare(&program, &main_name()).is_ok());
    let err = engine::prepare(&program, &Name::new("Test", "unused_foreign"))
        .expect_err("reachable ForeignCall must fail prepare");
    assert_eq!(err.operation(), Some("ForeignCall(nativeHook)"));
}

#[test]
fn fusion_tail_call_frame_reuse_and_out_of_fuel_zero_leaks() {
    let source = "\
module App.Main exposing (main)

sum_loop : Int -> Int
let sum_loop n =
  let mut acc = 0
  let mut i = 0
  while i < n do
    acc = acc + i
    i = i + 1
  acc

tail_sum : Int -> Int -> Int
let rec tail_sum n acc =
  if n == 0 then acc else tail_sum (n - 1) (acc + n)

is_zero : Int -> Bool
let is_zero x =
  match x with
  | 0 -> true
  | _ -> false

main : Unit -> Int
let main () =
  let a = sum_loop 100
  let b = tail_sum 20000 0
  let c = if is_zero 0 then 1 else 0
  a + b + c + 1
";
    let entry = Name::new("App.Main", "main");
    let (program, _) = lower_source(source, &entry);
    let prepared = engine::prepare(&program, &entry).expect("engine prepares");
    let stats = prepared.stats();
    assert!(
        stats.fused_compute > 0,
        "expected Compute fusion: {stats:?}"
    );
    assert!(
        stats.fused_compare_branch > 0,
        "expected CompareBranch fusion: {stats:?}"
    );
    assert!(
        stats.fused_update_cell >= 2,
        "expected UpdateCell fusion: {stats:?}"
    );
    assert!(
        stats.fused_match_flag > 0,
        "expected MatchFlag fusion: {stats:?}"
    );
    assert!(
        stats.fused_tail_calls > 0,
        "expected TailCall fusion: {stats:?}"
    );

    let mut heap = Heap::new();
    let exec = engine::execute_main_program(&mut heap, &program, &entry, 2_000_000)
        .expect("prepare")
        .expect("execute");
    assert_eq!(exec.value, Value::Int(200_014_952));
    heap.drop_value(exec.value).expect("drop");
    heap.finish().expect("zero leaks");

    for fuel in [1, 5, 25, 100, 500] {
        let mut heap = Heap::new();
        let report =
            engine::execute_main_program_outcome(&mut heap, &program, &entry, fuel).expect("prep");
        assert!(matches!(
            report.outcome,
            ProgramOutcome::Fault(Error::OutOfFuel)
        ));
        report.outcome.release(&mut heap).expect("release");
        heap.finish().expect("zero leaks on OutOfFuel");
    }
}

#[test]
fn flag_only_match_allocates_zero_heap_cells() {
    let func = perceus::insert(&Function {
        params: vec![0],
        body: Block {
            instructions: vec![
                let_op(
                    1,
                    Operation::Match {
                        object: 0,
                        pattern: Box::new(Pat::Lit(Lit::Int(42))),
                        rep: ValueRep::Cell,
                    },
                ),
                let_op(
                    2,
                    Operation::Project {
                        object: 1,
                        field: 0,
                        rep: ValueRep::Cell,
                    },
                ),
            ],
            exit: Exit::Return(2),
        },
    })
    .expect("valid");
    let program = Program {
        functions: BTreeMap::from([
            (
                0,
                perceus::insert(&Function {
                    params: vec![],
                    body: Block {
                        instructions: vec![
                            let_op(0, Operation::Literal(Lit::Int(42))),
                            let_op(
                                1,
                                Operation::Call {
                                    code: 1,
                                    args: vec![0],
                                },
                            ),
                        ],
                        exit: Exit::Return(1),
                    },
                })
                .expect("valid entry"),
            ),
            (1, func),
        ]),
        globals: vec![Global {
            name: main_name(),
            initializer: 0,
        }],
        op_spans: BTreeMap::new(),
        ..Default::default()
    };
    let prepared = engine::prepare(&program, &main_name()).expect("prepares");
    assert!(prepared.stats().fused_match_flag > 0);
    let mut heap = Heap::new();
    let exec = engine::execute_program(&mut heap, &program, &main_name(), vec![], 1000)
        .expect("prep")
        .expect("exec");
    assert_eq!(exec.value, Value::Bool(true));
    assert_eq!(heap.stats().allocations, 0);
    heap.drop_value(exec.value).expect("drop");
    heap.finish().expect("zero leaks");
}

#[cfg(all(feature = "native-host", not(target_arch = "wasm32")))]
#[test]
fn engine_executes_host_service_stderr_and_args_with_zero_leaks() {
    use flick_core::ir::memory::{HostPrimitive, HostServiceIntrinsic, Intrinsic};

    let manifest_dir = env!("CARGO_MANIFEST_DIR").to_owned();
    let program = single_op_program(
        vec![
            let_op(0, Operation::Literal(Lit::String("t1-err".to_owned()))),
            let_op(
                1,
                Operation::Intrinsic {
                    kind: Intrinsic::Host(HostPrimitive::StderrLine),
                    args: vec![0],
                },
            ),
            let_op(2, Operation::Literal(Lit::Unit)),
            let_op(
                3,
                Operation::Intrinsic {
                    kind: Intrinsic::Host(HostPrimitive::Args),
                    args: vec![2],
                },
            ),
            let_op(
                4,
                Operation::Project {
                    object: 3,
                    field: 0,
                    rep: ValueRep::Cell,
                },
            ),
            let_op(
                5,
                Operation::Intrinsic {
                    kind: Intrinsic::PrintLine,
                    args: vec![4],
                },
            ),
            let_op(6, Operation::Literal(Lit::String(manifest_dir))),
            let_op(
                7,
                Operation::Intrinsic {
                    kind: Intrinsic::HostService(HostServiceIntrinsic::FsExists),
                    args: vec![6],
                },
            ),
            let_op(
                8,
                Operation::Project {
                    object: 7,
                    field: 0,
                    rep: ValueRep::Cell,
                },
            ),
            let_op(
                9,
                Operation::Intrinsic {
                    kind: Intrinsic::Show,
                    args: vec![8],
                },
            ),
            let_op(
                10,
                Operation::Intrinsic {
                    kind: Intrinsic::PrintLine,
                    args: vec![9],
                },
            ),
        ],
        10,
    );
    let args = vec!["alpha".to_owned(), "beta".to_owned()];

    let mut heap0 = Heap::new();
    let r0 = reference::execute_main_program_outcome_with_args(
        &mut heap0,
        &program,
        &main_name(),
        10_000,
        HostMode::LiveOs,
        args.clone(),
    );
    let mut heap1 = Heap::new();
    let r1 = engine::execute_main_program_outcome_with_args(
        &mut heap1,
        &program,
        &main_name(),
        10_000,
        HostMode::LiveOs,
        args,
    )
    .expect("engine prepares host services");

    assert_eq!(r0.stdout, r1.stdout);
    assert_eq!(r0.stderr, r1.stderr);
    assert_eq!(r1.stderr, "t1-err\n");
    assert_eq!(r1.stdout, "alpha\ntrue\n");
    assert!(matches!(r0.outcome, ProgramOutcome::Returned(Value::Unit)));
    assert!(matches!(r1.outcome, ProgramOutcome::Returned(Value::Unit)));
    r0.outcome.release(&mut heap0).expect("release reference");
    heap0.finish().expect("zero leaks reference");
    r1.outcome.release(&mut heap1).expect("release engine");
    heap1.finish().expect("zero leaks engine");
}

#[test]
fn record_slot_reads_guard_physical_order_and_count_named_fallbacks() {
    use flick_core::repl::{PrintLimits, TypePrintContext};
    use flick_vm::image::{VmImage, build_static_image};
    use flick_vm::session::VmSession;

    // The same source layout has x at canonical index 1. A host can supply the
    // other physical order. Both records own a String child distinct from a.
    let ordered = [("a", 0), ("x", 1)];
    let reversed = [("x", 1), ("a", 0)];
    for (fields, slot, slot_reads, fallbacks, name_reads) in [
        (ordered, None, 0, 0, 4),
        (ordered, Some(1), 4, 0, 0),
        (reversed, Some(1), 4, 4, 4),
        (ordered, Some(usize::MAX), 4, 4, 4),
    ] {
        let mut ops = vec![
            let_op(0, Operation::Literal(Lit::Int(80))),
            let_op(1, Operation::Literal(Lit::String("owned".into()))),
            let_op(
                2,
                Operation::Record {
                    fields: fields.map(|(name, value)| (name.into(), value)).into(),
                    rep: ValueRep::Cell,
                },
            ),
        ];
        for binding in 3..=6 {
            let read = match slot {
                Some(slot) => Operation::FieldSlot {
                    object: 2,
                    field: "x".into(),
                    slot,
                },
                None => Operation::Field {
                    object: 2,
                    field: "x".into(),
                },
            };
            ops.push(let_op(binding, read));
        }
        let entry = main_name();
        let image =
            build_static_image(single_op_program(ops, 6), vec![], Some(entry.clone()), None)
                .expect("build record image");
        let image = VmImage::decode(&image.encode().expect("encode")).expect("decode");
        let program = image.program();
        let prepared = engine::prepare(program, &entry).expect("prepare record program");
        let disasm = prepared.disassemble("Test", engine::DisasmScope::All);
        if let Some(slot) = slot {
            assert_eq!(disasm.matches("field_slot ").count(), 4, "{disasm}");
            assert!(disasm.contains(&format!(".x [{slot}]")), "{disasm}");
        }

        let mut session = VmSession::with_host_mode(HostMode::Deterministic);
        let report = session.measure_time(
            program,
            &entry,
            None,
            &TypePrintContext::default(),
            &PrintLimits::default(),
            None,
            false,
            None,
        );
        let metrics = report.metrics.expect("instrumented the Engine");
        assert_eq!(metrics.record_slot_reads, slot_reads);
        assert_eq!(metrics.record_slot_fallbacks, fallbacks);
        assert_eq!(metrics.record_name_reads, name_reads);

        let mut heap0 = Heap::new();
        let mut heap1 = Heap::new();
        let value0 = reference::execute_program(&mut heap0, program, &entry, vec![], 500)
            .expect("reference field read")
            .value;
        let value1 = engine::execute_program(&mut heap1, program, &entry, vec![], 500)
            .expect("prepare")
            .expect("bytecode field read")
            .value;
        for (mut heap, value) in [(heap0, value0), (heap1, value1)] {
            assert_eq!(heap.string(&value), Ok("owned"));
            assert_eq!(heap.reference_count(&value), Ok(1));
            heap.drop_value(value).expect("drop owned field");
            heap.finish().expect("all record tokens released");
        }
    }
}

#[test]
fn record_slot_misses_preserve_named_field_errors_and_nominal_tags() {
    let entry = main_name();
    let read = |receiver, label: &str| {
        single_op_program(
            vec![
                let_op(0, receiver),
                let_op(
                    1,
                    Operation::FieldSlot {
                        object: 0,
                        field: label.into(),
                        slot: 0,
                    },
                ),
            ],
            1,
        )
    };

    for (receiver, expected) in [
        (
            Operation::Record {
                fields: vec![],
                rep: ValueRep::Cell,
            },
            Error::MissingNamedField("x".into()),
        ),
        (Operation::Literal(Lit::Int(9)), Error::ExpectedRecord),
    ] {
        let program = read(receiver, "x");
        let mut heap = Heap::new();
        let report = engine::execute_program_outcome(&mut heap, &program, &entry, vec![], 100)
            .expect("prepare");
        assert!(
            matches!(&report.outcome, ProgramOutcome::Fault(error) if *error == expected),
            "expected {expected:?}, got {:?}",
            report.outcome
        );
        report.outcome.release(&mut heap).expect("release fault");
        heap.finish().expect("fault released its receiver");
    }

    let tagged = read(
        Operation::Construct {
            tag: "Test.Tag".into(),
            fields: vec![],
            rep: ValueRep::Cell,
            layout: None,
        },
        "_tag",
    );
    let mut heap = Heap::new();
    let result = engine::execute_program(&mut heap, &tagged, &entry, vec![], 100)
        .expect("prepare")
        .expect("constructor metadata")
        .value;
    assert_eq!(heap.string(&result), Ok("Test.Tag"));
    heap.drop_value(result).expect("drop tag");
    heap.finish().expect("constructor and tag released");
}

#[cfg(feature = "record-shapes")]
#[path = "engine_prepare/record_shapes.rs"]
mod record_shapes;
