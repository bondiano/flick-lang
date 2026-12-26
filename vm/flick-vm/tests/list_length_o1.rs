//! Regression tests verifying O(1) time and zero per-call allocations for
//! `List.length` (`Intrinsic::List(ListIntrinsic::Length)`) across Reference,
//! Engine (`--native off`), and Engine with native regions (`--native on`),
//! including `Data::ListSlice` views and readonly-array `$tuple` inputs (#1841).

#![cfg(not(target_arch = "wasm32"))]

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::Lit;
use flick_core::ir::memory::{
    Block, Exit, Function, Global, Instruction, Intrinsic, ListIntrinsic, Name, Operation, Program,
};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::native;
use flick_vm::engine::{self, RunStats};
use flick_vm::reference::{
    Error, Heap, HostMode, ProgramOutcome, Value, execute_program_outcome,
    execute_rooted_main_program_outcome,
};
use flick_vm::sandbox::SandboxConfig;
use flick_vm::stdlib::ConsoleSink;

struct MemHost<'a>(&'a str);

impl project::Host for MemHost<'_> {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/ListLengthBench.fl") {
            Ok(self.0.as_bytes().to_vec())
        } else {
            Err(io::ErrorKind::NotFound.into())
        }
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

#[derive(Debug, Default)]
struct CaptureSink {
    stdout: String,
    stderr: String,
}

impl ConsoleSink for CaptureSink {
    fn write_stdout(&mut self, text: &str) {
        self.stdout.push_str(text);
    }

    fn write_stderr(&mut self, text: &str) {
        self.stderr.push_str(text);
    }
}

fn lower_program(source: &str, module_name: &str, entry_name: &str) -> (Program, Name, Name) {
    let entry = Name::new(module_name, entry_name);
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(
        &MemHost(source),
        &mut sources,
        None,
        &[PathBuf::from("/ListLengthBench.fl")],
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
    let root = Name::new("Host", "live");
    let program = perceus::lower_roots_with_declarations(modules.iter(), decls, &[&entry, &root])
        .expect("lower ListLengthBench");
    (program, entry, root)
}

fn run_reference(
    program: &Program,
    entry: &Name,
    root: &Name,
    fuel: u64,
    expected_stdout: &str,
) -> usize {
    let mut heap = Heap::new();
    let report = execute_rooted_main_program_outcome(&mut heap, program, entry, root, fuel);
    assert!(
        matches!(report.outcome, ProgramOutcome::Returned(_)),
        "reference unexpected outcome: {:?}",
        report.outcome
    );
    assert_eq!(report.stdout, expected_stdout);
    report.outcome.release(&mut heap).expect("release outcome");
    let stats = heap.finish().expect("reference zero heap leaks");
    assert_eq!(stats.allocations, stats.frees);
    stats.allocations
}

fn run_engine_measured(
    program: &Program,
    entry: &Name,
    root: &Name,
    use_native: bool,
    expected_stdout: &str,
) -> RunStats {
    let sandbox = SandboxConfig::unrestricted();
    let mut heap = Heap::new();
    let mut sink = CaptureSink::default();
    let (report, mut stats) = if use_native {
        native::execute_sandboxed_main_program_outcome_with_sink_measured(
            &mut heap,
            program,
            entry,
            Some(root),
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
            &sandbox,
        )
        .expect("native measured")
    } else {
        engine::execute_sandboxed_main_program_outcome_with_sink_measured(
            &mut heap,
            program,
            entry,
            Some(root),
            HostMode::Deterministic,
            Vec::new(),
            &mut sink,
            &sandbox,
        )
        .expect("engine measured")
    };
    assert!(
        matches!(report.outcome, ProgramOutcome::Returned(_)),
        "engine (native={use_native}) unexpected outcome: {:?}",
        report.outcome
    );
    report.outcome.release(&mut heap).expect("release outcome");
    heap.finish().expect("engine zero heap leaks");
    stats.refresh_heap(heap.stats());
    assert_eq!(sink.stdout, expected_stdout);
    assert!(sink.stderr.is_empty());
    assert_eq!(stats.allocations, stats.frees);
    stats
}

fn bench_source(n: usize, calls: usize) -> String {
    format!(
        r"
module ListLengthBench exposing (main)

import Host
import List
import Platform

bench : Int -> Int -> Int
let bench n calls =
  let xs = List.range 0 n
  let mut i = 0
  let mut total = 0
  while i < calls do
    total = total + List.length xs
    i = i + 1
  total

main : Unit ->{{Host.Console}} Unit
let main () = Platform.stdout_line (show (bench {n} {calls}))
"
    )
}

#[test]
fn list_length_is_constant_time_and_zero_alloc_across_reference_engine_and_native() {
    // Compare 1 call (which lazily initializes the `List.Core.length` global closure once)
    // against 101 calls (+100 calls) to measure the exact per-call allocation delta (0).
    let (prog_1k_1, e1, r1) = lower_program(&bench_source(1_000, 1), "ListLengthBench", "main");
    let (prog_1k_101, e2, r2) = lower_program(&bench_source(1_000, 101), "ListLengthBench", "main");
    let (prog_100k_1, e3, r3) = lower_program(&bench_source(100_000, 1), "ListLengthBench", "main");
    let (prog_100k_101, e4, r4) =
        lower_program(&bench_source(100_000, 101), "ListLengthBench", "main");

    // Reference: tight fuel cap (`n + 20_000`) proves 101 calls do not scale with `n`,
    // and allocation count is identical between 1 call and 101 calls (0 allocs/call).
    let ref_1k_1 = run_reference(&prog_1k_1, &e1, &r1, 21_000, "1000\n");
    let ref_1k_101 = run_reference(&prog_1k_101, &e2, &r2, 21_000, "101000\n");
    let ref_100k_1 = run_reference(&prog_100k_1, &e3, &r3, 120_000, "100000\n");
    let ref_100k_101 = run_reference(&prog_100k_101, &e4, &r4, 120_000, "10100000\n");
    assert_eq!(
        ref_1k_101 - ref_1k_1,
        0,
        "0 allocs per List.length call (n=1000, ref)"
    );
    assert_eq!(
        ref_100k_101 - ref_100k_1,
        0,
        "0 allocs per List.length call (n=100000, ref)"
    );
    assert_eq!(ref_1k_101, ref_100k_101);

    // Engine (`--native off`): < 10,000 instructions, constant across n=1,000 vs n=100,000,
    // and 0 heap allocations per call.
    let eng_1k_1 = run_engine_measured(&prog_1k_1, &e1, &r1, false, "1000\n");
    let eng_1k_101 = run_engine_measured(&prog_1k_101, &e2, &r2, false, "101000\n");
    let eng_100k_1 = run_engine_measured(&prog_100k_1, &e3, &r3, false, "100000\n");
    let eng_100k_101 = run_engine_measured(&prog_100k_101, &e4, &r4, false, "10100000\n");
    assert!(
        eng_100k_101.instructions_dispatched < 10_000,
        "expected < 10,000 instructions on Engine --native off, got {}",
        eng_100k_101.instructions_dispatched
    );
    assert_eq!(
        eng_100k_101.instructions_dispatched, eng_1k_101.instructions_dispatched,
        "instruction count must be independent of list length on Engine --native off"
    );
    assert_eq!(
        eng_1k_101.allocations - eng_1k_1.allocations,
        0,
        "0 allocs per List.length call (n=1000, engine)"
    );
    assert_eq!(
        eng_100k_101.allocations - eng_100k_1.allocations,
        0,
        "0 allocs per List.length call (n=100000, engine)"
    );

    // Engine (`--native on`): < 10,000 instructions, 0 bailouts, constant across n=1,000 vs n=60,000,
    // and 0 heap allocations per call. Native code reads lists inside the words of the heap.
    let nat_1k_1 = run_engine_measured(&prog_1k_1, &e1, &r1, true, "1000\n");
    let nat_1k_101 = run_engine_measured(&prog_1k_101, &e2, &r2, true, "101000\n");
    let [(prog_60k_1, e5, r5), (prog_60k_101, e6, r6)] = [1, 101]
        .map(|calls| lower_program(&bench_source(60_000, calls), "ListLengthBench", "main"));
    let nat_60k_1 = run_engine_measured(&prog_60k_1, &e5, &r5, true, "60000\n");
    let nat_60k_101 = run_engine_measured(&prog_60k_101, &e6, &r6, true, "6060000\n");
    assert!(
        nat_60k_101.instructions_dispatched < 10_000,
        "expected < 10,000 instructions on Engine --native on, got {}",
        nat_60k_101.instructions_dispatched
    );
    assert_eq!(
        nat_60k_101.instructions_dispatched, nat_1k_101.instructions_dispatched,
        "instruction count must be independent of list length on Engine --native on"
    );
    assert_eq!(nat_60k_101.region_bailouts, 0);
    assert_eq!(nat_60k_101.loop_bailouts, 0);
    assert_eq!(
        nat_1k_101.allocations - nat_1k_1.allocations,
        0,
        "0 allocs per List.length call (n=1000, native)"
    );
    assert_eq!(
        nat_60k_101.allocations - nat_60k_1.allocations,
        0,
        "0 allocs per List.length call (n=60000, native)"
    );
    if native::is_native_regions_enabled() {
        assert!(
            nat_60k_101.region_calls >= 1,
            "bench should execute inside a compiled native region"
        );
    }

    // A longer list is outside those words. The interpreter goes on with it at the same cost.
    let longer = run_engine_measured(&prog_100k_101, &e4, &r4, true, "10100000\n");
    assert!(longer.instructions_dispatched < 10_000, "{longer:?}");
}

#[test]
fn list_length_is_o1_on_list_slices_and_tuples_including_native_regions() {
    let source = r#"
module ListLengthBench exposing (main)

import Host
import List
import Platform

pair_length : (a, b) -> Int
foreign pure pair_length from "flick:rt" "listLength"

triple_length : (a, b, c) -> Int
foreign pure triple_length from "flick:rt" "listLength"

opaque type alias Pair = (Int, String)

nominal_length : Pair -> Int
foreign pure nominal_length from "flick:rt" "listLength"

measure : Int -> Int
let measure n =
  let base = List.range 0 n
  let sliced = List.take (n - 20) (List.drop 10 base)
  let tail_len =
    match sliced with
    | [_, ...rest] -> List.length rest
    | [] -> 0
  let p : Pair = (1, "ok")
  let mut i = 0
  let mut acc = 0
  while i < 100 do
    acc = acc + List.length sliced + pair_length (i, i + 1) + triple_length (1, 2, 3) + nominal_length p
    i = i + 1
  acc + tail_len

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (measure COUNT))
"#;
    // Native code reads lists inside the words of the heap, up to 65,533 items. The
    // interpreter goes on with a longer one at the same cost.
    for (n, is_in_words) in [(60_000, true), (100_000, false)] {
        let source = source.replace("COUNT", &n.to_string());
        let expected = format!("{}\n", 100 * (n - 20 + 2 + 3 + 2) + n - 21);
        let (program, entry, root) = lower_program(&source, "ListLengthBench", "main");

        run_reference(&program, &entry, &root, 200_000, &expected);
        let eng = run_engine_measured(&program, &entry, &root, false, &expected);
        let nat = run_engine_measured(&program, &entry, &root, true, &expected);

        assert!(
            eng.instructions_dispatched < 10_000,
            "slice/tuple Engine --native off instructions: {}",
            eng.instructions_dispatched
        );
        assert!(
            nat.instructions_dispatched < 10_000,
            "slice/tuple Engine --native on instructions: {}",
            nat.instructions_dispatched
        );
        if is_in_words {
            assert_eq!(
                nat.region_bailouts, 0,
                "tuples and slices must not bail out of native regions"
            );
            assert_eq!(nat.loop_bailouts, 0);
        }
        if native::is_native_regions_enabled() {
            assert!(
                nat.region_calls >= 1,
                "measure should run in a compiled native region"
            );
        }
    }
}

#[test]
fn list_length_intrinsic_rejects_non_list_non_tuple_values_without_leaks() {
    let entry = Name::new("ListLenCheck", "run");
    let make_fn = |params: Vec<u32>, op: Operation| {
        perceus::insert(&Function {
            params,
            body: Block {
                instructions: vec![Instruction::Let {
                    binding: 2,
                    value: op,
                }],
                exit: Exit::Return(2),
            },
        })
        .expect("ownership insertion")
    };
    let program = Program {
        globals: vec![Global {
            name: entry.clone(),
            initializer: 0,
        }],
        functions: [
            (
                0,
                make_fn(
                    vec![],
                    Operation::Closure {
                        code: 1,
                        captures: vec![],
                    },
                ),
            ),
            (
                1,
                make_fn(
                    vec![0, 1],
                    Operation::Intrinsic {
                        kind: Intrinsic::List(ListIntrinsic::Length),
                        args: vec![1],
                    },
                ),
            ),
        ]
        .into(),
        op_spans: BTreeMap::new(),
        ..Default::default()
    };

    for case in 0..4 {
        let mut heap = Heap::new();
        let arg = match case {
            0 => Value::Unit,
            1 => Value::Int(7),
            2 => heap
                .literal(&Lit::String("not-a-list".into()))
                .expect("str"),
            _ => {
                let child = heap.literal(&Lit::String("owned".into())).expect("child");
                heap.construct("App.Box", vec![child]).expect("nominal")
            }
        };
        let report = execute_program_outcome(&mut heap, &program, &entry, vec![arg], 10_000);
        let rejected = matches!(
            &report.outcome,
            ProgramOutcome::Fault(Error::PatternKind("list"))
        );
        report.outcome.release(&mut heap).expect("release");
        assert!(rejected, "case {case} must reject non-list/non-tuple");
        let stats = heap.finish().expect("zero heap leaks on rejection");
        assert_eq!(stats.allocations, stats.frees);
    }
}
