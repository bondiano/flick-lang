//! Keep both ends opaque so release cannot fuse `Result.map` with its consumer.
use std::io;
use std::path::{Path, PathBuf};
use std::slice;
use std::time::Instant;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{self, CellLayout, Operation};
use flick_core::opt::perceus::{self, AggregatePolicy};
use flick_core::project;
use flick_core::repl::memory_lower::lower_compilation_for_vm_run;
use flick_core::source::SourceMap;
use flick_vm::engine::opcode::Instr;

use super::{
    FUEL, Heap, HostMode, Name, Prepared, Program, ProgramOutcome, RunOut, Value, engine, ints,
    run_ref, run_t1, verify_bytecode,
};

const SOURCE: &str = r"
module Escape exposing (numbers, booleans)

import Result

@inline never
choose : Int -> Int -> Result Int Int
let choose errors i = if i % 2 < errors then Err 66 else Ok 63

@inline never
consume : Result Int Int -> Int
let consume res =
  match res with
  | Ok x -> x
  | Err e -> e

@inline never
consume_bool : Result Int Bool -> Int
let consume_bool res =
  match res with
  | Ok x -> if x then 64 else 0
  | Err e -> e

numbers : Int -> Int ->{} Int
let numbers errors reps =
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < 256 do
      let mapped = Result.map (+ 1) (choose errors i)
      total = total + consume mapped
      i = i + 1
    r = r + 1
  total

booleans : Int -> Int ->{} Int
let booleans errors reps =
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < 256 do
      let mapped = Result.map (== 63) (choose errors i)
      total = total + consume_bool mapped
      i = i + 1
    r = r + 1
  total
";

struct Host<'a>(&'a str);

impl project::Host for Host<'_> {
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

fn compile(src: &str) -> project::Compilation {
    let mut sources = SourceMap::default();
    let (diags, comp) =
        project::compile(&Host(src), &mut sources, None, &[PathBuf::from("/Main.fl")]);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "{diags:?}"
    );
    comp
}

fn release(src: &str, entries: &[Name]) -> Program {
    lower_compilation_for_vm_run(&compile(src), entries, true, false)
        .expect("lower in release mode")
        .program
}

const CASES: [(i32, i32); 3] = [(0, 655_360), (1, 665_600), (2, 675_840)];

fn entries() -> [Name; 2] {
    ["numbers", "booleans"].map(|name| Name::new("Escape", name))
}

fn err_sites(prep: &Prepared) -> usize {
    prep.functions
        .iter()
        .flat_map(|f| &f.instructions)
        .filter(|op| {
            matches!(op, Instr::Construct { tag, .. } | Instr::Reuse { tag, .. }
                if prep.tags[*tag] == "Prelude.Result.Err")
        })
        .count()
}

#[test]
fn escaped_result_is_forwarded_on_err() {
    let roots = entries();
    let program = release(SOURCE, &roots);
    for name in &roots {
        let prep = engine::prepare(&program, name).expect("prepare");
        verify_bytecode(&prep).expect("verify prepared bytecode");
        for (errors, sum) in CASES {
            let expected = RunOut::Val((sum / 40).to_string());
            assert_eq!(run_ref(&program, name, ints(errors, 1), FUEL), expected);
            let (out, _, allocs, _) = run_t1(&prep, ints(errors, 1), FUEL);
            assert_eq!(out, expected);
            if errors == 2 {
                let setup = run_t1(&prep, ints(errors, 0), FUEL).2;
                // The only Err comes from choose. Allow one constant and the
                // mutable loop index, but no per-element reconstruction.
                assert_eq!(err_sites(&prep), 1);
                assert!(
                    allocs - setup <= 2,
                    "{name:?}: {} allocations",
                    allocs - setup
                );
            }
        }
    }
}

fn elapsed_ns(prep: &Prepared, errors: i32, sum: i32) -> u128 {
    let mut heap = Heap::new();
    let args = ints(errors, 40);
    let start = Instant::now();
    let report =
        engine::execute_prepared_outcome(&mut heap, prep, args, FUEL, HostMode::Deterministic);
    let elapsed = start.elapsed().as_nanos();
    assert!(matches!(&report.outcome, ProgramOutcome::Returned(Value::Int(n)) if *n == sum));
    report.outcome.release(&mut heap).expect("release outcome");
    heap.finish().expect("zero leaks");
    elapsed
}

#[test]
#[ignore = "release VM measurements for escaping Result.map"]
fn measure_escaped_result_map() {
    let roots = entries();
    let program = release(SOURCE, &roots);
    for name in &roots {
        let prep = engine::prepare(&program, name).expect("prepare");
        verify_bytecode(&prep).expect("verify prepared bytecode");
        eprintln!("{} Err construction sites={}", name.name, err_sites(&prep));
        for (errors, sum) in CASES {
            let (_, d0, a0, f0) = run_t1(&prep, ints(errors, 0), FUEL);
            let (out, d, a, f) = run_t1(&prep, ints(errors, 40), FUEL);
            assert_eq!(out, RunOut::Val(sum.to_string()));
            for _ in 0..5 {
                elapsed_ns(&prep, errors, sum);
            }
            let mut times = [0; 21];
            for time in &mut times {
                *time = elapsed_ns(&prep, errors, sum);
            }
            times.sort_unstable();
            eprintln!(
                "{} err={}% sum={sum} allocs={} dispatches={} frames={} median_ns={}",
                name.name,
                errors * 50,
                a - a0,
                d - d0,
                f - f0,
                times[10]
            );
        }
    }
}

#[test]
fn only_the_same_tag_and_fields_in_order_can_move() {
    let source = r"module Shapes exposing (keep, swap, duplicate, retag, transform, guarded, disabled)

type Reply = Pair Int Int | Other Int Int

keep : Reply -> Reply
let keep r =
  match r with
  | Pair a b -> Pair a b
  | Other _ _ -> r

swap : Reply -> Reply
let swap r =
  match r with
  | Pair a b -> Pair b a
  | Other _ _ -> r

duplicate : Reply -> Reply
let duplicate r =
  match r with
  | Pair a _b -> Pair a a
  | Other _ _ -> r

retag : Reply -> Reply
let retag r =
  match r with
  | Pair a b -> Other a b
  | Other _ _ -> r

transform : Reply -> Reply
let transform r =
  match r with
  | Pair a b -> Pair (a + 1) b
  | Other _ _ -> r

guarded : Reply -> Reply
let guarded r =
  match r with
  | Pair a b when a < b -> Pair a b
  | Pair _ _ -> r
  | Other _ _ -> r

@optimize(none)
disabled : Reply -> Reply
let disabled r =
  match r with
  | Pair a b -> Pair a b
  | Other _ _ -> r
";

    let comp = compile(source);
    let module = &*comp
        .modules
        .iter()
        .find(|m| m.ir.name == "Shapes")
        .expect("checked Shapes module")
        .ir;
    let rebuilds = |name, policy| {
        let entry = Name::new("Shapes", name);
        let mut p = perceus::lower_with_aggregates([module], &entry, policy).expect("lower");
        memory::validate_program(&p).expect("validate memory IR");
        let mut constructs = 0;
        for function in p.functions.values_mut() {
            perceus::each_operation_mut(function, |op| {
                if matches!(op, Operation::Construct { .. } | Operation::Reuse { .. }) {
                    constructs += 1;
                }
            });
        }
        constructs
    };
    assert_eq!(rebuilds("keep", AggregatePolicy::default()), 0);
    for name in [
        "swap",
        "duplicate",
        "retag",
        "transform",
        "guarded",
        "disabled",
    ] {
        assert_eq!(rebuilds(name, AggregatePolicy::default()), 1, "{name}");
    }
    let mut packed = AggregatePolicy::default();
    packed.types.insert("Shapes.Reply".into());
    assert_eq!(rebuilds("keep", packed), 1);
    let mut custom = AggregatePolicy::default();
    custom.cell_layouts.insert(
        "Shapes.Reply.Pair".into(),
        CellLayout {
            capacity: 2,
            align: 8,
            ownership: "ii".into(),
        },
    );
    assert_eq!(rebuilds("keep", custom), 1);
}

#[test]
fn forwarded_heap_fields_survive_an_alias_and_a_change_of_type() {
    let source = r#"module Forward exposing (test)
import List

type Reply a = Value a | Pair String (List Int)

@inline never
keep : Reply Int -> Reply Bool
let keep r =
  match r with
  | Pair left right -> Pair left right
  | Value x -> Value (x > 0)

@inline never
score : forall a. Reply a -> String
let score r =
  match r with
  | Pair a b -> a ++ show (List.length b)
  | Value _ -> "ok"

test : Unit -> String
let test () =
  let original = Pair ("hi" ++ show 7) [1, 2, 3]
  let mapped = keep original
  score mapped ++ score original
"#;
    let entry = Name::new("Forward", "test");
    let program = release(source, slice::from_ref(&entry));
    super::assert_all_tiers(
        &program,
        &entry,
        &RunOut::Val("\"hi73hi73\"".to_owned()),
        "shared fields",
    );
}
