//! Effect handlers, one-shot continuations, and second-resume defect span tests
//! for `flick_vm::engine`.

use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{MemorySpan, Name, Program};
use flick_core::opt::perceus;
use flick_core::source::{FileId, SourceMap};
use flick_core::{build, project};
use flick_vm::engine;
use flick_vm::reference::{self, DefectCode, Error, Heap, ProgramOutcome, Reason};
use flick_vm::stdlib;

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

fn assert_source_returns_string_matching_reference(src: &str, expected: &str, fuel: u64) {
    let entry = Name::new("App.Main", "main");
    let (program, _) = lower_source(src, &entry);

    let mut heap0 = Heap::new();
    let r0 = reference::execute_main_program_outcome(&mut heap0, &program, &entry, fuel);
    let mut heap1 = Heap::new();
    let r1 = engine::execute_main_program_outcome(&mut heap1, &program, &entry, fuel)
        .expect("engine prepare");

    let ProgramOutcome::Returned(v0) = &r0.outcome else {
        panic!("reference expected Returned, got {:?}", r0.outcome);
    };
    let ProgramOutcome::Returned(v1) = &r1.outcome else {
        panic!("engine expected Returned, got {:?}", r1.outcome);
    };
    let s0 = stdlib::show_value(&heap0, v0).expect("show reference");
    let s1 = stdlib::show_value(&heap1, v1).expect("show engine");
    assert_eq!(s1, expected, "engine value mismatch");
    assert_eq!(s0, s1, "reference vs engine value mismatch");

    r0.outcome.release(&mut heap0).expect("release reference");
    heap0.finish().expect("zero leaks reference");
    r1.outcome.release(&mut heap1).expect("release engine");
    heap1.finish().expect("zero leaks engine");

    for prefix in [1, 5, 17, 45, 120, 350, 900] {
        let mut heap = Heap::new();
        let report = engine::execute_main_program_outcome(&mut heap, &program, &entry, prefix)
            .expect("prep");
        assert!(
            matches!(
                report.outcome,
                ProgramOutcome::Returned(_) | ProgramOutcome::Fault(Error::OutOfFuel)
            ),
            "unexpected prefix outcome at fuel {prefix}: {:?}",
            report.outcome
        );
        report.outcome.release(&mut heap).expect("release prefix");
        heap.finish().expect("zero leaks on prefix");
    }
}

#[test]
fn deep_tail_abort_control_and_partial_handlers_match_reference() {
    let source = "\
module App.Main exposing (main)

effect Ask =
  ask : Unit ->{} Int

effect Stop =
  abort stop : forall a. String ->{} a

effect Emit =
  control emit : Int ->{} Unit

effect Step =
  control step : Int ->{} Int

effect PairOps =
  left : Unit ->{} Int
  right : Unit ->{} Int

type error Boom = Boom String

deep_count : Int ->{Step} Int
let deep_count n =
  if n == 0 then 0 else deep_count (Step.step n)

run_tail : Unit ->{} Int
let run_tail () =
  try
    let x = Ask.ask ()
    let y =
      try Ask.ask () with
      | Ask.ask () -> 1
    x + y + Ask.ask ()
  with
  | Ask.ask () -> 10

run_abort : Unit ->{} String
let run_abort () =
  try
    let _ = Stop.stop \"halted\"
    \"unreachable\"
  with
  | Stop.stop msg -> \"aborted:\" ++ msg

run_control : Unit ->{} (List Int, String)
let run_control () =
  try
    Emit.emit 1
    Emit.emit 2
    Emit.emit 3
    \"done\"
  with
  | Emit.emit x ->
    let (xs, s) = resume ()
    ([x] ++ xs, s)
  | return s -> ([], s)

run_partial : Unit ->{} Int
let run_partial () =
  try
    try PairOps.left () + PairOps.right () with
    | PairOps.left () -> 4
  with
  | PairOps.left () -> 40
  | PairOps.right () -> 50

run_error : Unit ->{} String
let run_error () =
  try
    let _ = Fail.fail (Boom \"oops\")
    \"ok\"
  with
  | Boom s -> \"caught:\" ++ s

main : Unit ->{} String
let main () =
  let f =
    try deep_count 1500 with
    | Step.step n -> resume (n - 1)
  show (run_tail ())
    ++ \"|\"
    ++ run_abort ()
    ++ \"|\"
    ++ show (run_control ())
    ++ \"|\"
    ++ show (run_partial ())
    ++ \"|\"
    ++ run_error ()
    ++ \"|\"
    ++ show f
";
    let expected = "\"21|aborted:halted|([1, 2, 3], \\\"done\\\")|54|caught:oops|0\"";
    assert_source_returns_string_matching_reference(source, expected, 500_000);
}

#[test]
#[allow(clippy::too_many_lines)]
fn second_resume_reports_spec_defect_with_operation_span_and_zero_leaks() {
    let source = "\
module App.Main exposing (main)

effect Choice =
  control flip : Unit ->{} Int

main : Unit ->{} Int
let main () =
  try
    Choice.flip () + 10
  with
  | Choice.flip () ->
    let first = resume 1
    let second = resume 2
    first + second
";
    let entry = Name::new("App.Main", "main");
    let (program, sources) = lower_source(source, &entry);
    let mut heap = Heap::new();
    let report =
        engine::execute_main_program_outcome(&mut heap, &program, &entry, 100_000).expect("prep");

    let ProgramOutcome::Failed(cause) = &report.outcome else {
        panic!(
            "expected ProgramOutcome::Failed(ResumeTwice), got {:?}",
            report.outcome
        );
    };
    let reasons: Vec<_> = heap.cause_reasons(cause).expect("reasons").collect();
    assert_eq!(reasons.len(), 1, "expected single Die reason");
    let Reason::Die(val) = reasons[0] else {
        panic!("expected Reason::Die, got {:?}", reasons[0]);
    };
    let spec = heap.defect(val).expect("defect spec");
    assert_eq!(spec.code(), &DefectCode::ResumeTwice);
    let Some(MemorySpan { file, start, end }) = spec.span() else {
        panic!("expected source span on ResumeTwice defect");
    };
    let text = &sources.get(FileId::new(file)).text;
    let snippet = &text[start as usize..end as usize];
    assert!(
        snippet.contains("resume") && snippet.contains('2'),
        "expected span to point at second resume operation, got {snippet:?}"
    );

    report.outcome.release(&mut heap).expect("release");
    heap.finish().expect("zero leaks on ResumeTwice");

    let tail_source = "\
module App.Main exposing (main)

effect Choice =
  control flip : Unit ->{} Int

main : Unit ->{} Int
let main () =
  try
    Choice.flip () + 10
  with
  | Choice.flip () ->
    let _ = resume 1
    resume 99
";
    let (tail_program, tail_sources) = lower_source(tail_source, &entry);
    let mut heap = Heap::new();
    let tail_report =
        engine::execute_main_program_outcome(&mut heap, &tail_program, &entry, 100_000)
            .expect("prep");
    let ProgramOutcome::Failed(cause) = &tail_report.outcome else {
        panic!(
            "expected Failed(ResumeTwice), got {:?}",
            tail_report.outcome
        );
    };
    let reasons: Vec<_> = heap.cause_reasons(cause).expect("reasons").collect();
    let Reason::Die(val) = reasons[0] else {
        panic!("expected Die");
    };
    let spec = heap.defect(val).expect("defect spec");
    assert_eq!(spec.code(), &DefectCode::ResumeTwice);
    let Some(MemorySpan { file, start, end }) = spec.span() else {
        panic!("expected source span on tail ResumeTwice defect");
    };
    let snippet = &tail_sources.get(FileId::new(file)).text[start as usize..end as usize];
    assert!(
        snippet.contains("resume") && snippet.contains("99"),
        "expected span to point at tail second resume, got {snippet:?}"
    );
    tail_report.outcome.release(&mut heap).expect("release");
    heap.finish().expect("zero leaks on tail ResumeTwice");
}

#[test]
fn a_child_that_never_waits_is_interrupted_after_its_first_turn() {
    let src = "module App.Main exposing (main)

import Fiber

spin : Int ->{Async} Int
let spin n = spin (n + 1)

main : Unit ->{Async} String
let main () = scope s {
  let child = Fiber.spawn s (fun _ -> ()) (task { spin 0 })
  Fiber.interrupt child
  \"interrupted\"
}
";
    assert_source_returns_string_matching_reference(src, "\"interrupted\"", 1_000_000);
}

/// Both branches of an `if` number their locals from the same one, so what one
/// of them binds says nothing about the other.
/// The interruption waits for the acquisition, and then for the promise to
/// release: `acquire_release` and `bracket` release what they have acquired.
#[test]
fn a_resource_acquired_as_its_fiber_is_interrupted_is_released() {
    let src = "module App.Main exposing (main)

import Deferred
import Fiber
import Resource

type alias Flag = Deferred.Deferred none Unit

flag : Unit ->{State} Flag
let flag () = Deferred.make ()

set : Flag ->{State} Unit
let set one = ignore (Deferred.succeed () one)

/// Interrupts the child while it acquires, and says whether it then used and
/// released what it got.
told : Bool ->{State, Async} String
let told bracketed =
  let begun = flag ()
  let go = flag ()
  let used = flag ()
  let released = flag ()
  scope owner {
    let child =
      Fiber.spawn
        owner
        (fun _ -> ())
        (task {
          let acquire = task {
            set begun
            Deferred.await_ go
          }
          if bracketed then
            Resource.bracket acquire (fun _ -> set used) (fun _ -> set released)
          else
            Resource.acquire_release acquire (fun _ -> set released)
            set used
        })
    Deferred.await_ begun
    let _ = Fiber.spawn owner (fun _ -> ()) (task { set go })
    Fiber.interrupt child
  }
  show (Deferred.is_done used, Deferred.is_done released)

main : Unit ->{State, Async} String
let main () = told true ++ told false
";
    assert_source_returns_string_matching_reference(
        src,
        "\"(false, true)(false, true)\"",
        1_000_000,
    );
}

#[test]
fn the_operations_of_two_branches_have_their_own_arms() {
    let source = "\
module App.Main exposing (main)

service Left =
  left : Int ->{} Int

service Right =
  right : Int ->{} Int
  far : Int ->{} Int

effect Stop =
  abort stop : forall a. Int ->{} a

services : Int -> Int
let services n =
  try if n == 3 then Left.left n else Right.right n with
  | Left.left q -> q + 1000
  | Right.right q -> q + 10
  | Right.far q -> q

operations : Int -> Int
let operations n =
  try (if n == 3 then Right.far n else Right.right n) + 1 with
  | Right.far q -> q + 1000
  | Right.right q -> q + 10

ended : Int -> Int
let ended n =
  try (if n == 3 then Stop.stop n else Right.right n) + 1 with
  | Stop.stop q -> q + 1000
  | Right.right q -> q + 10
  | Right.far q -> q

given : (Int -> Int) -> Int -> Int
let given next n =
  try (if n == 3 then next n else Right.right n) + 1 with
  | Right.right q -> q + 10
  | Right.far q -> q

main : Unit -> String
let main () =
  let all = fun n -> \"\\{services n} \\{operations n} \\{ended n} \\{given (+ 1000) n}\"
  \"\\{all 3}, \\{all 4}\"
";
    let expected = "\"1003 1004 1003 1004, 14 15 15 15\"";
    assert_source_returns_string_matching_reference(source, expected, 100_000);
}

/// A closure that leaves the place that calls it may also run under the
/// handler of whoever got it.
#[test]
fn a_closure_that_is_passed_on_has_the_arms_of_who_runs_it() {
    let source = "\
module App.Main exposing (main)

service Port =
  pick : Int ->{} Int

run : Int -> (Int ->{Port} Int)^c ->{Port} Int
let rec run n f = if n == 0 then f 1 else run (n - 1) f

given : Int -> Int
let given n =
  try
    let f = fun x -> Port.pick (x + n) * 2 + 1
    let inner = try run n f with | Port.pick q -> q + 1000
    f 1 + inner
  with
  | Port.pick q -> q + 10

captured : Int -> Int
let captured n =
  try
    let f = fun x -> Port.pick (x + n) * 2 + 1
    let inner = try f 2 + f 3 with | Port.pick q -> q + 1000
    f 1 + inner
  with
  | Port.pick q -> q + 10

own : Int -> Int
let own n =
  try
    let rec go x =
      if x > 3 then Port.pick (x + n) + 1
      else go (x + 1) + (try go (x + 2) with | Port.pick q -> q + 1000)
    go 1
  with
  | Port.pick q -> q + 10

chosen : Int -> Int
let chosen n =
  try
    let f = fun x -> Port.pick (x + n) * 2 + 1
    let g = if n > 1 then f else (fun x -> Port.pick x + 5)
    f 1 + (try g 1 with | Port.pick q -> q + 1000)
  with
  | Port.pick q -> q + 10

main : Unit -> String
let main () = \"\\{given 1} \\{captured 1} \\{own 1} \\{chosen 1} \\{chosen 3}\"
";
    let expected = "\"2030 4041 4042 1031 2038\"";
    assert_source_returns_string_matching_reference(source, expected, 100_000);
}
