//! Integration and differential tests for `#1819`: direct multi-argument
//! calls (`CallDirect` / `TailCallDirect`), in-place tail frame reuse,
//! local `let rec` uncurrying, partial applications, evaluation order, and
//! REPL hot-swap deoptimization.

use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::slice;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::{
    self, EngineMetrics, PrepareOpts, Prepared, execute_prepared_outcome_measured,
    execute_prepared_outcome_with_guard_fail,
};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Stats, Value};
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
    render_value,
};

struct VirtualHost {
    src: String,
}

impl project::Host for VirtualHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        if p == Path::new("/virtual/Direct.fl") {
            return Ok(self.src.as_bytes().to_vec());
        }
        fs::read(p)
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }

    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(&["std"])
    }
}

fn lower(src: &str, roots: &[&Name]) -> Program {
    let path = PathBuf::from("/virtual/Direct.fl");
    let host = VirtualHost {
        src: src.to_owned(),
    };
    let mut sources = SourceMap::default();
    let (diags, comp) = project::compile(&host, &mut sources, None, &[path]);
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
    perceus::lower_roots_with_declarations(modules.iter(), decls, roots).expect("perceus lower")
}

fn run_ref(program: &Program, entry: &Name, args: Vec<Value>) -> String {
    let mut heap = Heap::new();
    let report = reference::execute_program_outcome(&mut heap, program, entry, args, 20_000_000);
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("reference did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render reference value");
    heap.drop_value(val).expect("drop reference result");
    heap.finish().expect("reference zero leaks");
    rendered
}

fn run_engine(prepared: &Prepared, args: Vec<Value>) -> (String, Stats, EngineMetrics) {
    let mut heap = Heap::new();
    let (report, metrics) = execute_prepared_outcome_measured(
        &mut heap,
        prepared,
        args,
        20_000_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("engine did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render engine value");
    heap.drop_value(val).expect("drop engine result");
    let stats = heap.finish().expect("engine zero leaks");
    (rendered, stats, metrics)
}

fn run_guard_fail(prepared: &Prepared, args: Vec<Value>) -> (String, EngineMetrics) {
    let mut heap = Heap::new();
    let (report, metrics) = execute_prepared_outcome_with_guard_fail(
        &mut heap,
        prepared,
        args,
        20_000_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(val) = report.outcome else {
        panic!("guard-fail did not return: {:?}", report.outcome);
    };
    let rendered = render_value(&heap, &val).expect("render guard-fail value");
    heap.drop_value(val).expect("drop guard-fail result");
    heap.finish().expect("guard-fail zero leaks");
    (rendered, metrics)
}

const DIRECT_SRC: &str = r#"
module Direct exposing (
  run_count,
  run_steps,
  run_fib_and_mutual,
  run_arity34_and_partial,
  run_local_let_rec,
  run_eval_order,
  run_arg_defect
)

import Int
import Ref

count : Int -> Int -> Int
let count i acc =
  if i == 0 then acc else count (i - 1) (acc + i % 7)

run_count : Int -> Int
let run_count n = count n 0

// the last argument has an `if`, and one in that
steps : Int -> Int -> Int
let steps i acc =
  if i == 0 then acc
  else steps (i - 1) (acc + (if i % 2 == 0 then 1 else if acc > 50 then 0 - i else i))

run_steps : Int -> Int
let run_steps n = steps n 0

fib : Int -> Int
let fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)

even_acc : Int -> Int -> Int
let even_acc n acc =
  if n == 0 then acc else odd_acc (n - 1) (acc + 1)

odd_acc : Int -> Int -> Int
let odd_acc n acc =
  if n == 0 then 0 - acc else even_acc (n - 1) (acc + 2)

run_fib_and_mutual : Int -> Int
let run_fib_and_mutual n = fib 14 + even_acc n 0 + odd_acc (n + 1) 0

sum3 : Int -> Int -> Int -> Int
let sum3 a b c =
  if a < 0 then b - c else a * 100 + b * 10 + c

sum4 : Int -> Int -> Int -> Int -> Int
let sum4 a b c d =
  if d == 0 then a + b + c else a * 1000 + b * 100 + c * 10 + d

run_arity34_and_partial : Int -> Int
let run_arity34_and_partial x =
  let s3 = sum3 x (x + 1) (x + 2)
  let s4 = sum4 x (x + 1) (x + 2) (x + 3)
  let p3 = sum3 5
  let p4 = sum4 1 2
  s3 + s4 + p3 6 7 + p4 3 4

run_local_let_rec : Int -> Int
let run_local_let_rec n =
  plain : Int -> Int -> Int
  let plain i acc =
    if i == 0 then acc else plain (i - 1) (acc + i % 5)
  let tag = show n ++ "-cap"
  let step = 3
  capped : Int -> Int -> Int
  let capped i acc =
    if i == n then acc + (if tag == "" then 0 else 1)
    else capped (i + 1) (acc + step)
  plain n 0 + capped 0 0

combine2 : Int -> Int -> Int
let combine2 a b =
  let d = a - b
  if d > 0 then a * 10 + b else a * 100 + b

run_eval_order : Int ->{State} Int
let run_eval_order seed =
  let log = Ref.make seed
  let bump k =
    let v = Ref.get log * 10 + k
    Ref.set log v
    v
  let r = combine2 (bump 1) (bump 2)
  r + Ref.get log

run_arg_defect : Int -> Int
let run_arg_defect d =
  combine2 (Int.unsafe_div 100 d) (Int.unsafe_div 50 d)
"#;

#[test]
fn count_tail_loop_allocates_zero_closures_and_reuses_frame() {
    let entry = Name::new("Direct", "run_count");
    let prog = lower(DIRECT_SRC, &[&entry]);
    let prep = engine::prepare(&prog, &entry).expect("prepare");
    assert!(
        prep.stats().tail_call_direct > 0,
        "expected TailCallDirect in count: {:?}",
        prep.stats()
    );

    let ref_small = run_ref(&prog, &entry, vec![Value::Int(100)]);
    let ref_big = run_ref(&prog, &entry, vec![Value::Int(5_000)]);

    let (out_small, stats_small, m_small) = run_engine(&prep, vec![Value::Int(100)]);
    let (out_big, stats_big, m_big) = run_engine(&prep, vec![Value::Int(5_000)]);
    let (ff_big, m_ff) = run_guard_fail(&prep, vec![Value::Int(5_000)]);

    assert_eq!(out_small, ref_small);
    assert_eq!(out_big, ref_big);
    assert_eq!(ff_big, ref_big);
    assert_eq!(m_small.guard_fallbacks, 0);
    assert_eq!(m_big.guard_fallbacks, 0);
    assert!(m_ff.guard_fallbacks >= 5_000);

    // Zero loop allocations and zero tail-reuse frame increments across 4,900 extra iterations!
    assert_eq!(
        stats_big.allocations, stats_small.allocations,
        "count tail loop must allocate 0 objects per iteration: small={stats_small:?} big={stats_big:?}"
    );
    assert_eq!(
        m_big.frames, m_small.frames,
        "count tail loop must reuse frame with 0 frame increments: small={m_small:?} big={m_big:?}"
    );
}

#[test]
fn an_if_between_the_arguments_makes_no_closures() {
    let entry = Name::new("Direct", "run_steps");
    let prog = lower(DIRECT_SRC, &[&entry]);
    let prep = engine::prepare(&prog, &entry).expect("prepare");
    let [few, many] = [100, 5_000].map(|n| {
        let args = || vec![Value::Int(n)];
        let expected = run_ref(&prog, &entry, args());
        assert_eq!(run_guard_fail(&prep, args()).0, expected);
        let (out, stats, _) = run_engine(&prep, args());
        assert_eq!(out, expected);
        stats.allocations
    });
    assert_eq!(few, many);
}

const SHARED_SRC: &str = r"
module Direct exposing (run_shared)

import List

mix : Int -> Int -> Int
let rec mix sum x =
  if x > 1000 then sum else if x % 2 == 0 then mix (sum * 3 % 1009) (x + 1001) else (sum + x) % 1009

type alias Pair = { x : Int; y : Int }

walk : Int -> List Pair -> Int -> Int
let rec walk at items sum =
  match List.at at items with
  | None -> sum
  | Some pair -> walk (at + 1) items (mix sum (pair.x + pair.y))

run_shared : Int -> Int
let run_shared n =
  let numbers = List.range 0 n
  List.fold_left mix (mix n 1) numbers + walk 0 (List.map (fun x -> { x; y = n }) numbers) 1
";

#[test]
fn a_function_has_one_direct_version() {
    let entry = Name::new("Direct", "run_shared");
    let prog = lower(SHARED_SRC, &[&entry]);
    let prep = engine::prepare(&prog, &entry).expect("prepare");
    let text = engine::disassemble(&prep, "Direct", engine::DisasmScope::All);
    let mut bodies = BTreeSet::new();
    for function in text.split("\n\n") {
        let (_, body) = function.split_once('\n').expect("a header and a body");
        // others can have the same few instructions
        assert!(body.lines().count() < 4 || bodies.insert(body), "{text}");
    }
    // the item that `walk` finds goes to its arm without an `Option`
    assert!(prep.stats().list_get_branch >= 1, "{:?}", prep.stats());
    for n in [0, 1, 7, 40] {
        let expected = run_ref(&prog, &entry, vec![Value::Int(n)]);
        assert_eq!(run_engine(&prep, vec![Value::Int(n)]).0, expected);
    }
}

#[test]
fn fib_and_mutual_recursion_direct_calls_match_reference() {
    let entry = Name::new("Direct", "run_fib_and_mutual");
    let prog = lower(DIRECT_SRC, &[&entry]);
    let prep = engine::prepare(&prog, &entry).expect("prepare");
    assert!(prep.stats().call_direct > 0 && prep.stats().tail_call_direct > 0);

    let ref_s = run_ref(&prog, &entry, vec![Value::Int(100)]);
    let ref_b = run_ref(&prog, &entry, vec![Value::Int(2_000)]);
    let (out_s, stats_s, m_s) = run_engine(&prep, vec![Value::Int(100)]);
    let (out_b, stats_b, m_b) = run_engine(&prep, vec![Value::Int(2_000)]);
    let (ff_b, m_ff) = run_guard_fail(&prep, vec![Value::Int(2_000)]);

    assert_eq!(out_s, ref_s);
    assert_eq!(out_b, ref_b);
    assert_eq!(ff_b, ref_b);
    assert_eq!(m_b.guard_fallbacks, 0);
    assert!(m_ff.guard_fallbacks > 2_000);
    assert_eq!(stats_b.allocations, stats_s.allocations);
    assert_eq!(m_b.frames, m_s.frames);
}

#[test]
fn multi_arg_three_and_four_arg_and_partial_application_preserved() {
    let entry = Name::new("Direct", "run_arity34_and_partial");
    let prog = lower(DIRECT_SRC, &[&entry]);
    let prep = engine::prepare(&prog, &entry).expect("prepare");
    assert!(prep.stats().call_direct >= 2);

    let expected = run_ref(&prog, &entry, vec![Value::Int(2)]);
    let (out, _, m) = run_engine(&prep, vec![Value::Int(2)]);
    let (ff, m_ff) = run_guard_fail(&prep, vec![Value::Int(2)]);
    assert_eq!(out, expected);
    assert_eq!(ff, expected);
    assert_eq!(m.guard_fallbacks, 0);
    assert!(m_ff.guard_fallbacks >= 2);
}

#[test]
fn local_let_rec_captureless_and_capturing_zero_loop_allocations() {
    let entry = Name::new("Direct", "run_local_let_rec");
    let prog = lower(DIRECT_SRC, &[&entry]);
    let prep = engine::prepare(&prog, &entry).expect("prepare");
    assert!(
        prep.stats().tail_call_direct >= 2,
        "expected TailCallDirect inside both local recursive loops: {:?}",
        prep.stats()
    );

    let ref_s = run_ref(&prog, &entry, vec![Value::Int(50)]);
    let ref_b = run_ref(&prog, &entry, vec![Value::Int(2_000)]);
    let (out_s, stats_s, m_s) = run_engine(&prep, vec![Value::Int(50)]);
    let (out_b, stats_b, m_b) = run_engine(&prep, vec![Value::Int(2_000)]);
    let (ff_b, m_ff) = run_guard_fail(&prep, vec![Value::Int(2_000)]);

    assert_eq!(out_s, ref_s);
    assert_eq!(out_b, ref_b);
    assert_eq!(ff_b, ref_b);
    assert_eq!(m_b.guard_fallbacks, 0);
    assert!(m_ff.guard_fallbacks >= 2);
    // Both captureless and heap-capturing recursive loops allocate 0 objects per iteration!
    assert_eq!(
        stats_b.allocations, stats_s.allocations,
        "local recursive loops must allocate 0 objects per iteration: small={stats_s:?} big={stats_b:?}"
    );
    assert_eq!(m_b.frames, m_s.frames);
}

#[test]
fn evaluation_order_effects_and_panics_preserved() {
    let entry = Name::new("Direct", "run_eval_order");
    let prog = lower(DIRECT_SRC, &[&entry]);
    let prep = engine::prepare_with_opts(
        &prog,
        &entry,
        None,
        PrepareOpts {
            short_apply: false,
            ..PrepareOpts::all()
        },
    )
    .expect("prepare");
    let expected = run_ref(&prog, &entry, vec![Value::Int(3)]);
    let (out, _, _) = run_engine(&prep, vec![Value::Int(3)]);
    let (ff, _) = run_guard_fail(&prep, vec![Value::Int(3)]);
    assert_eq!(out, expected);
    assert_eq!(ff, expected);

    // Defect in argument expression fails identically on Reference and Engine with zero leaks.
    let def_entry = Name::new("Direct", "run_arg_defect");
    let def_prog = lower(DIRECT_SRC, &[&def_entry]);
    let def_prep = engine::prepare(&def_prog, &def_entry).expect("prepare defect");
    let mut h0 = Heap::new();
    let r0 = reference::execute_program_outcome(
        &mut h0,
        &def_prog,
        &def_entry,
        vec![Value::Int(0)],
        500_000,
    );
    assert!(matches!(r0.outcome, ProgramOutcome::Failed(_)));
    let _ = r0.outcome.release(&mut h0);
    h0.finish().expect("ref defect zero leaks");

    let mut h1 = Heap::new();
    let (r1, _) = execute_prepared_outcome_measured(
        &mut h1,
        &def_prep,
        vec![Value::Int(0)],
        500_000,
        HostMode::Deterministic,
    );
    assert!(matches!(r1.outcome, ProgramOutcome::Failed(_)));
    let _ = r1.outcome.release(&mut h1);
    h1.finish().expect("engine defect zero leaks");
}

#[test]
fn repl_hotswap_deoptimizes_direct_calls_cleanly() {
    let src_v1 = r"
module Direct exposing (add_pair, run)
add_pair : Int -> Int -> Int
let add_pair a b = if a == 0 then b else add_pair (a - 1) (b + 1)
run : Int
let run =
  let x = 1 + 2 + 3
  add_pair x 10
";
    let src_v2 = r"
module Direct exposing (add_pair, run)
add_pair : Int -> Int -> Int
let add_pair a b = if a == 0 then b * 2 else add_pair (a - 1) (b + 1)
run : Int
let run = add_pair 6 10
";
    let add_name = Name::new("Direct", "add_pair");
    let run_name = Name::new("Direct", "run");
    let prog_v1 = lower(src_v1, &[&run_name, &add_name]);
    let prep_v1 = engine::prepare(&prog_v1, &run_name).expect("prepare v1");
    assert!(
        prep_v1.stats().call_direct + prep_v1.stats().tail_call_direct > 0,
        "expected direct calls in v1: {:?}",
        prep_v1.stats()
    );

    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    assert_eq!(
        session.eval_declarations(&prog_v1, "Direct", slice::from_ref(&add_name), None, None),
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );

    // Pause `run` right before its `CallDirect` to `add_pair`, then hot-swap `add_pair`!
    let task = session
        .start_step_existing(&run_name, ExecutionTier::Engine)
        .expect("start run");
    assert!(matches!(
        session.step_eval(task, 1).expect("pause before CallDirect"),
        StepEvalOutcome::Running { .. }
    ));

    let prog_v2 = lower(src_v2, &[&add_name]);
    session
        .swap_definitions(SwapDefinitionsRequest::new(
            prog_v2,
            vec![SwapBinding {
                name: add_name,
                new_scheme: None,
            }],
        ))
        .expect("hot-swap add_pair");

    assert_eq!(
        session.finish_step_eval(task).expect("finish run"),
        EvalOutcome::Value {
            rendered: "32".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}
