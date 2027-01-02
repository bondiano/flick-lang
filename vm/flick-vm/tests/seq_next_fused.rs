//! Regression tests for #2112: fuse list iterator advancement and pattern
//! binding in VM `for` loops (`SeqNextBranch`), keeping resumable generators
//! on the existing path and preserving refutable patterns, ownership, early
//! exit, fuel exhaustion, and cancellation.

#[path = "native_regions_support/mod.rs"]
mod support;

use std::slice;
use std::time::Instant;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::engine::{self, Prepared};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::{ResourceLimits, SandboxConfig};
use flick_vm::session::{EvalOutcome, ExecutionTier, StepEvalOutcome, VmSession, render_value};

use support::lower_source;

const BENCH_SRC: &str = r"
module SeqNext.Bench exposing (for_bind, for_wild, while_get, for_bind_t2, for_wild_t2)

import List

for_bind : Int -> Int ->{} Int
let for_bind n reps =
  let xs = List.map (fun k -> 64 + 2 * (k % 2)) (List.range 0 n)
  let mut total = 0
  let mut r = 0
  while r < reps do
    for x <- xs do
      total = total + x
    r = r + 1
  total

for_wild : Int -> Int ->{} Int
let for_wild n reps =
  let xs = List.map (fun k -> 64 + 2 * (k % 2)) (List.range 0 n)
  let mut total = 0
  let mut r = 0
  while r < reps do
    for _ <- xs do
      total = total + 65
    r = r + 1
  total

while_get : Int -> Int ->{} Int
let while_get n reps =
  let xs = List.map (fun k -> 64 + 2 * (k % 2)) (List.range 0 n)
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      match List.at i xs with
      | Some v -> total = total + v
      | None -> ()
      i = i + 1
    r = r + 1
  total

for_bind_t2 : Int -> Int -> Int
let for_bind_t2 n reps =
  let xs = List.repeat n 65
  let mut total = 0
  let mut r = 0
  while r < reps do
    for x <- xs do
      total = total + x
    r = r + 1
  total

for_wild_t2 : Int -> Int -> Int
let for_wild_t2 n reps =
  let xs = List.repeat n 65
  let mut total = 0
  let mut r = 0
  while r < reps do
    for _ <- xs do
      total = total + 65
    r = r + 1
  total
";

const EDGE_SRC: &str = r#"
module SeqNext.Edge exposing (
  slices_and_heap,
  refutable_and_nested,
  early_exit_loops,
  generator_fallback,
  fuel_loop,
)

import List
import Seq
import String

slices_and_heap : Int -> String
let slices_and_heap n =
  let xs = List.range 1 (n + 1)
  let empty : List Int = []
  let s1 = List.take 5 xs
  let s2 = List.drop 3 xs
  let s3 = List.slice 2 7 xs
  let s4 = List.drop 1 (List.take 6 (List.drop 1 xs))
  let s_empty = List.drop n xs
  let sum_list ys =
    let mut acc = 0
    for x <- ys do
      acc = acc + x
    acc
  let count_wild ys =
    let mut c = 0
    for _ <- ys do
      c = c + 1
    c
  let words = List.map ("w" ++ show _1) (List.range 0 n)
  let mut wlen = 0
  for w <- words do
    wlen = wlen + String.length w
  let mut wcnt = 0
  for _ <- ["owned" ++ show n, "pair" ++ show (n + 1)] do
    wcnt = wcnt + 1
  let seq_list = Seq.of_list [10, 20, 30]
  let mut seq_sum = 0
  for v <- seq_list do
    seq_sum = seq_sum + v
  String.join "," [
    show (sum_list xs),
    show (sum_list empty),
    show (sum_list s1),
    show (sum_list s2),
    show (sum_list s3),
    show (sum_list s4),
    show (sum_list s_empty),
    show (count_wild s3),
    show (count_wild empty),
    show wlen,
    show wcnt,
    show seq_sum,
  ]

refutable_and_nested : () -> String
let refutable_and_nested () =
  let opts = [Some "aa", None, Some "bbb", None, Some "c"]
  let mut opt_len = 0
  let mut opt_hits = 0
  for Some s <- opts do
    opt_len = opt_len + String.length s
    opt_hits = opt_hits + 1
  let nums = [1, 2, 1, 3, 1, 4]
  let mut ones = 0
  for 1 <- nums do
    ones = ones + 1
  let pairs = [(1, "x"), (2, "yy"), (3, "zzz")]
  let mut psum = 0
  for (a, b) <- pairs do
    psum = psum + a * 10 + String.length b
  let mut nested = 0
  for x <- [1, 2, 3] do
    for y <- [10, 20] do
      nested = nested + x * y
  show opt_len ++ ":" ++ show opt_hits ++ ":" ++ show ones ++ ":" ++ show psum ++ ":" ++ show nested

early_exit_loops : () -> String
let early_exit_loops () =
  let mut acc = 0
  for x <- [1, 2, 3, 4, 5, 6] do
    if x == 2 then
      continue
    if x == 5 then
      break
    acc = acc + x
  let mut outer_acc = 0
  'outer: for x <- [1, 2, 3] do
    for y <- [10, 20, 30] do
      outer_acc = outer_acc + x * 100 + y
      if x == 2 && y == 20 then
        break 'outer
  show acc ++ ":" ++ show outer_acc

generator_fallback : Int -> String
let generator_fallback n =
  let gen_nums = for { i <- Seq.range 1 (n + 1) } yield i * 10
  let mut gsum = 0
  for v <- gen_nums do
    gsum = gsum + v
  let gen_wild = for { s <- ["a", "b", "c"] } yield s
  let mut gcnt = 0
  for _ <- gen_wild do
    gcnt = gcnt + 1
  let gen_break = Seq.from 1
  let mut bsum = 0
  for v <- gen_break do
    if v == 4 then
      break
    bsum = bsum + v
  let gen_ref =
    for { x <- [Some 7, None, Some 8] } yield x
  let mut rsum = 0
  for Some x <- gen_ref do
    rsum = rsum + x
  show gsum ++ ":" ++ show gcnt ++ ":" ++ show bsum ++ ":" ++ show rsum

fuel_loop : Int -> Int
let fuel_loop n =
  let xs = List.range 0 n
  let mut total = 0
  for x <- xs do
    total = total + x
  total
"#;

type EdgeCase<'a> = (Name, fn() -> Vec<Value>, Option<&'a str>);

const FIELDS_SRC: &str = r"
module SeqNext.Fields exposing (tuples, records, kept)

import List

type alias Row = { id : Int; price : Int; count : Int }

pair : Int -> (Int, Int)
let pair k = (k, 3 * k + 1)

row : Int -> Row
let row k = { id = k; price = 7 * k % 10; count = k % 4 }

/// The names come in another order than the fields, and not all fields have one.
tuples : Int -> Int
let tuples n =
  let mut total = 0
  for (b, a) <- List.map pair (List.range 0 n) do total = total * 3 % 1009 + 2 * a - b
  for (_, a) <- List.map pair (List.range 0 n) do total = total + a
  total

records : Int -> Int
let records n =
  let mut total = 0
  for ({ price; count = c; id = _ }) <- List.map row (List.range 0 n) do total = total + price * c
  for ({ id = total2 }) <- List.map row (List.range 0 n) do total = total + total2
  total

/// The item is needed as a whole too.
kept : Int -> (Int, List (Int, Int), List Row)
let kept n =
  let mut total = 0
  let mut pairs = []
  let mut rows = []
  for p <- List.map pair (List.range 0 n) do {
    let (a, b) = p
    if a % 2 == 0 then pairs = List.append pairs [p] else total = total + b
  }
  for r <- List.map row (List.range 0 n) do {
    let { price; count } = r
    if price > count then rows = List.append rows [{ ...r; id = count }]
  }
  (total, pairs, rows)
";

fn run_ref(program: &Program, entry: &Name, args: Vec<Value>) -> String {
    let mut h = Heap::new();
    let rep = reference::execute_program_outcome(&mut h, program, entry, args, 100_000_000);
    let rendered = match &rep.outcome {
        ProgramOutcome::Returned(v) => render_value(&h, v).expect("render"),
        other => panic!("ref fault on {entry:?}: {other:?}"),
    };
    let _ = rep.outcome.release(&mut h);
    h.finish().expect("ref leaks");
    rendered
}

fn run_t1(prep: &Prepared, args: Vec<Value>) -> (String, u64, u64, usize, f64) {
    let mut h = Heap::new();
    let start = Instant::now();
    let (rep, m) = engine::execute_prepared_outcome_measured(
        &mut h,
        prep,
        args,
        200_000_000,
        HostMode::Deterministic,
    );
    let ms = start.elapsed().as_secs_f64() * 1000.0;
    let allocs = h.stats().allocations;
    let rendered = match &rep.outcome {
        ProgramOutcome::Returned(v) => render_value(&h, v).expect("render"),
        other => panic!("T1 fault: {other:?}"),
    };
    let _ = rep.outcome.release(&mut h);
    h.finish().expect("T1 leaks");
    (rendered, m.dispatches, m.frames, allocs, ms)
}

fn run_t2(
    prep: &native::Prepared,
    args: Vec<Value>,
) -> (String, native::ExecutionCounters, usize, f64) {
    let mut h = Heap::new();
    let start = Instant::now();
    let nat = native::execute_prepared_with_region_hook(
        &mut h,
        prep,
        args,
        200_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let ms = start.elapsed().as_secs_f64() * 1000.0;
    let allocs = h.stats().allocations;
    let rendered = match &nat.report.outcome {
        ProgramOutcome::Returned(v) => render_value(&h, v).expect("render"),
        other => panic!("T2 fault: {other:?}"),
    };
    let _ = nat.report.outcome.release(&mut h);
    h.finish().expect("T2 leaks");
    (rendered, nat.counters, allocs, ms)
}

#[test]
fn slices_heap_refutable_early_exit_and_generators_match_reference() {
    let e1 = Name::new("SeqNext.Edge", "slices_and_heap");
    let e2 = Name::new("SeqNext.Edge", "refutable_and_nested");
    let e3 = Name::new("SeqNext.Edge", "early_exit_loops");
    let e4 = Name::new("SeqNext.Edge", "generator_fallback");
    let program = lower_source(EDGE_SRC, &[e1.clone(), e2.clone(), e3.clone(), e4.clone()]);

    // slices_and_heap(8):
    // xs=1..8 (36), empty=0, take 5=15, drop 3=4..8 (30), slice 2 7=3..7 (25),
    // nested=drop 1 (take 6 (drop 1 [1..8]))=3..7 (25), s_empty=0,
    // count_wild(s3)=5, count_wild(empty)=0, wlen=8*2=16, wcnt=2, seq_sum=60
    let exp_slices = "\"36,0,15,30,25,25,0,5,0,16,2,60\"";
    // refutable_and_nested():
    // opt_len=2+3+1=6, opt_hits=3, ones=3, psum=11+22+33=66, nested=(1+2+3)*(10+20)=180
    let exp_refutable = "\"6:3:3:66:180\"";
    // early_exit_loops():
    // acc=1+3+4=8, outer_acc=(110+120+130)+(210+220)=790
    let exp_early = "\"8:790\"";
    // generator_fallback(5): gsum=150, gcnt=3, bsum=1+2+3=6, rsum=15
    let exp_gen = "\"150:3:6:15\"";

    let cases: [EdgeCase<'_>; 4] = [
        (e1, || vec![Value::Int(8)], Some(exp_slices)),
        (e2, || vec![Value::Unit], Some(exp_refutable)),
        (e3, || vec![Value::Unit], Some(exp_early)),
        (e4, || vec![Value::Int(5)], Some(exp_gen)),
    ];

    for (entry, mk_args, expected_opt) in cases {
        let ref_out = run_ref(&program, &entry, mk_args());
        if let Some(exp) = expected_opt {
            assert_eq!(ref_out, exp, "independent expectation on {entry:?}");
        }
        let prep_t1 = engine::prepare(&program, &entry).expect("prepare T1");
        let (t1_out, ..) = run_t1(&prep_t1, mk_args());
        assert_eq!(t1_out, ref_out, "T1 mismatch on {entry:?}");

        let prep_t2 = native::prepare(&program, &entry).expect("prepare T2");
        let (t2_out, ..) = run_t2(&prep_t2, mk_args());
        assert_eq!(t2_out, ref_out, "T2 mismatch on {entry:?}");

        // Guard-fail fallback must also match Reference with zero leaks.
        let mut h = Heap::new();
        let (gf_rep, _) = engine::execute_prepared_outcome_with_guard_fail(
            &mut h,
            &prep_t1,
            mk_args(),
            100_000_000,
            HostMode::Deterministic,
        );
        let gf_out = match &gf_rep.outcome {
            ProgramOutcome::Returned(v) => render_value(&h, v).expect("render"),
            other => panic!("guard-fail fault on {entry:?}: {other:?}"),
        };
        let _ = gf_rep.outcome.release(&mut h);
        h.finish().expect("guard-fail leaks");
        assert_eq!(gf_out, ref_out, "guard-fail mismatch on {entry:?}");
    }
}

#[test]
fn fuel_exhaustion_and_cancellation_abandon_cleanly() {
    let entry = Name::new("SeqNext.Edge", "fuel_loop");
    let program = lower_source(EDGE_SRC, slice::from_ref(&entry));
    let prep_t1 = engine::prepare(&program, &entry).expect("prepare T1");
    let prep_t2 = native::prepare(&program, &entry).expect("prepare T2");

    // Exhaust fuel mid-iteration on both T1 and T2: must fault OutOfFuel with zero leaks.
    let mut h1 = Heap::new();
    let (rep1, _) = engine::execute_prepared_outcome_measured(
        &mut h1,
        &prep_t1,
        vec![Value::Int(500)],
        200,
        HostMode::Deterministic,
    );
    assert!(
        !matches!(rep1.outcome, ProgramOutcome::Returned(_)),
        "expected T1 OutOfFuel"
    );
    let _ = rep1.outcome.release(&mut h1);
    h1.finish().expect("T1 OutOfFuel leaks");

    let mut h2 = Heap::new();
    let nat2 = native::execute_prepared_with_region_hook(
        &mut h2,
        &prep_t2,
        vec![Value::Int(500)],
        200,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    assert!(
        !matches!(nat2.report.outcome, ProgramOutcome::Returned(_)),
        "expected T2 OutOfFuel"
    );
    let _ = nat2.report.outcome.release(&mut h2);
    h2.finish().expect("T2 OutOfFuel leaks");

    // Sandbox tight fuel & stack limit.
    let mut limits = ResourceLimits::sandbox_defaults();
    limits.fuel = Some(5_000_000);
    limits.wall_time_ms = Some(60_000);
    limits.max_stack_depth = Some(16);
    let sandbox = SandboxConfig {
        limits,
        ..SandboxConfig::untrusted()
    };
    let mut hs = Heap::new();
    let rep_s = engine::execute_sandboxed_program_outcome(
        &mut hs,
        &program,
        &entry,
        vec![Value::Int(200)],
        HostMode::Deterministic,
        &sandbox,
    )
    .expect("sandbox prepare");
    let got_s = match &rep_s.outcome {
        ProgramOutcome::Returned(v) => render_value(&hs, v).expect("render"),
        other => panic!("sandbox fault: {other:?}"),
    };
    let _ = rep_s.outcome.release(&mut hs);
    hs.finish().expect("sandbox leaks");
    assert_eq!(got_s, "19900");

    // Cooperative session stepping + cancellation (`abandon`) mid-for-loop.
    let cancel_src = r"
module SeqNext.Cancel exposing (run)
import List
run : Int
let run =
  let xs = List.range 0 200
  let mut total = 0
  for x <- xs do
    total = total + x
  total
";
    let run_name = Name::new("SeqNext.Cancel", "run");
    let cprog = lower_source(cancel_src, slice::from_ref(&run_name));
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    assert_eq!(
        session.eval_declarations(&cprog, "SeqNext.Cancel", &[], None, None),
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );
    let task = session
        .start_step_existing(&run_name, ExecutionTier::Engine)
        .expect("start");
    assert!(matches!(
        session.step_eval(task, 50).expect("step mid-loop"),
        StepEvalOutcome::Running { .. }
    ));
    session.cancel_step_eval(task).expect("cancel mid-loop");
    assert_eq!(session.shutdown(), Ok(()));
}

#[test]
fn issue_2112_for_loop_zero_per_element_alloc_and_t2_coverage() {
    let f_bind = Name::new("SeqNext.Bench", "for_bind");
    let f_wild = Name::new("SeqNext.Bench", "for_wild");
    let f_while = Name::new("SeqNext.Bench", "while_get");
    let f_bind_t2 = Name::new("SeqNext.Bench", "for_bind_t2");
    let f_wild_t2 = Name::new("SeqNext.Bench", "for_wild_t2");
    let program = lower_source(
        BENCH_SRC,
        &[
            f_bind.clone(),
            f_wild.clone(),
            f_while.clone(),
            f_bind_t2.clone(),
            f_wild_t2.clone(),
        ],
    );

    let n = 4096_i32;
    let reps = 12_i32;
    let expected = (65_i64 * i64::from(n) * i64::from(reps)).to_string();
    let elems = u64::try_from(n * reps).expect("elems");

    let mut rows = Vec::new();
    for (label, entry) in [
        ("for_bind", &f_bind),
        ("for_wild", &f_wild),
        ("while_get", &f_while),
        ("for_bind_t2", &f_bind_t2),
        ("for_wild_t2", &f_wild_t2),
    ] {
        let prep_t1 = engine::prepare(&program, entry).expect("prepare T1");
        let prep_t2 = native::prepare(&program, entry).expect("prepare T2");

        let (o0, d0, f0, a0, _) = run_t1(&prep_t1, vec![Value::Int(n), Value::Int(0)]);
        assert_eq!(o0, "0");
        let (o1, d1, f1, a1, ms1) = run_t1(&prep_t1, vec![Value::Int(n), Value::Int(reps)]);
        assert_eq!(o1, expected, "T1 {label}");

        let (o2_0, _, a2_0, _) = run_t2(&prep_t2, vec![Value::Int(n), Value::Int(0)]);
        assert_eq!(o2_0, "0");
        let (o2, c2, a2, ms2) = run_t2(&prep_t2, vec![Value::Int(n), Value::Int(reps)]);
        assert_eq!(o2, expected, "T2 {label}");

        let delta_d = d1.saturating_sub(d0);
        let delta_a = a1.saturating_sub(a0);
        let delta_f = f1.saturating_sub(f0);
        let delta_a2 = a2.saturating_sub(a2_0);
        let per_el_d = f64::from(u32::try_from(delta_d).expect("disp"))
            / f64::from(u32::try_from(elems).expect("elems"));
        let per_el_a = f64::from(u32::try_from(delta_a).expect("allocs"))
            / f64::from(u32::try_from(elems).expect("elems"));
        eprintln!(
            "{label:12} | T1 {ms1:.2}ms delta_disp={delta_d} ({per_el_d:.2}/el) delta_frames={delta_f} \
             delta_allocs={delta_a} ({per_el_a:.3}/el) | T2 {ms2:.2}ms region_calls={} bailouts={} \
             delta_allocs={delta_a2}",
            c2.region_calls, c2.region_bailouts,
        );
        rows.push((label, delta_d, delta_f, delta_a, c2, delta_a2));
    }

    // Reference parity on smaller n/reps.
    for entry in [&f_bind, &f_wild, &f_while, &f_bind_t2, &f_wild_t2] {
        let r = run_ref(&program, entry, vec![Value::Int(32), Value::Int(2)]);
        assert_eq!(r, (65 * 32 * 2).to_string());
    }

    // `for x <- xs` and `for _ <- xs` must allocate ZERO per element on T1
    // (only the `reps = 12` iterator setups, never 49,152 per-element Options/Matches).
    let max_setup_allocs = usize::try_from(reps * 3).expect("reps") + 4;
    let max_setup_frames = u64::try_from(reps * 3).expect("reps") + 4;
    for (label, delta_d, delta_f, delta_a, _, _) in [&rows[0], &rows[1], &rows[3], &rows[4]] {
        assert!(
            *delta_a <= max_setup_allocs,
            "{label} allocated per element on T1: delta_allocs={delta_a} for {elems} elements"
        );
        assert!(
            *delta_f <= max_setup_frames,
            "{label} pushed frames per element on T1: delta_frames={delta_f}"
        );
        assert!(
            *delta_d / elems <= 8,
            "{label} too many T1 dispatches/element: delta_disp={delta_d} / {elems}"
        );
    }
    // Pure T2 `for` loops run in a single native region with 0 bailouts and 0 added host allocs.
    for (label, _, _, _, c2, delta_a2) in [&rows[3], &rows[4]] {
        assert_eq!(c2.region_bailouts, 0, "{label} bailed out on T2: {c2:?}");
        assert_eq!(
            c2.region_calls, 1,
            "{label} expected single T2 region call: {c2:?}"
        );
        assert_eq!(
            *delta_a2, 0,
            "{label} allocated on host in T2: delta_allocs={delta_a2}"
        );
    }
}

#[test]
fn names_for_the_fields_of_an_item_need_no_object() {
    let entries = ["tuples", "records", "kept"].map(|name| Name::new("SeqNext.Fields", name));
    let program = lower_source(FIELDS_SRC, &entries);
    for entry in &entries {
        let t1 = engine::prepare(&program, entry).expect("prepare T1");
        let text = engine::disassemble(&t1, "SeqNext.Fields", engine::DisasmScope::All);
        // this makes an object of the values that it gives to names
        let makes = |line: &&str| line.contains(" match ") && line.contains(['(', '{']);
        assert_eq!(text.lines().find(makes), None, "{}", entry.name);
        let t2 = native::prepare(&program, entry).expect("prepare T2");
        for n in [0, 1, 9, 200] {
            let expected = run_ref(&program, entry, vec![Value::Int(n)]);
            assert_eq!(run_t1(&t1, vec![Value::Int(n)]).0, expected, "T1 {n}");
            assert_eq!(run_t2(&t2, vec![Value::Int(n)]).0, expected, "T2 {n}");
        }
    }
}
