//! Regression tests for #2113: extend VM checked-read fusion to `List.head`,
//! `List.last`, and `List.get (List.length xs - 1) xs` with immediate `Option`
//! consumers (`match`, presence checks, `Option.with_default`, pipes, wrappers).

#[path = "native_regions_support/mod.rs"]
mod support;

use std::slice;
use std::time::Instant;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::engine::{self, Prepared};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
    render_value,
};

use support::lower_source;

const BENCH_SRC: &str = r"
module ListHeadLast.Bench exposing (
  run,
  first_or,
  last_or,
  bench_get_0,
  bench_head,
  bench_get_last_known,
  bench_last,
  bench_get_len_sub_1,
)

import List
import Option

first_or : Int -> List Int -> Int
let first_or d xs = Option.with_default d (List.head xs)

last_or : Int -> List Int -> Int
let last_or d xs = Option.with_default d (List.last xs)

bench_get_0 : Int -> Int ->{} Int
let bench_get_0 n reps =
  let xs = List.repeat n 65
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      total = total + Option.with_default 0 (List.get 0 xs)
      i = i + 1
    r = r + 1
  total

bench_head : Int -> Int ->{} Int
let bench_head n reps =
  let xs = List.repeat n 65
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      total = total + Option.with_default 0 (List.head xs)
      i = i + 1
    r = r + 1
  total

bench_get_last_known : Int -> Int ->{} Int
let bench_get_last_known n reps =
  let xs = List.repeat n 65
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      total = total + Option.with_default 0 (List.get (n - 1) xs)
      i = i + 1
    r = r + 1
  total

bench_last : Int -> Int ->{} Int
let bench_last n reps =
  let xs = List.repeat n 65
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      total = total + Option.with_default 0 (List.last xs)
      i = i + 1
    r = r + 1
  total

bench_get_len_sub_1 : Int -> Int ->{} Int
let bench_get_len_sub_1 n reps =
  let xs = List.repeat n 65
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      total = total + Option.with_default 0 (List.get (List.length xs - 1) xs)
      i = i + 1
    r = r + 1
  total

run : Int -> Int -> Int ->{} Int
let run variant n reps =
  let xs = List.repeat n 65
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      if variant == 0 then
        total = total + Option.with_default 0 (List.get 0 xs)
      else if variant == 1 then
        total = total + Option.with_default 0 (List.head xs)
      else if variant == 2 then
        total = total + Option.with_default 0 (List.get (n - 1) xs)
      else if variant == 3 then
        total = total + Option.with_default 0 (List.last xs)
      else if variant == 4 then
        total = total + Option.with_default 0 (List.get (List.length xs - 1) xs)
      else if variant == 5 then
        total = total + (xs |> List.head |> Option.with_default 0)
      else if variant == 6 then
        total = total + (xs |> List.last |> Option.with_default 0)
      else if variant == 7 then
        match List.head xs with
        | Some v -> total = total + v
        | None -> ()
      else if variant == 8 then
        match List.last xs with
        | Some v -> total = total + v
        | None -> ()
      else if variant == 9 then
        total = total + first_or 0 xs
      else
        total = total + last_or 0 xs
      i = i + 1
    r = r + 1
  total
";

const EDGE_SRC: &str = r#"
module ListHeadLast.Edge exposing (
  slices_and_boundaries,
  heap_and_consumers,
  strict_single_eval,
  shadowing_and_escaping,
)

import List
import Option
import Ref
import String

slices_and_boundaries : Int -> String
let slices_and_boundaries n =
  let xs = List.range 10 (10 + n)
  let empty : List Int = []
  let single = [42]
  let s_take = List.take 5 xs
  let s_drop = List.drop 3 xs
  let s_slice = List.slice 2 8 xs
  let s_tr = List.take_right 4 xs
  let s_dr = List.drop_right 3 xs
  let s_nested = List.drop 1 (List.take 7 (List.drop 2 xs))
  let s_one = List.slice 4 5 xs
  let s_empty = List.drop n xs
  let check_pair ys =
    let h = Option.with_default (-1) (List.head ys)
    let l = Option.with_default (-1) (List.last ys)
    let g = Option.with_default (-1) (List.get (List.length ys - 1) ys)
    show h ++ "/" ++ show l ++ "/" ++ show g
  String.join "," [
    check_pair xs,
    check_pair empty,
    check_pair single,
    check_pair s_take,
    check_pair s_drop,
    check_pair s_slice,
    check_pair s_tr,
    check_pair s_dr,
    check_pair s_nested,
    check_pair s_one,
    check_pair s_empty,
  ]

heap_and_consumers : Int -> String
let heap_and_consumers n =
  let words = List.map ("w" ++ show _1) (List.range 0 n)
  let recs = List.map ({ x = _1 * 3; label = "r" ++ show _1 }) (List.range 0 n)
  let nested = List.map ([_1, _1 + 10]) (List.range 0 n)
  let empty_words : List String = []
  let mut score = 0
  let mut out = ""
  let mut i = 0
  while i < n do
    let sub = List.slice i n words
    // Some v / None
    match List.head sub with
    | Some s ->
      score = score + String.length s
      if i == 0 || i == n - 1 then
        out = out ++ s
    | None -> score = score + 1
    // Some _ / None on owned heap list
    let owned = ["u" ++ show i, "v" ++ show (i + 1)]
    match List.last owned with
    | Some _ -> score = score + 2
    | None -> score = score + 3
    // None / Some v on List Record
    match List.last (List.take (i + 1) recs) with
    | None -> score = score + 5
    | Some item -> score = score + item.x + String.length item.label
    // None / Some _ on List (List Int)
    match List.head (List.drop i nested) with
    | None -> score = score + 7
    | Some _ -> score = score + 11
    // Wildcard fallbacks on empty list
    match List.head empty_words with
    | Some _ -> score = score + 13
    | _ -> score = score + 17
    match List.last empty_words with
    | None -> score = score + 19
    | _ -> score = score + 23
    // Pipe with heap default
    let fb = "fb" ++ show i
    let chosen = ["ok" ++ show i, "end" ++ show i] |> List.last |> Option.with_default fb
    score = score + String.length chosen
    i = i + 1
  out ++ ":" ++ show score

strict_single_eval : () ->{State} String
let strict_single_eval () =
  let log = Ref.make ""
  let push tag v =
    Ref.set log (Ref.get log ++ tag ++ ";")
    v
  // 1. Eager fallback + single evaluation of nontrivial source in Option.with_default
  let a = Option.with_default (push "def1" 99) (List.head (push "src1" [10, 20]))
  let b = Option.with_default (push "def2" 99) (List.last (push "src2" [10, 20, 30]))
  let c = Option.with_default (push "def3" 99) (List.last (push "src3" []))
  // 2. Piped evaluation order: source first, then default
  let d = (push "src4" [40, 50]) |> List.head |> Option.with_default (push "def4" 88)
  let e = (push "src5" [60, 70, 80]) |> List.last |> Option.with_default (push "def5" 88)
  // 3. Direct match on nontrivial source evaluates source strictly once
  let f =
    match List.last (push "src6" [1, 2, 3]) with
    | Some v -> v
    | None -> 0
  Ref.get log ++ show (a + b + c + d + e + f)

shadowing_and_escaping : () -> String
let shadowing_and_escaping () =
  let head xs = Some (List.length xs + 100)
  let last xs = Some (List.length xs + 200)
  let s1 = Option.with_default 0 (head [1, 2, 3])
  let s2 = Option.with_default 0 (last [1, 2, 3])
  // Escaping and multiply used Options from List.head / List.last stay intact
  let xs = [7, 8, 9]
  let oh = List.head xs
  let ol = List.last xs
  let pair = (oh, ol)
  let r1 = Option.with_default 0 oh + Option.with_default 0 ol
  let r2 =
    match pair with
    | (Some x, Some y) -> x * 10 + y
    | _ -> 0
  // First-class passing of List.head / List.last
  let opts = List.map List.last [[1, 2], [], [5]]
  let r3 =
    List.fold_left (fun acc o -> acc + Option.with_default 100 o) 0 opts
  show s1 ++ ":" ++ show s2 ++ ":" ++ show r1 ++ ":" ++ show r2 ++ ":" ++ show r3
"#;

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

type EdgeCase<'a> = (Name, fn() -> Vec<Value>, Option<&'a str>);

#[test]
fn slices_heap_strict_eval_and_shadowing_match_reference() {
    let e1 = Name::new("ListHeadLast.Edge", "slices_and_boundaries");
    let e2 = Name::new("ListHeadLast.Edge", "heap_and_consumers");
    let e3 = Name::new("ListHeadLast.Edge", "strict_single_eval");
    let e4 = Name::new("ListHeadLast.Edge", "shadowing_and_escaping");
    let program = lower_source(EDGE_SRC, &[e1.clone(), e2.clone(), e3.clone(), e4.clone()]);

    // Independent expected values for slices_and_boundaries(10):
    // xs=[10..19], empty=[], single=[42], take 5=[10..14], drop 3=[13..19],
    // slice 2 8=[12..17], take_right 4=[16..19], drop_right 3=[10..16],
    // nested=drop 1 (take 7 (drop 2 [10..19])) = [13..18],
    // one=[14], empty_slice=[]
    let expected_slices = "\"10/19/19,-1/-1/-1,42/42/42,10/14/14,13/19/19,12/17/17,16/19/19,10/16/16,13/18/18,14/14/14,-1/-1/-1\"";
    let expected_strict = "\"def1;src1;def2;src2;def3;src3;src4;def4;src5;def5;src6;262\"";
    let expected_shadow = "\"103:203:16:79:107\"";

    let cases: [EdgeCase<'_>; 4] = [
        (e1, || vec![Value::Int(10)], Some(expected_slices)),
        (e2, || vec![Value::Int(12)], None),
        (e3, || vec![Value::Unit], Some(expected_strict)),
        (e4, || vec![Value::Unit], Some(expected_shadow)),
    ];

    for (entry, mk_args, expected_opt) in cases {
        let ref_out = run_ref(&program, &entry, mk_args());
        if let Some(exp) = expected_opt {
            assert_eq!(
                ref_out, exp,
                "independent expectation mismatch on {entry:?}"
            );
        }
        let prep_t1 = engine::prepare(&program, &entry).expect("prepare T1");
        let (t1_out, ..) = run_t1(&prep_t1, mk_args());
        assert_eq!(t1_out, ref_out, "T1 mismatch on {entry:?}");

        let prep_t2 = native::prepare(&program, &entry).expect("prepare T2");
        let (t2_out, ..) = run_t2(&prep_t2, mk_args());
        assert_eq!(t2_out, ref_out, "T2 mismatch on {entry:?}");
    }
}

#[test]
fn list_head_and_last_zero_per_read_alloc_and_frame_on_t1_and_t2() {
    let entry = Name::new("ListHeadLast.Bench", "run");
    let program = lower_source(BENCH_SRC, slice::from_ref(&entry));
    let prep_t1 = engine::prepare(&program, &entry).expect("prepare T1");
    let prep_t2 = native::prepare(&program, &entry).expect("prepare T2");

    let n = 256_i32;
    let reps = 40_i32;
    let expected = (65 * i64::from(n) * i64::from(reps)).to_string();

    let mut t1_rows = Vec::new();
    let mut t2_rows = Vec::new();
    for variant in 0..=10_i32 {
        let (out1, d1, f1, a1, ms1) = run_t1(
            &prep_t1,
            vec![Value::Int(variant), Value::Int(n), Value::Int(reps)],
        );
        assert_eq!(out1, expected, "T1 variant={variant}");
        let (out2, c2, a2, ms2) = run_t2(
            &prep_t2,
            vec![Value::Int(variant), Value::Int(n), Value::Int(reps)],
        );
        assert_eq!(out2, expected, "T2 variant={variant}");
        eprintln!(
            "variant={variant:2} | T1 {ms1:.2}ms disp={d1} frames={f1} allocs={a1} | \
             T2 {ms2:.2}ms region_calls={} bailouts={} allocs={a2}",
            c2.region_calls, c2.region_bailouts
        );
        t1_rows.push((d1, f1, a1));
        t2_rows.push((c2, a2));
    }

    // Reference check on variant 0..=10 with smaller reps.
    for variant in 0..=10_i32 {
        let ref_out = run_ref(
            &program,
            &entry,
            vec![Value::Int(variant), Value::Int(16), Value::Int(2)],
        );
        assert_eq!(ref_out, (65 * 16 * 2).to_string());
    }

    let (_, base_frames, base_allocs) = t1_rows[0];
    let (ref_t2_counters, ref_t2_allocs) = &t2_rows[0];

    for variant in 1..=10_usize {
        let (_, f1, a1) = t1_rows[variant];
        assert_eq!(
            f1, base_frames,
            "variant={variant} pushed wrapper frames ({f1} vs control {base_frames})"
        );
        assert_eq!(
            a1, base_allocs,
            "variant={variant} allocated per read ({a1} vs control {base_allocs})"
        );

        let (c2, a2) = &t2_rows[variant];
        assert_eq!(
            c2.region_bailouts, 0,
            "variant={variant} bailed out on T2 ({c2:?})"
        );
        assert_eq!(
            c2.region_calls, ref_t2_counters.region_calls,
            "variant={variant} T2 region_calls diverged ({} vs {})",
            c2.region_calls, ref_t2_counters.region_calls
        );
        assert_eq!(
            *a2, *ref_t2_allocs,
            "variant={variant} T2 host allocs diverged ({a2} vs {ref_t2_allocs})"
        );
    }

    // Isolated per-form comparison matching the #2113 issue table.
    let isolated = [
        "bench_get_0",
        "bench_head",
        "bench_get_last_known",
        "bench_last",
        "bench_get_len_sub_1",
    ];
    let iso_names: Vec<Name> = isolated
        .iter()
        .map(|s| Name::new("ListHeadLast.Bench", s))
        .collect();
    let iso_prog = lower_source(BENCH_SRC, &iso_names);
    let mut iso_base = None;
    for (label, name) in isolated.iter().zip(&iso_names) {
        let p1 = engine::prepare(&iso_prog, name).expect("prepare iso T1");
        let p2 = native::prepare(&iso_prog, name).expect("prepare iso T2");
        let (o1, d1, f1, a1, ms1) = run_t1(&p1, vec![Value::Int(n), Value::Int(reps)]);
        let (o2, c2, a2, ms2) = run_t2(&p2, vec![Value::Int(n), Value::Int(reps)]);
        assert_eq!(o1, expected, "iso T1 {label}");
        assert_eq!(o2, expected, "iso T2 {label}");
        eprintln!(
            "iso {label:20} | T1 {ms1:.2}ms disp={d1} frames={f1} allocs={a1} | \
             T2 {ms2:.2}ms region_calls={} bailouts={} allocs={a2}",
            c2.region_calls, c2.region_bailouts
        );
        let (bf, ba, bc2, ba2) = *iso_base.get_or_insert((f1, a1, c2.region_calls, a2));
        assert_eq!(f1, bf, "iso {label} frames");
        assert_eq!(a1, ba, "iso {label} allocs");
        assert_eq!(c2.region_bailouts, 0, "iso {label} T2 bailouts");
        assert_eq!(c2.region_calls, bc2, "iso {label} T2 region_calls");
        assert_eq!(a2, ba2, "iso {label} T2 allocs");
    }
}

#[test]
fn session_hotswap_of_head_and_last_wrapper_takes_effect() {
    let src_v1 = r"
module SwapHeadLast exposing (pick, run)
import List
import Option
pick : List Int -> Int
let pick xs = Option.with_default 0 (List.head xs) + Option.with_default 0 (List.last xs)
run : Int
let run = pick [10, 20, 30]
";
    let src_v2 = r"
module SwapHeadLast exposing (pick, run)
import List
import Option
pick : List Int -> Int
let pick xs = Option.with_default 0 (List.head xs) + Option.with_default 0 (List.last xs) + 100
run : Int
let run = pick [10, 20, 30]
";
    let pick_name = Name::new("SwapHeadLast", "pick");
    let run_name = Name::new("SwapHeadLast", "run");
    let prog_v1 = lower_source(src_v1, &[run_name.clone(), pick_name.clone()]);
    let prog_v2 = lower_source(src_v2, slice::from_ref(&pick_name));

    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    assert_eq!(
        session.eval_declarations(
            &prog_v1,
            "SwapHeadLast",
            slice::from_ref(&pick_name),
            None,
            None
        ),
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );
    let task = session
        .start_step_existing(&run_name, ExecutionTier::Engine)
        .expect("start run");
    assert!(matches!(
        session.step_eval(task, 1).expect("pause before CallDirect"),
        StepEvalOutcome::Running { .. }
    ));
    session
        .swap_definitions(SwapDefinitionsRequest::new(
            prog_v2,
            vec![SwapBinding {
                name: pick_name,
                new_scheme: None,
            }],
        ))
        .expect("hot-swap pick");
    assert_eq!(
        session.finish_step_eval(task).expect("finish run"),
        EvalOutcome::Value {
            rendered: "140".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}
