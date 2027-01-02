//! Tests and benchmarks for `#2119`: fusing `Result.map` into an immediate `Ok`/`Err` match.

#[path = "result_map_fused/escaped.rs"]
mod escaped;
#[path = "native_regions_support/mod.rs"]
mod support;

use std::time::Instant;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::engine::opcode::PrepareOpts;
use flick_vm::engine::{self, Prepared};
use flick_vm::reference::{self, Error, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::verify_bytecode;
use flick_vm::session::render_value;

use support::lower_source;

const BENCH_SRC: &str = r"
module ResMap.Bench exposing (
  map_match_mixed,
  control_match_mixed,
  map_match_err_first,
  map_match_all_ok,
  map_match_all_err,
  map_match_unused_ok,
  map_match_unused_err,
  map_match_unused_both,
  map_match_pipe_mixed,
  map_escaped_mixed,
)

import Result

choose : Int -> Result Int Int
let choose i = if i % 2 == 0 then Ok 63 else Err 66

choose_ok : Int -> Result Int Int
let choose_ok i = Ok (63 + (i % 1))

choose_err : Int -> Result Int Int
let choose_err i = Err (66 + (i % 1))

map_match_mixed : Int -> Int ->{} Int
let map_match_mixed n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match Result.map (+ 1) (choose i) with
      | Ok v -> total = total + v
      | Err e -> total = total + e
      i = i + 1
    r = r + 1
  total

control_match_mixed : Int -> Int ->{} Int
let control_match_mixed n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match choose i with
      | Ok v -> total = total + (v + 1)
      | Err e -> total = total + e
      i = i + 1
    r = r + 1
  total

map_match_err_first : Int -> Int ->{} Int
let map_match_err_first n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match Result.map (+ 1) (choose i) with
      | Err e -> total = total + e
      | Ok v -> total = total + v
      i = i + 1
    r = r + 1
  total

map_match_all_ok : Int -> Int ->{} Int
let map_match_all_ok n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match Result.map (+ 1) (choose_ok i) with
      | Ok v -> total = total + v
      | Err e -> total = total + e
      i = i + 1
    r = r + 1
  total

map_match_all_err : Int -> Int ->{} Int
let map_match_all_err n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match Result.map (+ 1) (choose_err i) with
      | Ok v -> total = total + v
      | Err e -> total = total + e
      i = i + 1
    r = r + 1
  total

map_match_unused_ok : Int -> Int ->{} Int
let map_match_unused_ok n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match Result.map (+ 1) (choose i) with
      | Ok _ -> total = total + 64
      | Err e -> total = total + e
      i = i + 1
    r = r + 1
  total

map_match_unused_err : Int -> Int ->{} Int
let map_match_unused_err n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match Result.map (+ 1) (choose i) with
      | Ok v -> total = total + v
      | Err _ -> total = total + 66
      i = i + 1
    r = r + 1
  total

map_match_unused_both : Int -> Int ->{} Int
let map_match_unused_both n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match Result.map (+ 1) (choose i) with
      | Ok _ -> total = total + 64
      | Err _ -> total = total + 66
      i = i + 1
    r = r + 1
  total

map_match_pipe_mixed : Int -> Int ->{} Int
let map_match_pipe_mixed n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match choose i |> Result.map (+ 1) with
      | Ok v -> total = total + v
      | Err e -> total = total + e
      i = i + 1
    r = r + 1
  total

consume_res : Result Int Int -> Int
let consume_res res =
  match res with
  | Ok v -> v
  | Err e -> e

map_escaped_mixed : Int -> Int ->{} Int
let map_escaped_mixed n reps =
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      let mapped = Result.map (+ 1) (choose i)
      total = total + consume_res mapped
      i = i + 1
    r = r + 1
  total
";

const EDGE_SRC: &str = r#"
module ResMap.Edges exposing (
  eval_order_prefix_and_pipe,
  owned_heap_err_and_ok_payloads,
  captures_and_shadowing,
  failing_cb_on_err_is_not_called,
  failing_cb_on_ok_fails,
  failing_input_skips_cb,
  escaped_result_preserved,
)

import Int
import List
import Ref
import Result

type alias ErrBox = { tag : String; items : List Int }

eval_order_prefix_and_pipe : Unit ->{State} String
let eval_order_prefix_and_pipe () =
  let log = Ref.make ""
  let push s = Ref.set log (Ref.get log ++ s)
  let hit t out =
    push t
    out
  let mk label ok =
    push (label ++ ":")
    if ok then Ok 5 else Err 99
  let step x = if x < 0 then Int.unsafe_div 1 0 else x + 10
  let a = match Result.map step (mk "i1" true) with
    | Ok v -> hit "a1:" ("ok=" ++ show v)
    | Err e -> hit "e1:" ("err=" ++ show e)
  let b = match Result.map step (mk "i2" false) with
    | Err e -> hit "e2:" ("err=" ++ show e)
    | Ok v -> hit "a2:" ("ok=" ++ show v)
  let c = match mk "i3" true |> Result.map step with
    | Ok v -> hit "a3:" ("ok=" ++ show v)
    | Err e -> hit "e3:" ("err=" ++ show e)
  let d = match mk "i4" false |> Result.map step with
    | Ok v -> hit "a4:" ("ok=" ++ show v)
    | Err e -> hit "e4:" ("err=" ++ show e)
  Ref.get log ++ "|" ++ a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d

make_res_box : Int -> Result ErrBox (List Int)
let make_res_box i =
  if i % 2 == 0 then Ok [i, i + 1, i + 2]
  else Err { tag = "err-" ++ show i; items = [i * 10, i * 10 + 1] }

owned_heap_err_and_ok_payloads : Unit -> String
let owned_heap_err_and_ok_payloads () =
  let a =
    match Result.map (fun xs -> List.length xs + 100) (make_res_box 2) with
    | Ok n -> "ok:" ++ show n
    | Err eb -> "err:" ++ eb.tag ++ ":" ++ show (List.length eb.items)
  let b =
    match Result.map (fun xs -> List.length xs + 100) (make_res_box 3) with
    | Ok n -> "ok:" ++ show n
    | Err eb -> "err:" ++ eb.tag ++ ":" ++ show (List.length eb.items)
  let c =
    match Result.map (List.map (+ 1) _) (make_res_box 4) with
    | Ok _ -> "drop_ok"
    | Err eb -> eb.tag
  let d =
    match Result.map (List.map (+ 1) _) (make_res_box 5) with
    | Err _ -> "drop_err"
    | Ok xs -> show (List.length xs)
  let e =
    match Result.map List.length (make_res_box 7) with
    | Ok _ -> "w_ok"
    | _ -> "w_err"
  a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d ++ "|" ++ e

captures_and_shadowing : Unit -> String
let captures_and_shadowing () =
  let prefix = "cap-" ++ show 42
  let xs = [10, 20, 30]
  let ok_cap =
    match Result.map (fun n -> prefix ++ ":" ++ show (n + List.length xs)) (Ok 7) with
    | Ok s -> s
    | Err e -> e
  let err_cap =
    match Result.map (fun n -> prefix ++ ":" ++ show (n + List.length xs)) (Err "boom") with
    | Err e -> e
    | Ok s -> s
  let bias = List.length xs
  let map f r =
    match r with
    | Ok x -> Ok (f (x + bias))
    | Err e -> Err (e + 50)
  let s_ok =
    match map (+ 1) (Ok 5) with
    | Ok v -> show v
    | Err e -> "e" ++ show e
  let s_err =
    match map (+ 1) (Err 7) with
    | Ok v -> show v
    | Err e -> "e" ++ show e
  ok_cap ++ "|" ++ err_cap ++ "|" ++ s_ok ++ "|" ++ s_err

failing_cb_on_err_is_not_called : Unit -> Int
let failing_cb_on_err_is_not_called () =
  let bad x = Int.unsafe_div 1 (x - x)
  match Result.map bad (Err 42) with
  | Ok v -> v
  | Err e -> e

failing_cb_on_ok_fails : Unit -> Int
let failing_cb_on_ok_fails () =
  let bad x = Int.unsafe_div 1 (x - x)
  match Result.map bad (Ok 7) with
  | Ok v -> v
  | Err e -> e

mk_failing_res : Unit -> Result Int Int
let mk_failing_res () =
  let z = Int.unsafe_div 1 0
  if z > 0 then Ok z else Err z

failing_input_skips_cb : Unit -> Int
let failing_input_skips_cb () =
  let bad x = Int.unsafe_div 2 (x - x)
  match Result.map bad (mk_failing_res ()) with
  | Ok v -> v
  | Err e -> e

escaped_result_preserved : Unit -> String
let escaped_result_preserved () =
  let (a, b) = (Result.map (+ 10) (Ok 5), Result.map (+ 10) (Err "kept"))
  let sa =
    match a with
    | Ok v -> "ok=" ++ show v
    | Err e -> "err=" ++ e
  let sb =
    match b with
    | Ok v -> "ok=" ++ show v
    | Err e -> "err=" ++ e
  sa ++ "|" ++ sb
"#;

const FUEL: u64 = 50_000_000;
const EFUEL: u64 = 500_000;

#[derive(Debug, PartialEq, Eq)]
enum RunOut {
    Val(String),
    Failed(String),
    Fault(String),
    OutOfFuel,
}

fn bname(s: &str) -> Name {
    Name::new("ResMap.Bench", s)
}

fn ename(s: &str) -> Name {
    Name::new("ResMap.Edges", s)
}

fn ints(a: i32, b: i32) -> Vec<Value> {
    vec![Value::Int(a), Value::Int(b)]
}

fn total_instrs(p: &Prepared) -> usize {
    p.functions.iter().map(|f| f.instructions.len()).sum()
}

fn classify(heap: &Heap, outcome: &ProgramOutcome) -> RunOut {
    match outcome {
        ProgramOutcome::Returned(v) => RunOut::Val(render_value(heap, v).expect("render")),
        ProgramOutcome::Raised(v) => RunOut::Failed(render_value(heap, v).expect("render")),
        ProgramOutcome::Failed(c) => RunOut::Failed(format!("{:?}", heap.cause_error(c))),
        ProgramOutcome::Fault(Error::OutOfFuel) => RunOut::OutOfFuel,
        ProgramOutcome::Fault(err) => RunOut::Fault(format!("{err:?}")),
    }
}

fn run_ref(p: &Program, entry: &Name, args: Vec<Value>, fuel: u64) -> RunOut {
    let mut heap = Heap::new();
    let rep = reference::execute_program_outcome(&mut heap, p, entry, args, fuel);
    let out = classify(&heap, &rep.outcome);
    let _ = rep.outcome.release(&mut heap);
    heap.finish().expect("ref zero leaks");
    out
}

fn run_t1(prep: &Prepared, args: Vec<Value>, fuel: u64) -> (RunOut, u64, u64, u64) {
    let mut heap = Heap::new();
    let (rep, m) = engine::execute_prepared_outcome_measured(
        &mut heap,
        prep,
        args,
        fuel,
        HostMode::Deterministic,
    );
    let out = classify(&heap, &rep.outcome);
    let allocs = u64::try_from(heap.stats().allocations).expect("allocs");
    let _ = rep.outcome.release(&mut heap);
    heap.finish().expect("T1 zero leaks");
    (out, m.dispatches, allocs, m.frames)
}

fn run_t1_guard_fail(prep: &Prepared, args: Vec<Value>, fuel: u64) -> RunOut {
    let mut heap = Heap::new();
    let (rep, _) = engine::execute_prepared_outcome_with_guard_fail(
        &mut heap,
        prep,
        args,
        fuel,
        HostMode::Deterministic,
    );
    let out = classify(&heap, &rep.outcome);
    let _ = rep.outcome.release(&mut heap);
    heap.finish().expect("fallback zero leaks");
    out
}

fn run_t2(
    nat: &native::Prepared,
    args: Vec<Value>,
    fuel: u64,
) -> (RunOut, native::ExecutionCounters) {
    let mut heap = Heap::new();
    let res = native::execute_prepared_with_region_hook(
        &mut heap,
        nat,
        args,
        fuel,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let out = classify(&heap, &res.report.outcome);
    let _ = res.report.outcome.release(&mut heap);
    heap.finish().expect("T2 zero leaks");
    (out, res.counters)
}

fn assert_all_tiers(program: &Program, e: &Name, expected: &RunOut, label: &str) {
    let prep = engine::prepare(program, e).expect("prepare");
    verify_bytecode(&prep).expect("verify");
    let nat = native::prepare(program, e).expect("native");
    assert_eq!(
        &run_ref(program, e, vec![Value::Unit], EFUEL),
        expected,
        "{label} ref"
    );
    assert_eq!(
        &run_t1(&prep, vec![Value::Unit], EFUEL).0,
        expected,
        "{label} T1"
    );
    assert_eq!(
        &run_t1_guard_fail(&prep, vec![Value::Unit], EFUEL),
        expected,
        "{label} fb"
    );
    assert_eq!(
        &run_t2(&nat, vec![Value::Unit], EFUEL).0,
        expected,
        "{label} T2"
    );
}

#[test]
fn result_map_edge_semantics_ownership_and_fallback_match_reference() {
    let ok_cases: &[(&str, &str)] = &[
        (
            "eval_order_prefix_and_pipe",
            "\"i1:a1:i2:e2:i3:a3:i4:e4:|ok=15|err=99|ok=15|err=99\"",
        ),
        (
            "owned_heap_err_and_ok_payloads",
            "\"ok:103|err:err-3:2|drop_ok|drop_err|w_err\"",
        ),
        ("captures_and_shadowing", "\"cap-42:10|boom|9|e57\""),
        ("failing_cb_on_err_is_not_called", "42"),
        ("escaped_result_preserved", "\"ok=15|err=kept\""),
    ];
    let fail_cases = ["failing_cb_on_ok_fails", "failing_input_skips_cb"];
    let entries: Vec<Name> = ok_cases
        .iter()
        .map(|(n, _)| ename(n))
        .chain(fail_cases.iter().map(|n| ename(n)))
        .collect();
    let program = lower_source(EDGE_SRC, &entries);

    for &(name, expected) in ok_cases {
        assert_all_tiers(
            &program,
            &ename(name),
            &RunOut::Val(expected.to_owned()),
            name,
        );
    }
    for name in fail_cases {
        let e = ename(name);
        let ref_out = run_ref(&program, &e, vec![Value::Unit], EFUEL);
        assert!(matches!(ref_out, RunOut::Failed(_) | RunOut::Fault(_)));
        assert_all_tiers(&program, &e, &ref_out, name);
    }
}

const BENCH_NAMES: &[(&str, &str)] = &[
    ("map_match_mixed", "665600"),
    ("control_match_mixed", "665600"),
    ("map_match_err_first", "665600"),
    ("map_match_all_ok", "655360"),
    ("map_match_all_err", "675840"),
    ("map_match_unused_ok", "665600"),
    ("map_match_unused_err", "665600"),
    ("map_match_unused_both", "665600"),
    ("map_match_pipe_mixed", "665600"),
    ("map_escaped_mixed", "665600"),
];

#[test]
fn result_map_fusion_eliminates_mapped_wrapper_allocations_and_frames() {
    let entries: Vec<Name> = BENCH_NAMES.iter().map(|(n, _)| bname(n)).collect();
    let program = lower_source(BENCH_SRC, &entries);
    let no_adt = PrepareOpts {
        adt_fuse: false,
        ..PrepareOpts::all()
    };

    for &(name, expected) in BENCH_NAMES {
        let e = bname(name);
        let fused = engine::prepare(&program, &e).expect("fused");
        verify_bytecode(&fused).expect("verify fused");
        let unfused = engine::prepare_with_opts(&program, &e, None, no_adt).expect("unfused");
        let nat = native::prepare(&program, &e).expect("native");

        let (f_out, fd, fa, ff) = run_t1(&fused, ints(256, 40), FUEL);
        let (_, fd0, fa0, ff0) = run_t1(&fused, ints(256, 0), FUEL);
        let (u_out, ud, ua, uf) = run_t1(&unfused, ints(256, 40), FUEL);
        let (_, ud0, ua0, uf0) = run_t1(&unfused, ints(256, 0), FUEL);
        let (t2_out, tc) = run_t2(&nat, ints(256, 40), FUEL);

        let exp = RunOut::Val(expected.to_owned());
        assert_eq!(f_out, exp, "{name}: T1 fused");
        assert_eq!(u_out, exp, "{name}: T1 unfused");
        assert_eq!(t2_out, exp, "{name}: T2");
        assert_eq!(tc.region_bailouts, 0, "{name}: T2 bailouts {tc:?}");
        assert!(tc.region_calls >= 1, "{name}: T2 region_calls");

        let net_a = fa.saturating_sub(fa0);
        let net_f = ff.saturating_sub(ff0);
        let net_d = fd.saturating_sub(fd0);
        let unf_a = ua.saturating_sub(ua0);
        let unf_f = uf.saturating_sub(uf0);
        let unf_d = ud.saturating_sub(ud0);

        if name == "map_escaped_mixed" {
            assert_eq!(total_instrs(&fused), total_instrs(&unfused), "{name}: bc");
            assert_eq!(net_a, unf_a, "{name}: escaping allocs");
        } else if name != "control_match_mixed" {
            assert!(net_a < unf_a, "{name}: allocs {net_a} vs {unf_a}");
            assert!(net_f < unf_f, "{name}: frames {net_f} vs {unf_f}");
            assert!(net_d < unf_d, "{name}: dispatches {net_d} vs {unf_d}");
            if name == "map_match_all_ok" || name == "map_match_all_err" {
                assert_eq!(net_a, 0, "{name}: allocs={net_a} (unf={unf_a})");
                assert!(net_f <= 41, "{name}: frames={net_f} (unf={unf_f})");
            } else {
                // With #2119 + #2117, all wrapper allocs are eliminated (0 remain).
                assert_eq!(net_a, 0, "{name}: allocs={net_a} (unf={unf_a})");
                assert_eq!(net_f, 10280, "{name}: frames={net_f} (unf={unf_f})");
            }
        }
    }
}

#[test]
fn result_map_fuel_exhaustion_leaves_zero_leaks() {
    let names = [
        "eval_order_prefix_and_pipe",
        "owned_heap_err_and_ok_payloads",
        "captures_and_shadowing",
    ];
    let entries: Vec<Name> = names.iter().map(|n| ename(n)).collect();
    let program = lower_source(EDGE_SRC, &entries);
    for name in names {
        let e = ename(name);
        let prep = engine::prepare(&program, &e).expect("prepare");
        let nat = native::prepare(&program, &e).expect("native");
        let expected = run_ref(&program, &e, vec![Value::Unit], EFUEL);
        for b in (0..=300).step_by(7) {
            let t1 = run_t1(&prep, vec![Value::Unit], b).0;
            assert!(t1 == expected || t1 == RunOut::OutOfFuel, "{name} T1 b={b}");
            let t2 = run_t2(&nat, vec![Value::Unit], b).0;
            assert!(t2 == expected || t2 == RunOut::OutOfFuel, "{name} T2 b={b}");
        }
    }
}

#[expect(clippy::cast_precision_loss, reason = "benchmark average in ns")]
fn median_ns(reads: f64, mut f: impl FnMut()) -> f64 {
    let mut ts = Vec::with_capacity(5);
    for _ in 0..5 {
        let t0 = Instant::now();
        f();
        ts.push(t0.elapsed().as_nanos() as f64 / reads);
    }
    ts.sort_by(f64::total_cmp);
    ts[ts.len() / 2]
}

#[test]
#[ignore = "opt-in measurement harness for #2119 before/after table"]
#[expect(clippy::cast_precision_loss, reason = "benchmark averages in f64")]
fn measure_result_map_fusion_t1_and_t2() {
    let entries: Vec<Name> = BENCH_NAMES.iter().map(|(n, _)| bname(n)).collect();
    let program = lower_source(BENCH_SRC, &entries);
    let no_adt = PrepareOpts {
        adt_fuse: false,
        ..PrepareOpts::all()
    };
    let (n, reps, reads) = (256i32, 40i32, f64::from(256 * 40));

    for &(name, _) in BENCH_NAMES {
        let e = bname(name);
        let fused = engine::prepare(&program, &e).expect("fused");
        let unfused = engine::prepare_with_opts(&program, &e, None, no_adt).expect("unfused");
        let nat_f = native::prepare(&program, &e).expect("nat_f");

        let (_, ud, ua, uf) = run_t1(&unfused, ints(n, reps), FUEL);
        let (_, ud0, ua0, uf0) = run_t1(&unfused, ints(n, 0), FUEL);
        let (_, fd, fa, ff) = run_t1(&fused, ints(n, reps), FUEL);
        let (_, fd0, fa0, ff0) = run_t1(&fused, ints(n, 0), FUEL);

        let u_ns = median_ns(reads, || {
            let _ = run_t1(&unfused, ints(n, reps), FUEL);
        });
        let f_ns = median_ns(reads, || {
            let _ = run_t1(&fused, ints(n, reps), FUEL);
        });
        let mut tcf = native::ExecutionCounters::default();
        let t2f_ns = median_ns(reads, || {
            tcf = run_t2(&nat_f, ints(n, reps), FUEL).1;
        });
        eprintln!(
            "{name:22} | bc:{:4}->{:4} | unf: d={:5.1} a={:4.2} f={:4.2} {:5.0}ns | fus: d={:5.1} a={:4.2} f={:4.2} {:5.0}ns | T2: {:4.0}ns (r={},b={})",
            total_instrs(&unfused),
            total_instrs(&fused),
            (ud - ud0) as f64 / reads,
            (ua - ua0) as f64 / reads,
            (uf - uf0) as f64 / reads,
            u_ns,
            (fd - fd0) as f64 / reads,
            (fa - fa0) as f64 / reads,
            (ff - ff0) as f64 / reads,
            f_ns,
            t2f_ns,
            tcf.region_calls,
            tcf.region_bailouts,
        );
    }
}
