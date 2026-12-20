//! Regression, semantic parity, and measurement tests for `#2115`:
//! fusing `Option.map`, `Option.filter`, `Option.bind`, `Option.is_some`, and
//! `Option.is_none` into immediate `Option` consumers on VM T1 and T2.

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
module OptChain.Bench exposing (
  map_default_mixed,
  control_match_mixed,
  map_match_hits,
  map_default_misses,
  filter_default_hits,
  filter_default_mixed,
  bind_default_hits,
  bind_default_none,
  is_some_mixed,
  is_none_mixed,
  pipe_chain_mixed,
)

import List
import Option

bump : Int -> Option Int
let bump x = if x > 0 then Some (x + 1) else None

map_default_mixed : Int -> Int ->{} Int
let map_default_mixed n reps =
  let xs = List.repeat n 63
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      total = total + Option.with_default 66 (Option.map (+ 1) (List.get (i * 2) xs))
      i = i + 1
    r = r + 1
  total

control_match_mixed : Int -> Int ->{} Int
let control_match_mixed n reps =
  let xs = List.repeat n 63
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match List.get (i * 2) xs with
      | Some v -> total = total + (v + 1)
      | None -> total = total + 66
      i = i + 1
    r = r + 1
  total

map_match_hits : Int -> Int ->{} Int
let map_match_hits n reps =
  let xs = List.repeat n 64
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match Option.map (+ 1) (List.get i xs) with
      | Some v -> total = total + v
      | None -> ()
      i = i + 1
    r = r + 1
  total

map_default_misses : Int -> Int ->{} Int
let map_default_misses n reps =
  let xs = List.repeat n 63
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      total = total + Option.with_default 66 (Option.map (+ 1) (List.get (i + n) xs))
      i = i + 1
    r = r + 1
  total

filter_default_hits : Int -> Int ->{} Int
let filter_default_hits n reps =
  let xs = List.repeat n 65
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      total = total + Option.with_default 66 (Option.filter (> 0) (List.get i xs))
      i = i + 1
    r = r + 1
  total

filter_default_mixed : Int -> Int ->{} Int
let filter_default_mixed n reps =
  let xs = List.range 0 n
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      total = total + Option.with_default 66 (Option.filter (_ % 2 == 0) (List.get i xs))
      i = i + 1
    r = r + 1
  total

bind_default_hits : Int -> Int ->{} Int
let bind_default_hits n reps =
  let xs = List.repeat n 64
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      total = total + Option.with_default 66 (Option.bind bump (List.get i xs))
      i = i + 1
    r = r + 1
  total

bind_default_none : Int -> Int ->{} Int
let bind_default_none n reps =
  let xs = List.repeat n 0
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      total = total + Option.with_default 66 (Option.bind bump (List.get i xs))
      i = i + 1
    r = r + 1
  total

is_some_mixed : Int -> Int ->{} Int
let is_some_mixed n reps =
  let xs = List.repeat n 63
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      if Option.is_some (List.get (i * 2) xs) then total = total + 1
      i = i + 1
    r = r + 1
  total

is_none_mixed : Int -> Int ->{} Int
let is_none_mixed n reps =
  let xs = List.repeat n 63
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      if Option.is_none (List.get (i * 2) xs) then total = total + 1
      i = i + 1
    r = r + 1
  total

pipe_chain_mixed : Int -> Int ->{} Int
let pipe_chain_mixed n reps =
  let xs = List.repeat n 63
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      total = total + (List.get (i * 2) xs |> Option.map (+ 1) |> Option.filter (> 60) |> Option.with_default 66)
      i = i + 1
    r = r + 1
  total
";

const EDGE_SRC: &str = r#"
module OptChain.Edge exposing (
  eval_order_prefix_and_pipe,
  captures_and_heap_payloads,
  escaping_shared_and_shadowed,
  arm_orders_and_unknown_opt,
  competing_fail_prefix,
  competing_fail_pipe,
  competing_fail_filter,
)

import Fail
import Int
import List
import Option
import Ref
import String

type error Oops = Oops String

eval_order_prefix_and_pipe : Unit ->{State} String
let eval_order_prefix_and_pipe () =
  let log = Ref.make ""
  let push s = Ref.set log (Ref.get log ++ s)
  let mk_def tag =
    push ("D" ++ tag)
    99
  let mk_cb tag =
    push ("C" ++ tag)
    fun x ->
      if x < 0 then Some (Int.unsafe_div 1 0) else Some (x + 1)
  let mk_in tag v =
    push ("I" ++ tag)
    v
  let a = Option.with_default (mk_def "1") (Option.bind (mk_cb "1") (mk_in "1" (Some 10)))
  let b = Option.with_default (mk_def "2") (Option.bind (mk_cb "2") (mk_in "2" None))
  let c = mk_in "3" (Some 20) |> Option.bind (mk_cb "3") |> Option.with_default (mk_def "3")
  let d = mk_in "4" None |> Option.bind (mk_cb "4") |> Option.with_default (mk_def "4")
  let e = Option.with_default 42 (Option.map (fun x -> Int.unsafe_div 1 (x - x)) None)
  show a ++ "|" ++ show b ++ "|" ++ show c ++ "|" ++ show d ++ "|" ++ show e ++ "|" ++ Ref.get log

captures_and_heap_payloads : Unit -> String
let captures_and_heap_payloads () =
  let words = ["alpha", "b", "gamma"]
  let prefix = "pre:"
  let k = 100
  let a = Option.with_default "none" (Option.map (prefix ++) (List.get 0 words))
  let b = Option.with_default "none" (Option.map (prefix ++) (List.get 9 words))
  let c = Option.with_default "none" (Option.filter (fun s -> String.length s > 2) (List.get 0 words))
  let d = Option.with_default "none" (Option.filter (fun s -> String.length s > 2) (List.get 1 words))
  let e = Option.with_default "none" (Option.filter (fun s -> String.length s > 2) (List.get 9 words))
  let f = Option.with_default "none" (Option.bind (fun s -> if String.length s > 2 then Some (prefix ++ s) else None) (List.get 2 words))
  let g = Option.with_default "none" (Option.bind (fun s -> if String.length s > 2 then Some (prefix ++ s) else None) (List.get 1 words))
  let h = Option.with_default 0 (Option.map (+ k) (List.get 1 [5, 7]))
  a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d ++ "|" ++ e ++ "|" ++ f ++ "|" ++ g ++ "|" ++ show h

keep_opt : Int -> List Int -> Option Int
let keep_opt i xs = Option.map (+ 1) (List.get i xs)

escaping_shared_and_shadowed : Unit -> String
let escaping_shared_and_shadowed () =
  let xs = [10, 20]
  let e1 = keep_opt 0 xs
  let shared = Option.map (+ 5) (List.get 1 xs)
  let s1 = Option.with_default 0 shared
  let s2 = match shared with | Some v -> v | None -> -1
  let map _ _ = Some 777
  let with_default _ _ = 888
  let sh1 = Option.with_default 0 (map (+ 1) (List.get 0 xs))
  let sh2 = with_default 0 (Option.map (+ 1) (List.get 0 xs))
  show (Option.with_default 0 e1) ++ "|" ++ show s1 ++ "|" ++ show s2 ++ "|" ++ show sh1 ++ "|" ++ show sh2

consume_unknown : Option String -> String
let consume_unknown opt =
  let a = match Option.map (++ "!") opt with | None -> "N" | Some v -> "[" ++ v ++ "]"
  let b = match Option.filter (fun s -> String.length s > 1) opt with | Some _ -> "Y" | None -> "N"
  let c = match Option.bind (fun s -> Some (s ++ "?")) opt with | Some v -> v | _ -> "W"
  a ++ "/" ++ b ++ "/" ++ c

arm_orders_and_unknown_opt : Unit -> String
let arm_orders_and_unknown_opt () =
  let s = consume_unknown (Some "hi")
  let t = consume_unknown (Some "x")
  let n = consume_unknown None
  let is1 = if Option.is_some (Option.map (+ 1) (List.get 0 [1])) then "T" else "F"
  let is2 = if Option.is_none (Option.filter (> 10) (List.get 0 [1])) then "T" else "F"
  s ++ "|" ++ t ++ "|" ++ n ++ "|" ++ is1 ++ "|" ++ is2

competing_fail_prefix : Unit ->{} String
let competing_fail_prefix () =
  let p1 =
    try
      let v : Int = Option.with_default (Fail.fail (Oops "def")) (Option.bind (Fail.fail (Oops "cb")) (Fail.fail (Oops "in")))
      show v
    with
    | Oops msg -> msg
  let p2 =
    try
      let v : Int = Fail.fail (Oops "in") |> Option.bind (Fail.fail (Oops "cb")) |> Option.with_default (Fail.fail (Oops "def"))
      show v
    with
    | Oops msg -> msg
  let p3 =
    try
      let v = None |> Option.map (fun x -> Int.unsafe_div 1 (x - x)) |> Option.with_default (Fail.fail (Oops "def"))
      show v
    with
    | Oops msg -> msg
  p1 ++ "|" ++ p2 ++ "|" ++ p3

fail_def_int : Unit -> Int
let fail_def_int () = Int.unsafe_div 2 0

competing_fail_pipe : Unit ->{} Int
let competing_fail_pipe () =
  let fail_cb x = Int.unsafe_div 1 (x - x)
  Some 5 |> Option.map fail_cb |> Option.with_default (fail_def_int ())

competing_fail_filter : Unit ->{} String
let competing_fail_filter () =
  let words = ["owned-string"]
  Option.with_default "fallback" (Option.filter (fun s -> Int.unsafe_div (String.length s) 0 > 0) (List.get 0 words))
"#;

#[derive(Debug, PartialEq, Eq)]
enum RunOut {
    Val(String),
    Failed(String),
    OutOfFuel,
    Fault(String),
}

fn classify(heap: &Heap, outcome: &ProgramOutcome) -> RunOut {
    match outcome {
        ProgramOutcome::Returned(v) => RunOut::Val(render_value(heap, v).expect("render")),
        ProgramOutcome::Failed(cause) => RunOut::Failed(format!("{:?}", heap.cause_error(cause))),
        ProgramOutcome::Fault(Error::OutOfFuel) => RunOut::OutOfFuel,
        ProgramOutcome::Fault(err) => RunOut::Fault(format!("{err:?}")),
        other @ ProgramOutcome::Raised(_) => panic!("unexpected outcome: {other:?}"),
    }
}

fn run_ref(program: &Program, entry: &Name, args: Vec<Value>, fuel: u64) -> RunOut {
    let mut heap = Heap::new();
    let rep = reference::execute_program_outcome(&mut heap, program, entry, args, fuel);
    let out = classify(&heap, &rep.outcome);
    let _ = rep.outcome.release(&mut heap);
    heap.finish().expect("reference heap zero leaks");
    out
}

const FUEL: u64 = 50_000_000;
const EFUEL: u64 = 500_000;

fn run_t1(prepared: &Prepared, args: Vec<Value>, fuel: u64) -> (RunOut, u64, u64, u64) {
    let mut heap = Heap::new();
    let (rep, m) = engine::execute_prepared_outcome_measured(
        &mut heap,
        prepared,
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

fn run_t2(
    p: &native::Prepared,
    args: Vec<Value>,
    fuel: u64,
) -> (RunOut, native::ExecutionCounters) {
    let mut h = Heap::new();
    let nat = native::execute_prepared_with_region_hook(
        &mut h,
        p,
        args,
        fuel,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let out = classify(&h, &nat.report.outcome);
    let _ = nat.report.outcome.release(&mut h);
    h.finish().expect("T2 zero leaks");
    (out, nat.counters)
}

fn ints(a: i32, b: i32) -> Vec<Value> {
    vec![Value::Int(a), Value::Int(b)]
}

fn bname(s: &str) -> Name {
    Name::new("OptChain.Bench", s)
}

fn ename(s: &str) -> Name {
    Name::new("OptChain.Edge", s)
}

fn total_instrs(p: &Prepared) -> usize {
    p.functions.iter().map(|f| f.instructions.len()).sum()
}

#[test]
fn option_chain_edge_cases_and_competing_failures_match_reference() {
    let ok_cases: &[(&str, &str)] = &[
        (
            "eval_order_prefix_and_pipe",
            "\"11|99|21|99|42|D1C1I1D2C2I2I3C3D3I4C4D4\"",
        ),
        (
            "captures_and_heap_payloads",
            "\"pre:alpha|none|alpha|none|none|pre:gamma|none|107\"",
        ),
        ("escaping_shared_and_shadowed", "\"11|25|25|777|888\""),
        (
            "arm_orders_and_unknown_opt",
            "\"[hi!]/Y/hi?|[x!]/N/x?|N/N/W|T|T\"",
        ),
        ("competing_fail_prefix", "\"def|in|def\""),
    ];
    let fail_cases = ["competing_fail_pipe", "competing_fail_filter"];
    let entries: Vec<Name> = ok_cases
        .iter()
        .map(|(n, _)| ename(n))
        .chain(fail_cases.iter().map(|n| ename(n)))
        .collect();
    let program = lower_source(EDGE_SRC, &entries);

    for &(name, expected) in ok_cases {
        let e = ename(name);
        let prep = engine::prepare(&program, &e).expect("prepare");
        verify_bytecode(&prep).expect("verify");
        let nat = native::prepare(&program, &e).expect("native");
        let exp = RunOut::Val(expected.to_owned());
        assert_eq!(
            run_ref(&program, &e, vec![Value::Unit], EFUEL),
            exp,
            "{name}"
        );
        assert_eq!(run_t1(&prep, vec![Value::Unit], EFUEL).0, exp, "{name} T1");
        let (t2_out, t2_c) = run_t2(&nat, vec![Value::Unit], EFUEL);
        assert_eq!(t2_out, exp, "{name} T2");
        if name != "eval_order_prefix_and_pipe" && name != "competing_fail_prefix" {
            assert_eq!(t2_c.region_bailouts, 0, "{name}: bailout {t2_c:?}");
        }
    }

    for name in fail_cases {
        let e = ename(name);
        let prep = engine::prepare(&program, &e).expect("prepare");
        verify_bytecode(&prep).expect("verify");
        let nat = native::prepare(&program, &e).expect("native");
        let ref_out = run_ref(&program, &e, vec![Value::Unit], EFUEL);
        assert!(matches!(ref_out, RunOut::Failed(_) | RunOut::Fault(_)));
        assert_eq!(run_t1(&prep, vec![Value::Unit], EFUEL).0, ref_out, "{name}");
        assert_eq!(run_t2(&nat, vec![Value::Unit], EFUEL).0, ref_out, "{name}");
    }
}

const BENCH_NAMES: &[(&str, &str)] = &[
    ("map_default_mixed", "665600"),
    ("control_match_mixed", "665600"),
    ("map_match_hits", "665600"),
    ("map_default_misses", "675840"),
    ("filter_default_hits", "665600"),
    ("filter_default_mixed", "988160"),
    ("bind_default_hits", "665600"),
    ("bind_default_none", "675840"),
    ("is_some_mixed", "5120"),
    ("is_none_mixed", "5120"),
    ("pipe_chain_mixed", "665600"),
];

#[test]
fn option_chain_fusion_removes_allocations_and_frames_on_admitted_paths() {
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
        let (_, _, fa0, ff0) = run_t1(&fused, ints(256, 0), FUEL);
        let (u_out, _, ua, _) = run_t1(&unfused, ints(256, 40), FUEL);
        let (_, _, ua0, _) = run_t1(&unfused, ints(256, 0), FUEL);
        let (t2_out, tc) = run_t2(&nat, ints(256, 40), FUEL);

        let exp = RunOut::Val(expected.to_owned());
        assert_eq!(f_out, exp, "{name}: T1 fused");
        assert_eq!(u_out, exp, "{name}: T1 unfused");
        assert_eq!(t2_out, exp, "{name}: T2");
        assert_eq!(tc.region_bailouts, 0, "{name}: T2 bailout {tc:?}");
        assert!(tc.region_calls >= 1, "{name}: T2 region_calls");

        let net_a = fa.saturating_sub(fa0);
        let net_f = ff.saturating_sub(ff0);
        let unfused_allocs = ua.saturating_sub(ua0);
        assert_eq!(
            net_a, 0,
            "{name}: allocs={net_a} (unfused={unfused_allocs}, d={fd})"
        );
        assert_eq!(net_f, 40, "{name}: frames={net_f}");
    }
}

#[test]
fn option_chain_fuel_exhaustion_leaves_zero_leaks() {
    let names = ["eval_order_prefix_and_pipe", "captures_and_heap_payloads"];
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
#[ignore = "opt-in measurement harness for #2115 before/after table"]
#[expect(clippy::cast_precision_loss, reason = "benchmark averages in f64")]
fn measure_option_chain_fusion_t1_and_t2() {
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
        let mut tc = native::ExecutionCounters::default();
        let t2_ns = median_ns(reads, || {
            tc = run_t2(&nat_f, ints(n, reps), FUEL).1;
        });
        eprintln!(
            "{name:22} | bc:{}->{} | unf: d={:.1} a={:.2} f={:.2} {:.0}ns | fus: d={:.1} a={:.2} f={:.2} {:.0}ns | T2: {:.0}ns (r={},b={})",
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
            t2_ns,
            tc.region_calls,
            tc.region_bailouts,
        );
    }
}
