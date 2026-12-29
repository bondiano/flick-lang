//! Regression, semantic parity, and measurement tests for `#2116`:
//! fusing `HashMap.lookup` with immediate `Option` consumers (`HamtGetBranch`) on
//! canonical primitive-key maps while keeping custom witnesses, escaping
//! `Option` results, collisions, ownership, and fuel semantics exact.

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

const BENCH_SRC: &str = r#"
module HamtGet.Bench exposing (
  get_match_mixed,
  get_match_hits,
  get_default_hits,
  get_some_wild_hits,
  has_hits,
  string_keys_mixed,
  string_keys_presence,
)

import HashMap
import List
import Option

get_match_mixed : Int -> Int ->{} Int
let get_match_mixed n reps =
  let m = List.fold_left (HashMap.insert _2 64 _1) HashMap.empty (List.range 0 n)
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match HashMap.lookup (i * 2) m with
      | Some v -> total = total + v
      | None -> total = total + 66
      i = i + 1
    r = r + 1
  total

get_match_hits : Int -> Int ->{} Int
let get_match_hits n reps =
  let m = List.fold_left (HashMap.insert _2 65 _1) HashMap.empty (List.range 0 n)
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match HashMap.lookup i m with
      | Some v -> total = total + v
      | None -> total = total + 66
      i = i + 1
    r = r + 1
  total

get_default_hits : Int -> Int ->{} Int
let get_default_hits n reps =
  let m = List.fold_left (HashMap.insert _2 65 _1) HashMap.empty (List.range 0 n)
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      total = total + Option.with_default 66 (HashMap.lookup i m)
      i = i + 1
    r = r + 1
  total

get_some_wild_hits : Int -> Int ->{} Int
let get_some_wild_hits n reps =
  let m = List.fold_left (HashMap.insert _2 65 _1) HashMap.empty (List.range 0 n)
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match HashMap.lookup i m with
      | Some _ -> total = total + 65
      | None -> total = total + 66
      i = i + 1
    r = r + 1
  total

has_hits : Int -> Int ->{} Int
let has_hits n reps =
  let m = List.fold_left (HashMap.insert _2 65 _1) HashMap.empty (List.range 0 n)
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      if HashMap.has i m then total = total + 65 else total = total + 66
      i = i + 1
    r = r + 1
  total

skey : Int -> String
let skey i = "key-" ++ show i

string_keys_mixed : Int -> Int ->{} Int
let string_keys_mixed n reps =
  let m = List.fold_left (fun acc i -> HashMap.insert (skey i) i acc) HashMap.empty (List.range 0 n)
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      total = total + Option.with_default 0 (HashMap.lookup (skey (i * 3)) m)
      i = i + 1
    r = r + 1
  total

string_keys_presence : Int -> Int ->{} Int
let string_keys_presence n reps =
  let m =
    List.fold_left
      (fun acc i -> HashMap.insert i ("payload-" ++ show i) acc)
      HashMap.empty
      (List.range 0 n)
  let mut total = 0
  let mut r = 0
  let mut i = 0
  while r < reps do
    i = 0
    while i < n do
      match HashMap.lookup i m with
      | Some _ -> total = total + 65
      | None -> total = total + 66
      i = i + 1
    r = r + 1
  total
"#;

const EDGE_SRC: &str = r#"
module HamtGet.Edge exposing (
  empty_misses_and_shared,
  heap_values_and_presence,
  custom_witness_collisions,
  escaping_shadowed_and_arms,
  eval_order_and_pipe,
)

import EqHash
import HashMap
import List
import Option
import Ref

empty_misses_and_shared : Unit -> String
let empty_misses_and_shared () =
  let empty_m : HashMap.HashMap EqHash.Canonical Int Int = HashMap.empty
  let a =
    match HashMap.lookup 1 empty_m with
    | Some v -> v + 1
    | None -> 99
  let m0 = HashMap.insert 1 10 (HashMap.insert 2 20 empty_m)
  let m1 = HashMap.insert 2 200 m0
  let b = Option.with_default 0 (HashMap.lookup 2 m0)
  let c = Option.with_default 0 (HashMap.lookup 2 m1)
  let d = Option.with_default 77 (HashMap.lookup 3 m1)
  show a ++ "|" ++ show b ++ "|" ++ show c ++ "|" ++ show d

heap_values_and_presence : Unit -> String
let heap_values_and_presence () =
  let m =
    List.fold_left
      (fun acc i -> HashMap.insert ("k" ++ show i) ("val:" ++ show (i * 10)) acc)
      HashMap.empty
      (List.range 0 12)
  let a =
    match HashMap.lookup "k5" m with
    | Some s -> "[" ++ s ++ "]"
    | None -> "none"
  let b =
    match HashMap.lookup "k99" m with
    | Some s -> "[" ++ s ++ "]"
    | None -> "miss"
  let c =
    match HashMap.lookup "k7" m with
    | Some _ -> "present"
    | None -> "absent"
  let d = Option.with_default "def" (HashMap.lookup "k11" m)
  let e = Option.with_default "def" (HashMap.lookup "nope" m)
  a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d ++ "|" ++ e

custom_witness_collisions : Unit -> String
let custom_witness_collisions () =
  EqHash.with (fun a b -> a % 10 == b % 10) (fun _ -> 42) (fun w ->
    let m0 = HashMap.with w
    let m1 = HashMap.insert 1 "one" m0
    let m2 = HashMap.insert 2 "two" m1
    let m3 = HashMap.insert 11 "eleven" m2
    let a = Option.with_default "none" (HashMap.lookup 1 m3)
    let b = Option.with_default "none" (HashMap.lookup 21 m3)
    let c =
      match HashMap.lookup 12 m3 with
      | Some v -> "[" ++ v ++ "]"
      | None -> "none"
    let d =
      match HashMap.lookup 3 m3 with
      | Some _ -> "yes"
      | None -> "no"
    let e =
      match HashMap.lookup 2 m3 with
      | None -> "no"
      | Some v -> "<" ++ v ++ ">"
    a ++ "|" ++ b ++ "|" ++ c ++ "|" ++ d ++ "|" ++ e)

escaping_shadowed_and_arms : Unit -> String
let escaping_shadowed_and_arms () =
  let m = HashMap.insert 1 42 (HashMap.insert 2 84 HashMap.empty)
  let opt = HashMap.lookup 1 m
  let a = Option.with_default 0 opt
  let b = Option.with_default 0 opt
  let c =
    match HashMap.lookup 2 m with
    | None -> 0
    | Some v -> v + 1
  let d =
    match HashMap.lookup 9 m with
    | None -> 55
    | Some _ -> 1
  let get _ _ = Some 999
  let e = Option.with_default 0 (get 1 m)
  show a ++ "|" ++ show b ++ "|" ++ show c ++ "|" ++ show d ++ "|" ++ show e

eval_order_and_pipe : Unit ->{State} String
let eval_order_and_pipe () =
  let log = Ref.make ""
  let rec_step tag v =
    Ref.set log (Ref.get log ++ tag)
    v
  let m = HashMap.insert 1 10 HashMap.empty
  let a = Option.with_default (rec_step "D1" 7) (HashMap.lookup (rec_step "K1" 1) (rec_step "M1" m))
  let b = HashMap.lookup (rec_step "K2" 2) (rec_step "M2" m) |> Option.with_default (rec_step "D2" 9)
  let c = HashMap.lookup 1 m |> Option.with_default 99
  show a ++ "|" ++ show b ++ "|" ++ show c ++ "|" ++ Ref.get log
"#;

#[derive(Debug, PartialEq, Eq)]
enum RunOut {
    Val(String),
    Failed(String),
    Fault(String),
    OutOfFuel,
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

fn run_t1_fallback(prepared: &Prepared, args: Vec<Value>, fuel: u64) -> (RunOut, u64) {
    let mut heap = Heap::new();
    let (rep, m) = engine::execute_prepared_outcome_with_guard_fail(
        &mut heap,
        prepared,
        args,
        fuel,
        HostMode::Deterministic,
    );
    let out = classify(&heap, &rep.outcome);
    let _ = rep.outcome.release(&mut heap);
    heap.finish().expect("T1 fallback zero leaks");
    (out, m.guard_fallbacks)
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
    Name::new("HamtGet.Bench", s)
}

fn ename(s: &str) -> Name {
    Name::new("HamtGet.Edge", s)
}

fn total_instrs(p: &Prepared) -> usize {
    p.functions.iter().map(|f| f.instructions.len()).sum()
}

#[test]
fn hamt_get_edge_cases_and_guard_fallback_match_reference() {
    let cases: &[(&str, &str)] = &[
        ("empty_misses_and_shared", "\"99|20|200|77\""),
        (
            "heap_values_and_presence",
            "\"[val:50]|miss|present|val:110|def\"",
        ),
        (
            "custom_witness_collisions",
            "\"eleven|eleven|[two]|no|<two>\"",
        ),
        ("escaping_shadowed_and_arms", "\"42|42|85|55|999\""),
        ("eval_order_and_pipe", "\"10|9|10|D1K1M1K2M2D2\""),
    ];
    let entries: Vec<Name> = cases.iter().map(|(n, _)| ename(n)).collect();
    let program = lower_source(EDGE_SRC, &entries);
    for &(name, expected) in cases {
        let e = ename(name);
        let prep = engine::prepare(&program, &e).expect("prepare");
        verify_bytecode(&prep).expect("verify");
        assert!(
            prep.stats().hamt_get_branch >= 1,
            "{name}: expected at least one HamtGetBranch"
        );
        let nat = native::prepare(&program, &e).expect("native");
        let exp = RunOut::Val(expected.to_owned());
        assert_eq!(
            run_ref(&program, &e, vec![Value::Unit], EFUEL),
            exp,
            "{name} ref"
        );
        assert_eq!(run_t1(&prep, vec![Value::Unit], EFUEL).0, exp, "{name} T1");
        let (fb_out, fb_hits) = run_t1_fallback(&prep, vec![Value::Unit], EFUEL);
        assert_eq!(fb_out, exp, "{name} guard-fallback");
        assert!(fb_hits >= 1, "{name}: expected guard fallback hits");
        assert_eq!(run_t2(&nat, vec![Value::Unit], EFUEL).0, exp, "{name} T2");
    }
}

#[test]
fn hamt_get_fusion_eliminates_option_allocations_and_frames() {
    let cases: &[(&str, &str)] = &[
        ("get_match_mixed", "665600"),
        ("get_match_hits", "665600"),
        ("get_default_hits", "665600"),
        ("get_some_wild_hits", "665600"),
        ("string_keys_presence", "665600"),
    ];
    let entries: Vec<Name> = cases.iter().map(|(n, _)| bname(n)).collect();
    let program = lower_source(BENCH_SRC, &entries);
    let no_hamt = PrepareOpts {
        hamt_get_fuse: false,
        ..PrepareOpts::all()
    };

    for &(name, expected) in cases {
        let e = bname(name);
        let fused = engine::prepare(&program, &e).expect("fused");
        verify_bytecode(&fused).expect("verify fused");
        assert!(fused.stats().hamt_get_branch >= 1, "{name}: fused");
        let unfused = engine::prepare_with_opts(&program, &e, None, no_hamt).expect("unfused");
        assert_eq!(unfused.stats().hamt_get_branch, 0, "{name}: unfused");
        let nat = native::prepare(&program, &e).expect("native");

        let (f_out, fd, fa, ff) = run_t1(&fused, ints(256, 40), FUEL);
        let (_, _, fa0, ff0) = run_t1(&fused, ints(256, 0), FUEL);
        let (u_out, _, ua, uf) = run_t1(&unfused, ints(256, 40), FUEL);
        let (_, _, ua0, uf0) = run_t1(&unfused, ints(256, 0), FUEL);
        let (t2_out, _) = run_t2(&nat, ints(256, 40), FUEL);

        let exp = RunOut::Val(expected.to_owned());
        assert_eq!(f_out, exp, "{name}: T1 fused");
        assert_eq!(u_out, exp, "{name}: T1 unfused");
        assert_eq!(t2_out, exp, "{name}: T2");

        let net_a = fa.saturating_sub(fa0);
        let net_f = ff.saturating_sub(ff0);
        let unfused_a = ua.saturating_sub(ua0);
        let unfused_f = uf.saturating_sub(uf0);
        assert_eq!(
            net_a, 0,
            "{name}: allocs={net_a} (unfused={unfused_a}, d={fd})"
        );
        assert!(
            unfused_a >= 5120,
            "{name}: expected unfused allocs={unfused_a}"
        );
        assert_eq!(net_f, 40, "{name}: frames={net_f} (unfused={unfused_f})");
        assert!(unfused_f > net_f, "{name}: expected fewer frames");
    }
}

#[test]
fn hamt_get_fuel_exhaustion_leaves_zero_leaks() {
    let names = ["heap_values_and_presence", "custom_witness_collisions"];
    let entries: Vec<Name> = names.iter().map(|n| ename(n)).collect();
    let program = lower_source(EDGE_SRC, &entries);
    for name in names {
        let e = ename(name);
        let prep = engine::prepare(&program, &e).expect("prepare");
        let nat = native::prepare(&program, &e).expect("native");
        let expected = run_ref(&program, &e, vec![Value::Unit], EFUEL);
        for b in (0..=400).step_by(9) {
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
#[ignore = "opt-in measurement harness for #2116 before/after table"]
#[expect(clippy::cast_precision_loss, reason = "benchmark averages in f64")]
fn measure_hamt_get_fusion_t1_and_t2() {
    let names = [
        "get_match_mixed",
        "get_match_hits",
        "get_default_hits",
        "get_some_wild_hits",
        "has_hits",
        "string_keys_mixed",
        "string_keys_presence",
    ];
    let entries: Vec<Name> = names.iter().map(|n| bname(n)).collect();
    let program = lower_source(BENCH_SRC, &entries);
    let no_hamt = PrepareOpts {
        hamt_get_fuse: false,
        ..PrepareOpts::all()
    };

    for &(n, reps) in &[(256i32, 40i32), (4096i32, 4i32)] {
        let reads = f64::from(n * reps);
        eprintln!("=== n={n}, reps={reps} ===");
        for name in names {
            let e = bname(name);
            let fused = engine::prepare(&program, &e).expect("fused");
            let unfused = engine::prepare_with_opts(&program, &e, None, no_hamt).expect("unfused");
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
}
