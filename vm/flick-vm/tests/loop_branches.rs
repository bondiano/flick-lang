//! Regression tests for #1855: branches and `match` arms with `mut`
//! assignments inside loop bodies must run without pushing a call frame
//! per iteration on Tier 1 (`--native off`) and stay in a single native loop
//! or native region on Tier 2 (`--native on`).

#[path = "native_regions_support/mod.rs"]
mod support;

use std::slice;
use std::time::Instant;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, BailoutHook, RegionBailoutHook};
use flick_vm::engine::{self, PrepareOpts};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::{ResourceLimits, SandboxConfig};
use flick_vm::session::render_value;

use support::lower_source;

const BRANCH_LOOPS_SRC: &str = r"
module Loops.Branches exposing (
  repro_main,
  if_loop_pure,
  match_int_loop,
  match_adt_loop,
  nested_branch_match_loop,
  guarded_match_loop,
  loop_break_continue,
  loop_inner_mut_branch,
  effect_branch_loop,
  try_branch_loop,
  select_and_bool_loop,
)

import Host
import Platform

type Bucket = Low | Mid | High Int

repro_main : Unit ->{Host.Console} Unit
let repro_main () =
  let mut s = 0
  let mut k = 0
  while k < 100000 do
    if k % 2 == 0 then
      s = s + 1
    else
      s = s + 2
    k = k + 1
  Platform.stdout_line (show s)

if_loop_pure : Int -> Int
let if_loop_pure n =
  let mut s = 0
  let mut k = 0
  while k < n do
    if k % 2 == 0 then
      s = s + 1
    else
      s = s + 2
    k = k + 1
  s

match_int_loop : Int -> Int
let match_int_loop n =
  let mut s = 0
  let mut k = 0
  while k < n do
    match k % 3 with
    | 0 -> s = s + 1
    | 1 -> s = s + 2
    | _ -> s = s + 3
    k = k + 1
  s

match_adt_loop : Int -> Int
let match_adt_loop n =
  let mut s = 0
  let mut k = 0
  while k < n do
    let b = if k % 4 == 0 then Low else if k % 4 == 1 then Mid else High (k % 5)
    match b with
    | Low -> s = s + 1
    | Mid -> s = s + 2
    | High v -> s = s + v + 3
    k = k + 1
  s

nested_branch_match_loop : Int -> Int
let nested_branch_match_loop n =
  let mut s = 0
  let mut k = 0
  while k < n do
    if k % 2 == 0 then
      match k % 4 with
      | 0 -> s = s + 1
      | _ -> s = s + 2
    else if k % 3 == 0 then
      s = s + 3
    else
      s = s + 4
    k = k + 1
  s

guarded_match_loop : Int -> Int
let guarded_match_loop n =
  let mut s = 0
  let mut k = 0
  while k < n do
    match k % 5 with
    | x when x < 2 -> s = s + 1
    | x when x == 2 -> s = s + 10
    | x -> s = s + x
    k = k + 1
  s

loop_break_continue : Int -> Int
let loop_break_continue n =
  let mut s = 0
  let mut k = 0
  while k < n do
    k = k + 1
    if k % 5 == 0 then
      continue
    if k == 42 then
      break
    match k % 2 with
    | 0 -> s = s + 2
    | _ -> s = s + 1
  s

loop_inner_mut_branch : Int -> Int
let loop_inner_mut_branch n =
  let mut s = 0
  let mut k = 0
  while k < n do
    if k % 2 == 0 then
      let mut tmp = k
      tmp = tmp + 1
      s = s + tmp
    else
      s = s + 2
    k = k + 1
  s

effect Tick =
  control bump : Int ->{} Int

effect_branch_loop : Int ->{} Int
let effect_branch_loop n =
  try
    let mut s = 0
    let mut k = 0
    while k < n do
      if k % 2 == 0 then
        s = s + Tick.bump 1
      else
        s = s + 2
      k = k + 1
    s
  with
  | Tick.bump d -> resume (d + 1)

type error Boom = Boom Int

try_branch_loop : Int ->{} Int
let try_branch_loop n =
  let mut acc = 0
  let mut k = 0
  while k < n do
    let v =
      try
        if k % 3 == 0 then Fail.fail (Boom k) else k
      with
      | Boom x -> x + 1
    acc = acc + v
    k = k + 1
  acc

select_and_bool_loop : Int -> Int
let select_and_bool_loop n =
  let mut s = 0
  let mut k = 0
  while k < n do
    let d = if k % 2 == 0 then 1 else 2
    if k % 3 == 0 && k % 5 != 0 then
      s = s + d + 10
    else
      s = s + d
    k = k + 1
  s
";

fn run_t0(program: &Program, entry: &Name, args: Vec<Value>) -> (String, String) {
    let mut heap = Heap::new();
    let report = reference::execute_program_outcome(&mut heap, program, entry, args, 200_000_000);
    let rendered = match &report.outcome {
        ProgramOutcome::Returned(v) => render_value(&heap, v).expect("render"),
        ProgramOutcome::Failed(cause) => {
            let err = heap.cause_error(cause);
            panic!("reference failed: {err:?}");
        }
        other => panic!("reference fault: {other:?}"),
    };
    let _ = report.outcome.release(&mut heap);
    heap.finish().expect("reference zero leaks");
    (rendered, report.stdout)
}

fn run_t0_main(program: &Program, entry: &Name, root: &Name) -> (String, String) {
    let mut heap = Heap::new();
    let report = reference::execute_rooted_main_program_outcome(
        &mut heap,
        program,
        entry,
        root,
        200_000_000,
    );
    let rendered = match &report.outcome {
        ProgramOutcome::Returned(v) => render_value(&heap, v).expect("render"),
        ProgramOutcome::Failed(cause) => {
            let err = heap.cause_error(cause);
            panic!("reference main failed: {err:?}");
        }
        other => panic!("reference main fault: {other:?}"),
    };
    let _ = report.outcome.release(&mut heap);
    heap.finish().expect("reference main zero leaks");
    (rendered, report.stdout)
}

#[test]
fn issue_1855_repro_main_100k() {
    let repro = Name::new("Loops.Branches", "repro_main");
    let root = Name::new("Host", "live");
    let program = lower_source(BRANCH_LOOPS_SRC, &[repro.clone(), root.clone()]);
    let (ref_val, ref_out) = run_t0_main(&program, &repro, &root);
    assert_eq!(ref_val, "()");
    assert_eq!(ref_out, "150000\n");

    let prep_t1 = engine::prepare_rooted(&program, &repro, &root).expect("prepare repro T1");
    let mut h_t1 = Heap::new();
    let t1_start = Instant::now();
    let (rep_t1, m_t1) = engine::execute_prepared_main_outcome_measured(
        &mut h_t1,
        &prep_t1,
        200_000_000,
        HostMode::Deterministic,
    );
    let t1_ms = t1_start.elapsed().as_secs_f64() * 1000.0;
    let t1_allocs = h_t1.stats().allocations;
    assert_eq!(rep_t1.stdout, "150000\n");
    let _ = rep_t1.outcome.release(&mut h_t1);
    h_t1.finish().expect("repro T1 zero leaks");

    let prep_t2 = native::prepare_rooted(&program, &repro, &root).expect("prepare repro T2");
    let mut h_t2 = Heap::new();
    let t2_start = Instant::now();
    let native_t2 = native::execute_prepared_main_with_hook(
        &mut h_t2,
        &prep_t2,
        200_000_000,
        HostMode::Deterministic,
        BailoutHook::None,
    );
    let t2_ms = t2_start.elapsed().as_secs_f64() * 1000.0;
    let t2_allocs = h_t2.stats().allocations;
    assert_eq!(native_t2.report.stdout, "150000\n");
    let _ = native_t2.report.outcome.release(&mut h_t2);
    h_t2.finish().expect("repro T2 zero leaks");

    eprintln!(
        "[#1855 repro_main 100k] T1: time={t1_ms:.2}ms dispatches={} frames={} allocs={t1_allocs} | \
         T2: time={t2_ms:.2}ms dispatches={} native_calls={} loop_bailouts={} region_calls={} region_bailouts={} allocs={t2_allocs}",
        m_t1.dispatches,
        m_t1.frames,
        native_t2.counters.instructions_dispatched,
        native_t2.counters.native_calls,
        native_t2.counters.loop_bailouts,
        native_t2.counters.region_calls,
        native_t2.counters.region_bailouts,
    );
    assert!(
        m_t1.frames < 100,
        "expected < 100 frames on Tier 1 for 100k if/else loop, got {}",
        m_t1.frames
    );
    if native::is_native_regions_enabled() {
        assert_eq!(native_t2.counters.loop_bailouts, 0);
        assert_eq!(native_t2.counters.region_bailouts, 0);
        assert_eq!(
            native_t2.counters.native_calls, 1,
            "expected repro_main while-loop to run in 1 native loop call, got {:?}",
            native_t2.counters
        );
    }
}

fn run_measured_pair(label: &str, name: &Name, n: i32) -> native::ExecutionCounters {
    let program = lower_source(BRANCH_LOOPS_SRC, slice::from_ref(name));
    let (expected, _) = run_t0(&program, name, vec![Value::Int(n)]);
    let p1 = engine::prepare(&program, name).expect("prepare T1");
    let mut h1 = Heap::new();
    let t1 = Instant::now();
    let (out1, m1) = engine::execute_prepared_outcome_measured(
        &mut h1,
        &p1,
        vec![Value::Int(n)],
        20_000_000,
        HostMode::Deterministic,
    );
    let ms1 = t1.elapsed().as_secs_f64() * 1000.0;
    let allocs1 = h1.stats().allocations;
    let got1 = match &out1.outcome {
        ProgramOutcome::Returned(v) => render_value(&h1, v).expect("render"),
        other => panic!("T1 {label} fault: {other:?}"),
    };
    assert_eq!(got1, expected);
    let _ = out1.outcome.release(&mut h1);
    h1.finish().expect("T1 zero leaks");

    let p2 = native::prepare(&program, name).expect("prepare T2");
    let mut h2 = Heap::new();
    let t2 = Instant::now();
    let nat = native::execute_prepared_with_region_hook(
        &mut h2,
        &p2,
        vec![Value::Int(n)],
        20_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let ms2 = t2.elapsed().as_secs_f64() * 1000.0;
    let allocs2 = h2.stats().allocations;
    let got2 = match &nat.report.outcome {
        ProgramOutcome::Returned(v) => render_value(&h2, v).expect("render"),
        other => panic!("T2 {label} fault: {other:?}"),
    };
    assert_eq!(got2, expected);
    let _ = nat.report.outcome.release(&mut h2);
    h2.finish().expect("T2 zero leaks");

    eprintln!(
        "[#1855 {label}] T1: time={ms1:.2}ms dispatches={} frames={} allocs={allocs1} | \
         T2: time={ms2:.2}ms dispatches={} native_calls={} loop_bailouts={} region_calls={} region_bailouts={} allocs={allocs2}",
        m1.dispatches,
        m1.frames,
        nat.counters.instructions_dispatched,
        nat.counters.native_calls,
        nat.counters.loop_bailouts,
        nat.counters.region_calls,
        nat.counters.region_bailouts,
    );
    assert!(
        m1.frames < 100,
        "expected < 100 frames on Tier 1 for {label}, got {}",
        m1.frames
    );
    nat.counters
}

#[test]
fn issue_1855_match_int_loop_100k() {
    let c = run_measured_pair(
        "match_int 100k",
        &Name::new("Loops.Branches", "match_int_loop"),
        100_000,
    );
    if native::is_native_regions_enabled() {
        assert_eq!(c.loop_bailouts, 0);
        assert_eq!(c.region_bailouts, 0);
        assert!(
            c.native_calls == 1 || c.region_calls <= 1,
            "expected single native loop/region call, got {c:?}",
        );
    }
}

#[test]
fn issue_1855_match_adt_loop_100k() {
    let c = run_measured_pair(
        "match_adt 100k",
        &Name::new("Loops.Branches", "match_adt_loop"),
        100_000,
    );
    if native::is_native_regions_enabled() {
        assert_eq!(c.region_bailouts, 0);
        assert!(c.region_calls <= 1, "expected <= 1 region call, got {c:?}");
    }
}

#[test]
fn edge_cases_nested_guards_break_continue_effects_try_match_reference() {
    let entries = [
        Name::new("Loops.Branches", "if_loop_pure"),
        Name::new("Loops.Branches", "nested_branch_match_loop"),
        Name::new("Loops.Branches", "guarded_match_loop"),
        Name::new("Loops.Branches", "loop_break_continue"),
        Name::new("Loops.Branches", "loop_inner_mut_branch"),
        Name::new("Loops.Branches", "effect_branch_loop"),
        Name::new("Loops.Branches", "try_branch_loop"),
        Name::new("Loops.Branches", "select_and_bool_loop"),
    ];
    let program = lower_source(BRANCH_LOOPS_SRC, &entries);

    for entry in &entries {
        for n in [0, 1, 5, 60] {
            let (expected, _) = run_t0(&program, entry, vec![Value::Int(n)]);

            let prep_t1 = engine::prepare(&program, entry).expect("prepare T1");
            let mut h1 = Heap::new();
            let (rep1, m1) = engine::execute_prepared_outcome_measured(
                &mut h1,
                &prep_t1,
                vec![Value::Int(n)],
                5_000_000,
                HostMode::Deterministic,
            );
            let got1 = match &rep1.outcome {
                ProgramOutcome::Returned(v) => render_value(&h1, v).expect("render"),
                other => panic!("T1 {entry:?}({n}) fault: {other:?}"),
            };
            assert_eq!(got1, expected, "T1 mismatch on {entry:?}({n})");
            let _ = rep1.outcome.release(&mut h1);
            h1.finish().expect("T1 zero leaks");

            if entry.name != "effect_branch_loop"
                && entry.name != "try_branch_loop"
                && entry.name != "loop_inner_mut_branch"
            {
                assert!(
                    m1.frames < 10,
                    "expected < 10 frames on {entry:?}({n}), got {}",
                    m1.frames
                );
            }

            let prep_t2 = native::prepare(&program, entry).expect("prepare T2");
            let mut h2 = Heap::new();
            let native_res = native::execute_prepared_with_counters(
                &mut h2,
                &prep_t2,
                vec![Value::Int(n)],
                5_000_000,
                HostMode::Deterministic,
            );
            let got2 = match &native_res.report.outcome {
                ProgramOutcome::Returned(v) => render_value(&h2, v).expect("render"),
                other => panic!("T2 {entry:?}({n}) fault: {other:?}"),
            };
            assert_eq!(got2, expected, "T2 mismatch on {entry:?}({n})");
            let _ = native_res.report.outcome.release(&mut h2);
            h2.finish().expect("T2 zero leaks");

            let _ = (
                PrepareOpts::all(),
                BailoutHook::None,
                slice::from_ref(entry),
            );
        }
    }
}

#[test]
fn select_bool_sandbox_and_guard_fail_preserve_zero_frame_loops() {
    let entries = [
        Name::new("Loops.Branches", "if_loop_pure"),
        Name::new("Loops.Branches", "match_int_loop"),
        Name::new("Loops.Branches", "select_and_bool_loop"),
        Name::new("Loops.Branches", "nested_branch_match_loop"),
    ];
    let program = lower_source(BRANCH_LOOPS_SRC, &entries);

    // Guard-fail path on 60 iterations must still run in < 10 frames (no GuardInlined dependency).
    for entry in &entries {
        let (expected, _) = run_t0(&program, entry, vec![Value::Int(60)]);
        let prep = engine::prepare(&program, entry).expect("prepare");
        let mut h = Heap::new();
        let (rep, metrics) = engine::execute_prepared_outcome_with_guard_fail(
            &mut h,
            &prep,
            vec![Value::Int(60)],
            5_000_000,
            HostMode::Deterministic,
        );
        let got = match &rep.outcome {
            ProgramOutcome::Returned(v) => render_value(&h, v).expect("render"),
            other => panic!("guard-fail fault: {other:?}"),
        };
        assert_eq!(got, expected);
        let _ = rep.outcome.release(&mut h);
        h.finish().expect("guard-fail zero leaks");
        assert!(
            metrics.frames < 10,
            "expected < 10 frames under guard-fail on {entry:?}, got {}",
            metrics.frames
        );
    }

    // Tight stack-depth sandbox (like flick-vm-wasm) across 100k iterations on both if and match.
    let mut limits = ResourceLimits::sandbox_defaults();
    limits.fuel = Some(20_000_000);
    limits.wall_time_ms = Some(60_000);
    limits.max_stack_depth = Some(16);
    let sandbox = SandboxConfig {
        limits,
        ..SandboxConfig::untrusted()
    };
    for entry in [&entries[0], &entries[1], &entries[2]] {
        let mut h = Heap::new();
        let rep = engine::execute_sandboxed_program_outcome(
            &mut h,
            &program,
            entry,
            vec![Value::Int(100_000)],
            HostMode::Deterministic,
            &sandbox,
        )
        .expect("sandbox prepare");
        assert!(
            matches!(rep.outcome, ProgramOutcome::Returned(_)),
            "expected Returned under tight max_stack_depth=16 on {entry:?}, got {:?}",
            rep.outcome
        );
        let _ = rep.outcome.release(&mut h);
        h.finish().expect("sandbox zero leaks");
    }

    // `select_and_bool_loop` must also compile cleanly as a single native integer loop.
    let prep_sb = native::prepare(&program, &entries[2]).expect("prepare select_bool T2");
    let mut h_sb = Heap::new();
    let res_sb = native::execute_prepared_with_counters(
        &mut h_sb,
        &prep_sb,
        vec![Value::Int(100_000)],
        20_000_000,
        HostMode::Deterministic,
    );
    assert!(matches!(res_sb.report.outcome, ProgramOutcome::Returned(_)));
    let _ = res_sb.report.outcome.release(&mut h_sb);
    h_sb.finish().expect("select_bool T2 zero leaks");
    if native::is_native_regions_enabled() {
        assert_eq!(res_sb.counters.loop_bailouts, 0);
        assert_eq!(res_sb.counters.region_bailouts, 0);
        assert!(
            res_sb.counters.native_calls == 1 || res_sb.counters.region_calls <= 1,
            "expected single native call on select_and_bool_loop, got {:?}",
            res_sb.counters
        );
    }
}
