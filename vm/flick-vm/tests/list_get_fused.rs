//! Regression tests for #1858: `List.get` followed by `match` or
//! `Option.with_default` (including tiny helpers like `at xs i`) must run
//! without allocating `Option` or pushing call frames on Tier 1 and stay in a
//! single native region on Tier 2.

#[path = "native_regions_support/mod.rs"]
mod support;

use std::slice;
use std::time::Instant;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::engine::{self, Prepared};
use flick_vm::image::{VmImage, build_static_image};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::{ResourceLimits, SandboxConfig};
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
    render_value,
};

use support::lower_source;

const REPRO_SRC: &str = r"
module ListGet.Repro exposing (
  run,
  run_main,
  at,
)

import List
import Option

at : List Int -> Int -> Int
let at xs i = Option.with_default 0 (List.get i xs)

run : Int -> Int -> Int ->{} Int
let run variant n reps =
  let xs = List.map (_ * 7 % 365) (List.range 0 n)
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      if variant == 0 then
        total = (total + i * 7 % 365) % 1000003
      else if variant == 1 then
        match List.get i xs with
        | Some v -> total = (total + v) % 1000003
        | None -> ()
      else
        total = (total + at xs i) % 1000003
      i = i + 1
    r = r + 1
  total

run_main : Int ->{} Int
let run_main variant = run variant 1000 100
";

const EDGE_SRC: &str = r#"
module ListGet.Edge exposing (
  oob_and_slices,
  heap_and_shapes,
  sandbox_loop,
  branch_tail_and_poly,
)

import List
import Option
import String

at_default : Int -> List Int -> Int -> Int
let at_default d xs i = Option.with_default d (List.get i xs)

at_poly : a -> List a -> Int -> a
let at_poly d xs i = Option.with_default d (List.get i xs)

branch_tail_opt : Bool -> List Int -> Int -> Int
let branch_tail_opt cond xs i =
  if cond then
    Option.with_default 77 (List.get i xs)
  else
    99

branch_tail_helper : Bool -> List Int -> Int -> Int
let branch_tail_helper cond xs i =
  if cond then
    at_poly 88 xs i
  else
    99

branch_tail_and_poly : Int -> String
let branch_tail_and_poly n =
  let xs = List.range 10 (10 + n)
  let ws = List.map ("s" ++ show _1) (List.range 0 n)
  let d_int = 5
  let d_str = "def"
  let a = at_poly d_int xs 0
  let b = at_poly d_int xs (n - 1)
  let c = at_poly d_int xs n
  let sa = at_poly d_str ws 0
  let sb = at_poly d_str ws n
  let t1 = branch_tail_opt true xs 0
  let t2 = branch_tail_opt true xs n
  let t3 = branch_tail_opt false xs 0
  let h1 = branch_tail_helper true xs 0
  let h2 = branch_tail_helper true xs n
  let h3 = branch_tail_helper false xs 0
  sa ++ ":" ++ sb ++ ":" ++ show (a + b + c + t1 + t2 + t3 + h1 + h2 + h3)

sandbox_loop : Int -> Int -> Int
let sandbox_loop variant n =
  let xs = List.range 0 n
  let mut total = 0
  let mut i = 0
  while i < n do
    if variant == 1 then
      match List.get i xs with
      | Some v -> total = (total + v) % 1000003
      | None -> ()
    else
      total = (total + at_default 0 xs i) % 1000003
    i = i + 1
  total

oob_and_slices : Int -> Int
let oob_and_slices n =
  let xs = List.range 0 n
  let empty : List Int = []
  let s_take = List.take 7 xs
  let s_drop = List.drop 5 xs
  let s_slice = List.slice 3 11 xs
  let s_tr = List.take_right 6 xs
  let s_dr = List.drop_right 4 xs
  let s_nested = List.drop 2 (List.take 10 (List.drop 1 xs))
  let s_empty_slice = List.drop n xs
  let probes = [-2147483648, -100, -1, 0, 1, 5, 6, 7, 10, n - 1, n, n + 1, n + 100, 2147483647]
  let mut acc = 0
  let mut k = 0
  let plen = List.length probes
  while k < plen do
    let idx = at_default 0 probes k
    acc = acc + at_default 11 xs idx
    acc = acc + at_default 13 empty idx
    acc = acc + at_default 17 s_take idx
    acc = acc + at_default 19 s_drop idx
    acc = acc + at_default 23 s_slice idx
    acc = acc + at_default 29 s_tr idx
    acc = acc + at_default 31 s_dr idx
    acc = acc + at_default 37 s_nested idx
    acc = acc + at_default 41 s_empty_slice idx
    k = k + 1
  acc

heap_and_shapes : Int -> String
let heap_and_shapes n =
  let words = List.map ("w" ++ show _1) (List.range 0 n)
  let recs = List.map ({ x = _1 * 3; label = "r" ++ show _1 }) (List.range 0 n)
  let nested = List.map ([_1, _1 + 10]) (List.range 0 n)
  let mut score = 0
  let mut out = ""
  let mut i = -2
  while i <= n + 1 do
    // Shape 1a: Some v / None on List String (shared)
    match List.get i words with
    | Some s -> score = score + String.length s
    | None -> score = score + 1
    // Shape 1b: Some _ / None on uniquely-owned heap list (no element leak!)
    let owned = ["u" ++ show i, "v" ++ show (i + 1)]
    match List.get (i % 3) owned with
    | Some _ -> score = score + 2
    | None -> score = score + 3
    // Shape 2a: None / Some v on List Record
    match List.get i recs with
    | None -> score = score + 5
    | Some item -> score = score + item.x + String.length item.label
    // Shape 2b: None / Some _ on List (List Int)
    match List.get i nested with
    | None -> score = score + 7
    | Some _ -> score = score + 11
    // Wildcard fallback (Some v / _ and None / _)
    match List.get i words with
    | Some w ->
      if i == 0 || i == n - 1 then
        out = out ++ w
    | _ -> score = score + 13
    match List.get i words with
    | None -> score = score + 17
    | _ -> score = score + 19
    // Direct Option.with_default with heap fallback on owned list
    let fallback = "fb" ++ show i
    let owned2 = ["ok" ++ show i]
    let chosen = Option.with_default fallback (List.get i owned2)
    score = score + String.length chosen
    // Standalone escaping List.get (must not over-fuse)
    let opt = List.get i words
    let pair = (opt, i)
    match pair with
    | (Some s, _) -> score = score + String.length s
    | (None, _) -> score = score + 23
    i = i + 1
  out ++ ":" ++ show score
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

fn run_t1_rendered(prep: &Prepared, args: Vec<Value>) -> (String, u64, u64, usize, f64) {
    let mut h = Heap::new();
    let start = Instant::now();
    let (report, metrics) = engine::execute_prepared_outcome_measured(
        &mut h,
        prep,
        args,
        200_000_000,
        HostMode::Deterministic,
    );
    let ms = start.elapsed().as_secs_f64() * 1000.0;
    let allocs = h.stats().allocations;
    let rendered = match &report.outcome {
        ProgramOutcome::Returned(v) => render_value(&h, v).expect("render"),
        other => panic!("T1 fault: {other:?}"),
    };
    let _ = report.outcome.release(&mut h);
    h.finish().expect("T1 leaks");
    (rendered, metrics.dispatches, metrics.frames, allocs, ms)
}

fn run_t2_rendered(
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

/// An image holds no names, which must not cost its code any of this.
#[test]
fn code_of_an_image_is_that_of_its_source() {
    let entry = Name::new("ListGet.Repro", "run");
    let program = lower_source(REPRO_SRC, slice::from_ref(&entry));
    let image = build_static_image(program.clone(), Vec::new(), Some(entry.clone()), None)
        .and_then(|image| VmImage::decode(&image.encode()?))
        .expect("image");
    let source = engine::prepare(&program, &entry).expect("source");
    let loaded = engine::prepare(image.program(), &entry).expect("image");
    let code = |prepared: &Prepared| -> Vec<String> {
        let functions = prepared.functions.iter();
        functions.map(|f| format!("{:?}", f.instructions)).collect()
    };
    assert!(code(&loaded) == code(&source), "{:?}", loaded.stats());
    assert!(loaded.stats().list_get_branch >= 2);
    // released images count their helpers apart, and must still load
    let counted = image.prepared().expect("counts").instructions;
    assert_ne!(counted, loaded.stats().instructions);
}

#[test]
fn issue_1858_repro_counters_and_native_regions() {
    let entry_run = Name::new("ListGet.Repro", "run");
    let entry_main = Name::new("ListGet.Repro", "run_main");
    let program = lower_source(REPRO_SRC, &[entry_run.clone(), entry_main.clone()]);
    let prep_t1 = engine::prepare(&program, &entry_run).expect("prepare T1");
    let prep_t2 = native::prepare(&program, &entry_run).expect("prepare T2");
    let prep_main_t2 = native::prepare(&program, &entry_main).expect("prepare main T2");

    assert!(
        prep_t1.stats().list_get_branch >= 2,
        "expected fused ListGetBranch for both variant 1 and variant 2, got {:?}",
        prep_t1.stats()
    );

    let n = 1000;
    let reps = 100;
    let mut results = Vec::new();
    for variant in [0, 1, 2] {
        let ref_small = run_ref(
            &program,
            &entry_run,
            vec![Value::Int(variant), Value::Int(100), Value::Int(2)],
        );
        let (got1, disp1, frames1, allocs1, ms1) = run_t1_rendered(
            &prep_t1,
            vec![Value::Int(variant), Value::Int(n), Value::Int(reps)],
        );
        let (got2, c2, allocs2, ms2) = run_t2_rendered(
            &prep_t2,
            vec![Value::Int(variant), Value::Int(n), Value::Int(reps)],
        );
        let (got_main, cm, _, _) = run_t2_rendered(&prep_main_t2, vec![Value::Int(variant)]);

        assert_eq!(got1, got2, "T1 vs T2 mismatch on variant {variant}");
        assert_eq!(
            got1, got_main,
            "T1 vs T2 main mismatch on variant {variant}"
        );
        eprintln!(
            "[#1858 variant={variant} (ref_small={ref_small}, got={got1})] T1: time={ms1:.2}ms dispatches={disp1} frames={frames1} allocs={allocs1} | \
             T2: time={ms2:.2}ms dispatches={} region_calls={} region_bailouts={} main_region_calls={} allocs={allocs2}",
            c2.instructions_dispatched, c2.region_calls, c2.region_bailouts, cm.region_calls,
        );
        results.push((disp1, frames1, allocs1, got1, c2, cm, allocs2));
    }

    assert_eq!(results[0].3, results[1].3);
    assert_eq!(results[0].3, results[2].3);
    let reads = u64::try_from(n * reps).expect("positive");
    for variant in [1usize, 2usize] {
        let extra_dispatches = results[variant].0.saturating_sub(results[0].0);
        let extra_frames = results[variant].1.saturating_sub(results[0].1);
        let extra_allocs = results[variant].2.saturating_sub(results[0].2);
        assert!(
            extra_dispatches <= reads * 3,
            "variant {variant}: expected <= 3 extra instructions per read, got {extra_dispatches} / {reads}",
        );
        assert_eq!(
            extra_frames, 0,
            "variant {variant}: expected 0 extra frames"
        );
        assert_eq!(
            extra_allocs, 0,
            "variant {variant}: expected 0 extra allocs"
        );
        assert_eq!(
            results[variant].6, results[0].6,
            "variant {variant}: expected 0 extra T2 host allocs"
        );
        if native::is_native_regions_enabled() {
            assert_eq!(results[variant].4.region_bailouts, 0);
            assert_eq!(results[variant].4.loop_bailouts, 0);
            assert_eq!(results[variant].5.region_bailouts, 0);
            assert_eq!(results[variant].5.loop_bailouts, 0);
            assert_eq!(results[variant].5.region_calls, 1);
        }
    }
}

#[test]
fn out_of_range_empty_slices_and_large_lists_match_reference() {
    let entry = Name::new("ListGet.Edge", "oob_and_slices");
    let program = lower_source(EDGE_SRC, slice::from_ref(&entry));
    let prep_t1 = engine::prepare(&program, &entry).expect("prepare T1");
    let prep_t2 = native::prepare(&program, &entry).expect("prepare T2");
    assert!(prep_t1.stats().list_get_branch > 0);

    for n in [0, 1, 8, 350] {
        let expected = run_ref(&program, &entry, vec![Value::Int(n)]);
        let (got1, _, _, _, _) = run_t1_rendered(&prep_t1, vec![Value::Int(n)]);
        assert_eq!(got1, expected, "T1 oob({n}) mismatch");

        let (got2, c2, _, _) = run_t2_rendered(&prep_t2, vec![Value::Int(n)]);
        assert_eq!(got2, expected, "T2 oob({n}) mismatch");
        if native::is_native_regions_enabled() {
            assert_eq!(c2.region_bailouts, 0, "T2 oob({n}) bailed out");
            assert_eq!(c2.loop_bailouts, 0);
        }
    }
}

#[test]
fn heap_elements_match_shapes_and_standalone_zero_leaks() {
    let entry = Name::new("ListGet.Edge", "heap_and_shapes");
    let program = lower_source(EDGE_SRC, slice::from_ref(&entry));
    let prep_t1 = engine::prepare(&program, &entry).expect("prepare T1");
    let prep_t2 = native::prepare(&program, &entry).expect("prepare T2");
    assert!(
        prep_t1.stats().list_get_branch >= 6,
        "expected all 6 match/with_default shapes fused, got {:?}",
        prep_t1.stats()
    );

    for n in [0, 1, 12] {
        let expected = run_ref(&program, &entry, vec![Value::Int(n)]);
        let (got1, _, _, _, _) = run_t1_rendered(&prep_t1, vec![Value::Int(n)]);
        assert_eq!(got1, expected, "T1 heap({n}) mismatch");

        let (got2, _, _, _) = run_t2_rendered(&prep_t2, vec![Value::Int(n)]);
        assert_eq!(got2, expected, "T2 heap({n}) mismatch");
    }

    let tail_entry = Name::new("ListGet.Edge", "branch_tail_and_poly");
    let tail_prog = lower_source(EDGE_SRC, slice::from_ref(&tail_entry));
    let tail_t1 = engine::prepare(&tail_prog, &tail_entry).expect("prepare tail T1");
    let tail_t2 = native::prepare(&tail_prog, &tail_entry).expect("prepare tail T2");
    assert!(tail_t1.stats().list_get_branch >= 2);
    for n in [0, 1, 5] {
        let expected = run_ref(&tail_prog, &tail_entry, vec![Value::Int(n)]);
        let (got1, _, _, _, _) = run_t1_rendered(&tail_t1, vec![Value::Int(n)]);
        assert_eq!(got1, expected, "T1 branch_tail({n}) mismatch");
        let (got2, _, _, _) = run_t2_rendered(&tail_t2, vec![Value::Int(n)]);
        assert_eq!(got2, expected, "T2 branch_tail({n}) mismatch");
    }
}

#[test]
fn sandbox_and_guard_fail_preserve_zero_frame_reads() {
    let entry = Name::new("ListGet.Repro", "run");
    let program = lower_source(REPRO_SRC, slice::from_ref(&entry));
    let prep = engine::prepare(&program, &entry).expect("prepare");
    let expected = run_ref(
        &program,
        &entry,
        vec![Value::Int(2), Value::Int(50), Value::Int(2)],
    );

    // Guard-fail still executes fused ListGetBranch without frames/allocs per read.
    for variant in [1, 2] {
        let mut h = Heap::new();
        let (rep, m) = engine::execute_prepared_outcome_with_guard_fail(
            &mut h,
            &prep,
            vec![Value::Int(variant), Value::Int(50), Value::Int(2)],
            5_000_000,
            HostMode::Deterministic,
        );
        let got = match &rep.outcome {
            ProgramOutcome::Returned(v) => render_value(&h, v).expect("render"),
            other => panic!("guard-fail fault: {other:?}"),
        };
        let _ = rep.outcome.release(&mut h);
        h.finish().expect("guard-fail leaks");
        assert_eq!(got, expected);
        assert!(
            m.frames < 120,
            "unexpected frame growth under guard-fail: {}",
            m.frames
        );
    }

    // Tight stack-depth sandbox (max_stack_depth = 16) over 2,000 fused reads.
    let sb_entry = Name::new("ListGet.Edge", "sandbox_loop");
    let sb_program = lower_source(EDGE_SRC, slice::from_ref(&sb_entry));
    let sb_expected = run_ref(
        &sb_program,
        &sb_entry,
        vec![Value::Int(1), Value::Int(2000)],
    );
    let mut limits = ResourceLimits::sandbox_defaults();
    limits.fuel = Some(20_000_000);
    limits.wall_time_ms = Some(60_000);
    limits.max_stack_depth = Some(16);
    let sandbox = SandboxConfig {
        limits,
        ..SandboxConfig::untrusted()
    };
    for variant in [1, 2] {
        let mut h = Heap::new();
        let rep = engine::execute_sandboxed_program_outcome(
            &mut h,
            &sb_program,
            &sb_entry,
            vec![Value::Int(variant), Value::Int(2000)],
            HostMode::Deterministic,
            &sandbox,
        )
        .expect("sandbox prepare");
        let got = match &rep.outcome {
            ProgramOutcome::Returned(v) => render_value(&h, v).expect("render"),
            other => panic!("sandbox fault: {other:?}"),
        };
        let _ = rep.outcome.release(&mut h);
        h.finish().expect("sandbox leaks");
        assert_eq!(got, sb_expected);
    }
}

#[test]
fn session_hotswap_of_list_get_wrapper_takes_effect() {
    // Session hot-swap of `at` must take effect (session_mode does not splice CallDirect).
    let src_v1 = r"
module SwapListGet exposing (at, run)
import List
import Option
at : List Int -> Int -> Int
let at xs i = Option.with_default 0 (List.get i xs)
run : Int
let run =
  let xs = [10, 20, 30]
  at xs 1
";
    let src_v2 = r"
module SwapListGet exposing (at, run)
import List
import Option
at : List Int -> Int -> Int
let at xs i = Option.with_default 0 (List.get i xs) + 100
run : Int
let run = at [10, 20, 30] 1
";
    let at_name = Name::new("SwapListGet", "at");
    let run_name = Name::new("SwapListGet", "run");
    let prog_v1 = lower_source(src_v1, &[run_name.clone(), at_name.clone()]);
    let prog_v2 = lower_source(src_v2, slice::from_ref(&at_name));

    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    assert_eq!(
        session.eval_declarations(
            &prog_v1,
            "SwapListGet",
            slice::from_ref(&at_name),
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
                name: at_name,
                new_scheme: None,
            }],
        ))
        .expect("hot-swap at");
    assert_eq!(
        session.finish_step_eval(task).expect("finish run"),
        EvalOutcome::Value {
            rendered: "120".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}
