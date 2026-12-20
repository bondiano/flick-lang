//! Regression and measurement tests for #2111: `String.char_code_at` followed
//! by immediate `Option` matches or `Option.with_default` must run without
//! per-read `Option`/`Match` allocations or wrapper frames on Tier 1 and lower
//! inline inside Tier-2 native regions.

#[path = "native_regions_support/mod.rs"]
mod support;

use std::slice;
use std::time::Instant;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::engine::{self, Prepared};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::{ResourceLimits, SandboxConfig};
use flick_vm::session::{
    EvalOutcome, ExecutionTier, StepEvalOutcome, SwapBinding, SwapDefinitionsRequest, VmSession,
    render_value,
};

use support::lower_source;

const REPRO_SRC: &str = r#"
module CharCode.Repro exposing (
  run,
  scan_text,
  run_main,
  scan_by_places,
  fln_parse_bench,
  code_at,
)

import Fln
import List
import Option
import String

code_at : Int -> String -> Int
let code_at i text = Option.with_default 0 (String.char_code_at i text)

run : Int -> Int -> Int ->{} Int
let run variant n reps =
  let text = String.repeat n "A"
  scan_text variant text n reps

scan_text : Int -> String -> Int -> Int -> Int
let scan_text variant text n reps =
  let mut total = 0
  let mut r = 0
  while r < reps do
    let mut i = 0
    while i < n do
      if variant == 0 then
        total = total + 65
      else if variant == 1 then
        match String.char_code_at i text with
        | Some c -> total = total + c
        | None -> ()
      else if variant == 2 then
        total = total + Option.with_default 0 (String.char_code_at i text)
      else
        total = total + code_at i text
      i = i + 1
    r = r + 1
  total

run_main : Int ->{} Int
let run_main variant = run variant 256 40

by_places : String -> Int
let by_places s =
  let n = String.length s
  let mut i = 0
  let mut total = 0
  while i < n do
    let c = Option.with_default 0 (String.char_code_at i s)
    if c >= 48 && c <= 57 then
      total = total * 10 + (c - 48)
    i = i + 1
  total

scan_by_places : Int -> Int -> Int
let scan_by_places n reps =
  let mut r = 0
  let mut acc = 0
  while r < reps do
    let mut i = 0
    while i < n do
      let s = "12345678" ++ show (i + 1)
      acc = (acc + by_places s) % 1000003
      i = i + 1
    r = r + 1
  acc

fln_parse_bench : Int -> Int
let fln_parse_bench reps =
  let doc = "[123, 456, 789, 0, 100, 25, 16, 2048]"
  let mut i = 0
  let mut ok = 0
  while i < reps do
    match Fln.parse doc with
    | Ok _ -> ok = ok + 1
    | Err _ -> ()
    i = i + 1
  ok
"#;

const EDGE_SRC: &str = r#"
module CharCode.Edge exposing (
  boundaries_and_unicode,
  lone_surrogate,
  read_pair,
  shapes_pipes_and_eager,
  shadowed_binding,
  sandbox_fuel_exhaustion,
)

import List
import Option
import Ref
import String

boundaries_and_unicode : Unit -> String
let boundaries_and_unicode () =
  let empty = ""
  let ascii = "Az09"
  let cyr = "Привет"
  let bmp = "€Ж中"
  let sur = "A😀Б"
  let probes = [-2147483648, -1, 0, 1, 2, 3, 4, 5, 6, 2147483647]
  let read_all s =
    let mut out = 0
    let mut k = 0
    let n = List.length probes
    while k < n do
      let idx = Option.with_default 0 (List.get k probes)
      let a = Option.with_default (-1) (String.char_code_at idx s)
      let b = match String.char_code_at idx s with
        | Some c -> c
        | None -> -1
      let c = match String.char_code_at idx s with
        | None -> -1
        | Some v -> v
      let p = match String.char_code_at idx s with
        | Some _ -> 1
        | None -> 0
      out = out + a + b + c + p
      k = k + 1
    out
  // Exact independent code unit checks for A (65), 😀 (55357, 56832), Б (1041)
  let u0 = Option.with_default (-1) (String.char_code_at 0 sur)
  let u1 = Option.with_default (-1) (String.char_code_at 1 sur)
  let u2 = Option.with_default (-1) (String.char_code_at 2 sur)
  let u3 = Option.with_default (-1) (String.char_code_at 3 sur)
  let u4 = Option.with_default (-1) (String.char_code_at 4 sur)
  let u_neg = Option.with_default (-1) (String.char_code_at (-1) sur)
  let e0 = Option.with_default (-1) (String.char_code_at 0 empty)
  show [
    u0, u1, u2, u3, u4, u_neg, e0,
    read_all empty, read_all ascii, read_all cyr, read_all bmp, read_all sur,
  ]

read_pair : String -> String
let read_pair s =
  let a = Option.with_default (-1) (String.char_code_at 0 s)
  let b = Option.with_default (-1) (String.char_code_at 1 s)
  let c = Option.with_default (-1) (String.char_code_at (-1) s)
  show [a, b, c]

lone_surrogate : Unit -> String
let lone_surrogate () =
  let lone = String.slice 1 2 "A😀Б"
  read_pair lone

shapes_pipes_and_eager : Unit ->{State} String
let shapes_pipes_and_eager () =
  let log = Ref.make ""
  let mark label x =
    Ref.set log (Ref.get log ++ label)
    x
  // Eager fallback must run even when Some is taken; left-to-right args
  let a = Option.with_default (mark "D" 99) (String.char_code_at (mark "I" 0) (mark "S" "AB"))
  // Piped form: subject evaluated before index, fallback eager
  let b = mark "P" "XY" |> String.char_code_at (mark "J" 1) |> Option.with_default (mark "F" 77)
  // Presence checks: Some _ / None and None / _
  let p1 = match String.char_code_at 0 "Z" with
    | Some _ -> 10
    | None -> 20
  let p2 = match String.char_code_at 5 "Z" with
    | None -> 30
    | _ -> 40
  // Escaping and multiply-used Option must stay an ordinary Option
  let opt = String.char_code_at 1 "HI"
  let e1 = Option.with_default 0 opt
  let e2 = match opt with
    | Some v -> v
    | None -> -1
  let pair = (opt, 1)
  let e3 = match pair with
    | (Some v, _) -> v
    | (None, _) -> -1
  Ref.get log ++ ":" ++ show [a, b, p1, p2, e1, e2, e3]

shadowed_binding : Unit -> Int
let shadowed_binding () =
  let char_code_at i _s = Some (i + 700)
  let a = Option.with_default 0 (char_code_at 5 "ABC")
  let b = match char_code_at (-1) "" with
    | Some v -> v
    | None -> -1
  a + b

sandbox_fuel_exhaustion : Int -> Int
let sandbox_fuel_exhaustion n =
  let text = String.repeat n "A"
  let mut i = 0
  let mut total = 0
  while i < n do
    total = total + Option.with_default 0 (String.char_code_at i text)
    i = i + 1
  total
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

fn measure_scan_and_fln(program: &Program, entry_scan: &Name, entry_fln: &Name) {
    let scan_t1 = engine::prepare(program, entry_scan).expect("scan T1");
    let scan_t2 = native::prepare(program, entry_scan).expect("scan T2");
    let (s1, sd1, sf1, sa1, sm1) = run_t1_rendered(&scan_t1, vec![Value::Int(64), Value::Int(4)]);
    let (s2, sc2, sa2, sm2) = run_t2_rendered(&scan_t2, vec![Value::Int(64), Value::Int(4)]);
    assert_eq!(s1, s2);
    eprintln!(
        "[#2111 scan_by_places] T1: time={sm1:.2}ms disp={sd1} frames={sf1} allocs={sa1} | T2: time={sm2:.2}ms region_calls={} bailouts={} allocs={sa2}",
        sc2.region_calls, sc2.region_bailouts
    );

    let fln_t1 = engine::prepare(program, entry_fln).expect("fln T1");
    let fln_t2 = native::prepare(program, entry_fln).expect("fln T2");
    let (f1, fd1, ff1, fa1, fm1) = run_t1_rendered(&fln_t1, vec![Value::Int(32)]);
    let (f2, fc2, fa2, fm2) = run_t2_rendered(&fln_t2, vec![Value::Int(32)]);
    assert_eq!(f1, "32");
    assert_eq!(f2, "32");
    eprintln!(
        "[#2111 fln_parse_bench] T1: time={fm1:.2}ms disp={fd1} frames={ff1} allocs={fa1} | T2: time={fm2:.2}ms region_calls={} bailouts={} allocs={fa2}",
        fc2.region_calls, fc2.region_bailouts
    );
}

fn run_t2_scan_text(
    prep_t2: &native::Prepared,
    variant: i32,
    n: i32,
    reps: i32,
) -> (String, native::ExecutionCounters, usize, f64) {
    let n_len = usize::try_from(n).expect("positive");
    let mut h = Heap::new();
    let text_val = h
        .try_alloc_string("A".repeat(n_len), flick_vm_core::AsciiState::Unknown)
        .expect("alloc string");
    let start = Instant::now();
    let nat = native::execute_prepared_with_region_hook(
        &mut h,
        prep_t2,
        vec![
            Value::Int(variant),
            text_val,
            Value::Int(n),
            Value::Int(reps),
        ],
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
fn issue_2111_repro_counters_and_native_regions() {
    let entry_run = Name::new("CharCode.Repro", "run");
    let entry_scan_text = Name::new("CharCode.Repro", "scan_text");
    let entry_main = Name::new("CharCode.Repro", "run_main");
    let entry_scan = Name::new("CharCode.Repro", "scan_by_places");
    let entry_fln = Name::new("CharCode.Repro", "fln_parse_bench");
    let program = lower_source(
        REPRO_SRC,
        &[
            entry_run.clone(),
            entry_scan_text.clone(),
            entry_main.clone(),
            entry_scan.clone(),
            entry_fln.clone(),
        ],
    );
    let prep_t1 = engine::prepare(&program, &entry_run).expect("prepare T1");
    let prep_t2 = native::prepare(&program, &entry_scan_text).expect("prepare scan_text T2");
    let prep_main_t2 = native::prepare(&program, &entry_main).expect("prepare main T2");
    assert!(
        prep_t1.stats().string_char_code_at_branch >= 3,
        "expected fused StringCharCodeAtBranch for variants 1..=3, got {:?}",
        prep_t1.stats()
    );

    let n = 256;
    let reps = 40;
    let expected_sum = (65 * n * reps).to_string();
    let mut results = Vec::new();
    for variant in [0, 1, 2, 3] {
        let ref_small = run_ref(
            &program,
            &entry_run,
            vec![Value::Int(variant), Value::Int(32), Value::Int(2)],
        );
        assert_eq!(ref_small, (65 * 32 * 2).to_string());
        let (got1, disp1, frames1, allocs1, ms1) = run_t1_rendered(
            &prep_t1,
            vec![Value::Int(variant), Value::Int(n), Value::Int(reps)],
        );
        let (got2, c2, allocs2, ms2) = run_t2_scan_text(&prep_t2, variant, n, reps);
        let (got_main, cm, _, _) = run_t2_rendered(&prep_main_t2, vec![Value::Int(variant)]);

        assert_eq!(got1, expected_sum, "T1 wrong sum on variant {variant}");
        assert_eq!(got2, expected_sum, "T2 wrong sum on variant {variant}");
        assert_eq!(
            got_main, expected_sum,
            "T2 main wrong sum on variant {variant}"
        );
        eprintln!(
            "[#2111 variant={variant}] T1: time={ms1:.2}ms dispatches={disp1} frames={frames1} allocs={allocs1} | \
             T2: time={ms2:.2}ms dispatches={} region_calls={} region_bailouts={} main_region_calls={} allocs={allocs2}",
            c2.instructions_dispatched, c2.region_calls, c2.region_bailouts, cm.region_calls,
        );
        results.push((disp1, frames1, allocs1, c2, cm, allocs2));
    }

    measure_scan_and_fln(&program, &entry_scan, &entry_fln);

    for variant in [1usize, 2usize, 3usize] {
        let extra_frames = results[variant].1.saturating_sub(results[0].1);
        let extra_allocs = results[variant].2.saturating_sub(results[0].2);
        assert_eq!(
            extra_frames, 0,
            "variant {variant}: expected 0 extra frames"
        );
        assert_eq!(
            extra_allocs, 0,
            "variant {variant}: expected 0 extra allocs"
        );
        assert_eq!(
            results[variant].5, results[0].5,
            "variant {variant}: expected 0 extra T2 host allocs"
        );
        if native::is_native_regions_enabled() {
            assert_eq!(results[variant].3.region_bailouts, 0);
            assert_eq!(results[variant].3.loop_bailouts, 0);
            assert_eq!(results[variant].3.region_calls, results[0].3.region_calls);
            assert_eq!(results[variant].4.loop_bailouts, 0);
        }
    }
}

#[test]
fn boundaries_unicode_shapes_pipes_shadowing_and_fuel() {
    let entries = [
        Name::new("CharCode.Edge", "boundaries_and_unicode"),
        Name::new("CharCode.Edge", "lone_surrogate"),
        Name::new("CharCode.Edge", "shapes_pipes_and_eager"),
        Name::new("CharCode.Edge", "shadowed_binding"),
        Name::new("CharCode.Edge", "sandbox_fuel_exhaustion"),
        Name::new("CharCode.Edge", "read_pair"),
    ];
    let program = lower_source(EDGE_SRC, &entries);

    for entry in &entries[..4] {
        let expected = run_ref(&program, entry, vec![Value::Unit]);
        let prep_t1 = engine::prepare(&program, entry).expect("prepare T1");
        let prep_t2 = native::prepare(&program, entry).expect("prepare T2");
        let (got1, _, _, _, _) = run_t1_rendered(&prep_t1, vec![Value::Unit]);
        let (got2, c2, _, _) = run_t2_rendered(&prep_t2, vec![Value::Unit]);
        assert_eq!(got1, expected, "T1 mismatch on {entry:?}");
        assert_eq!(got2, expected, "T2 mismatch on {entry:?}");
        if entry.name == "boundaries_and_unicode" {
            assert!(
                got1.starts_with("\"[65, 55357, 56832, 1041, -1, -1, -1,"),
                "unexpected independent UTF-16 code units: {got1}"
            );
            if native::is_native_regions_enabled() {
                assert_eq!(c2.region_bailouts, 0, "T2 unicode boundary bailed out");
            }
        }
        if entry.name == "lone_surrogate" {
            assert_eq!(got1, "\"[55357, -1, -1]\"");
        }
        if entry.name == "shapes_pipes_and_eager" {
            assert_eq!(got1, "\"DISPJF:[65, 89, 10, 30, 73, 73, 73]\"");
        }
        if entry.name == "shadowed_binding" {
            assert_eq!(got1, "1404");
        }
    }

    // Exercise inline OBJ_UTF16 path directly in a Tier-2 native region (0 bailouts).
    let prep_utf16_t2 = native::prepare(&program, &entries[5]).expect("prepare read_pair T2");
    let mut h_utf16 = Heap::new();
    let lone_val = h_utf16.alloc_utf16(vec![0xD83D]);
    let nat_utf16 = native::execute_prepared_with_region_hook(
        &mut h_utf16,
        &prep_utf16_t2,
        vec![lone_val],
        10_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let rendered_utf16 = match &nat_utf16.report.outcome {
        ProgramOutcome::Returned(v) => render_value(&h_utf16, v).expect("render"),
        other => panic!("T2 utf16 fault: {other:?}"),
    };
    let _ = nat_utf16.report.outcome.release(&mut h_utf16);
    h_utf16.finish().expect("T2 utf16 leaks");
    assert_eq!(rendered_utf16, "\"[55357, -1, -1]\"");
    if native::is_native_regions_enabled() {
        assert_eq!(nat_utf16.counters.region_bailouts, 0);
        assert!(nat_utf16.counters.region_calls >= 1);
    }

    // Fuel exhaustion on fused loop stops cleanly without leaks.
    let mut limits = ResourceLimits::sandbox_defaults();
    limits.fuel = Some(500);
    limits.wall_time_ms = Some(10_000);
    limits.max_stack_depth = Some(16);
    let sandbox = SandboxConfig {
        limits,
        ..SandboxConfig::untrusted()
    };
    let mut h = Heap::new();
    let rep = engine::execute_sandboxed_program_outcome(
        &mut h,
        &program,
        &entries[4],
        vec![Value::Int(5000)],
        HostMode::Deterministic,
        &sandbox,
    )
    .expect("sandbox prepare");
    assert!(
        matches!(rep.outcome, ProgramOutcome::Fault(_)),
        "expected OutOfFuel fault, got {:?}",
        rep.outcome
    );
    let _ = rep.outcome.release(&mut h);
    h.finish().expect("fuel exhaustion leaks");
}

#[test]
fn session_hotswap_of_char_code_at_wrapper_takes_effect() {
    let src_v1 = r#"
module SwapCharCode exposing (code_at, run)
import Option
import String
code_at : Int -> String -> Int
let code_at i s = Option.with_default 0 (String.char_code_at i s)
run : Int
let run = code_at 1 "AB"
"#;
    let src_v2 = r#"
module SwapCharCode exposing (code_at, run)
import Option
import String
code_at : Int -> String -> Int
let code_at i s = Option.with_default 0 (String.char_code_at i s) + 100
run : Int
let run = code_at 1 "AB"
"#;
    let code_at_name = Name::new("SwapCharCode", "code_at");
    let run_name = Name::new("SwapCharCode", "run");
    let prog_v1 = lower_source(src_v1, &[run_name.clone(), code_at_name.clone()]);
    let prog_v2 = lower_source(src_v2, slice::from_ref(&code_at_name));

    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    assert_eq!(
        session.eval_declarations(
            &prog_v1,
            "SwapCharCode",
            slice::from_ref(&code_at_name),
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
                name: code_at_name,
                new_scheme: None,
            }],
        ))
        .expect("hot-swap code_at");
    assert_eq!(
        session.finish_step_eval(task).expect("finish run"),
        EvalOutcome::Value {
            rendered: "166".to_owned(),
            stdout: String::new(),
        }
    );
    assert_eq!(session.shutdown(), Ok(()));
}
