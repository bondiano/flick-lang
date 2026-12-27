//! End-to-end VM Reference + T1 Engine + T2 Native oracle, allocation,
//! traversal/callback-count, edge-case, report-inspection, and measurement
//! tests for `#2561` (array, byte, and iterator pipeline fusion).

use std::io;
use std::path::{Path, PathBuf};
use std::slice;
use std::time::Instant;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{Name, Program};
use flick_core::opt::perceus;
use flick_core::opt::{FusedLoopKind, FusionReport, FusionSkipReason};
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook};
use flick_vm::engine::{self, EngineMetrics, Prepared};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;
use flick_vm::stdlib::primitives::first_defect_message;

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

fn lower_source(src: &str, entries: &[Name], list_fuse: bool) -> (Program, FusionReport) {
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
    let refs: Vec<&Name> = entries.iter().collect();
    if list_fuse {
        perceus::lower_roots_with_declarations_and_fusion_report(modules.iter(), decls, &refs)
            .expect("lower fused")
    } else {
        let p =
            perceus::lower_roots_with_declarations_without_list_fuse(modules.iter(), decls, &refs)
                .expect("lower unfused");
        (p, FusionReport::default())
    }
}

fn fmt_outcome(heap: &mut Heap, outcome: ProgramOutcome) -> String {
    match outcome {
        ProgramOutcome::Returned(v) => {
            let s = render_value(heap, &v).expect("render");
            heap.drop_value(v).expect("drop");
            s
        }
        ProgramOutcome::Failed(cause) => {
            let msg = first_defect_message(heap, cause.object_id())
                .expect("cause")
                .unwrap_or_else(|| "Failed(non-defect)".to_owned());
            heap.drop_cause(cause).expect("drop cause");
            format!("Defect({msg})")
        }
        other => {
            let s = format!("{other:?}");
            other.release(heap).expect("release");
            s
        }
    }
}

fn ints(xs: &[i32]) -> Vec<Value> {
    xs.iter().copied().map(Value::Int).collect()
}

fn run_ref(prog: &Program, entry: &Name, args: &[i32]) -> String {
    let mut heap = Heap::new();
    let rep = reference::execute_program_outcome(&mut heap, prog, entry, ints(args), 30_000_000);
    let out = fmt_outcome(&mut heap, rep.outcome);
    heap.finish().expect("ref leak");
    out
}

fn run_t1(prep: &Prepared, args: &[i32]) -> (String, EngineMetrics, usize) {
    let mut heap = Heap::new();
    let (rep, m) = engine::execute_prepared_outcome_measured(
        &mut heap,
        prep,
        ints(args),
        30_000_000,
        HostMode::Deterministic,
    );
    let out = fmt_outcome(&mut heap, rep.outcome);
    let hs = heap.finish().expect("t1 leak");
    assert_eq!(hs.live_objects, 0);
    (out, m, hs.allocations)
}

fn run_t2(prep: &native::Prepared, args: &[i32]) -> (String, ExecutionCounters, usize) {
    let mut heap = Heap::new();
    let nat = native::execute_prepared_with_region_hook(
        &mut heap,
        prep,
        ints(args),
        30_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let allocs = heap.stats().allocations;
    let out = fmt_outcome(&mut heap, nat.report.outcome);
    heap.finish().expect("t2 leak");
    (out, nat.counters, allocs)
}

const SUITE_SRC: &str = r#"
module Pipe2561 exposing (
  bytes_pipeline, bytes_control, bytes_seq_early_exit,
  owned_slice_pipeline, owned_slice_control, owned_into_pipeline,
  seq_range_pipeline, seq_range_to_max, seq_from_take_fold, seq_unfold_pipeline,
  edge_empty_singleton_dups_wrap, aliased_view_snapshot,
  failing_order_competing, failing_order_short_circuit,
  effectful_cleanup_once, multi_consumer_bytes, opaque_seq_refused,
)

import Bytes
import Collections
import Int
import List
import Option
import OwnedArray
import Ref
import Result
import Scope
import Seq
import String

make_bytes : Int -> Bytes.Bytes
let make_bytes n =
  Result.with_default Bytes.empty (Bytes.from_list (List.map (fun i -> (i * 37 + 11) % 251) (List.range 0 n)))

bytes_pipeline : Int -> Int -> Int
let bytes_pipeline n reps =
  let bs = make_bytes n
  let mut acc = 0
  let mut r = 0
  while r < reps do
    acc = acc + (Bytes.to_list bs |> List.map (fun b -> b * 3 + 1) |> List.filter (_ % 2 == 0) |> List.map (+ 5) |> List.fold_left (+) 0)
    r = r + 1
  acc

bytes_control : Int -> Int -> Int
let bytes_control n reps =
  let bs = make_bytes n
  let mut acc = 0
  let mut r = 0
  while r < reps do
    let len = Bytes.length bs
    let mut s = 0
    let mut i = 0
    while i < len do
      let idx = i
      let b = if idx >= 0 && idx < Bytes.length bs then Bytes.get_proven idx bs else 0
      let x = b * 3 + 1
      if x % 2 == 0 then
        s = s + x + 5
      i = i + 1
    acc = acc + s
    r = r + 1
  acc

bytes_seq_early_exit : Int -> Int -> Int
let bytes_seq_early_exit n reps =
  let bs = make_bytes n
  let mut acc = 0
  let mut r = 0
  while r < reps do
    acc = acc + (Collections.to_seq bs |> Seq.take_while (!= 250) |> Seq.take 16 |> Seq.fold (+) 0)
    r = r + 1
  acc

owned_slice_pipeline : Int -> Int ->{Alloc, State} Int
let owned_slice_pipeline n reps =
  let arr = OwnedArray.initialize n (fun i -> i * 5 - 10)
  let (total, _) =
    OwnedArray.borrow arr (fun sl ->
      let mut acc = 0
      let mut r = 0
      while r < reps do
        acc = acc + (OwnedArray.slice_to_list sl |> List.map (+ 7) |> List.filter (_ % 2 == 0) |> List.map (* 2) |> List.fold_left (+) 0)
        r = r + 1
      acc
    )
  total

owned_slice_control : Int -> Int ->{Alloc, State} Int
let owned_slice_control n reps =
  let arr = OwnedArray.initialize n (fun i -> i * 5 - 10)
  let (total, _) =
    OwnedArray.borrow arr (fun sl ->
      let mut acc = 0
      let mut r = 0
      while r < reps do
        let len = OwnedArray.slice_length sl
        let mut s = 0
        let mut i = 0
        while i < len do
          let v = match OwnedArray.slice_get sl i with | Ok x -> x | Err _ -> 0
          let x = v + 7
          if x % 2 == 0 then
            s = s + x * 2
          i = i + 1
        acc = acc + s
        r = r + 1
      acc
    )
  total

owned_into_pipeline : Int -> Int ->{Alloc, State} Int
let owned_into_pipeline n reps =
  let mut acc = 0
  let mut r = 0
  while r < reps do
    let arr = OwnedArray.initialize n (+ 1)
    acc = acc + (OwnedArray.into_list arr |> List.take_while (<= n) |> List.filter (_ % 3 == 0) |> List.fold_left (+) 0)
    r = r + 1
  acc

seq_range_pipeline : Int -> Int -> Int
let seq_range_pipeline n reps =
  let mut acc = 0
  let mut r = 0
  while r < reps do
    acc = acc + (Seq.range 0 n |> Seq.map (fun i -> i * 3 + 1) |> Seq.filter (_ % 2 == 0) |> Seq.fold (+) 0)
    r = r + 1
  acc

seq_range_to_max : Int -> Int
let seq_range_to_max delta =
  Seq.range_to (2147483647 - delta) 2147483647 |> Seq.fold (fun a _ -> a + 1) 0

seq_from_take_fold : Int -> Int -> Int
let seq_from_take_fold start reps =
  let mut acc = 0
  let mut r = 0
  while r < reps do
    acc = acc + (Seq.from start |> Seq.filter (_ % 2 == 1) |> Seq.take 12 |> Seq.fold (+) 0)
    r = r + 1
  acc

seq_unfold_pipeline : Int -> Int -> Int
let seq_unfold_pipeline n reps =
  let mut acc = 0
  let mut r = 0
  while r < reps do
    acc = acc + (Seq.unfold (fun k -> if k < n then Some (k * 2 + 1, k + 1) else None) 0 |> Seq.take_while (< n) |> Seq.fold (+) 0)
    r = r + 1
  acc

edge_empty_singleton_dups_wrap : Int -> String
let edge_empty_singleton_dups_wrap _ =
  let e_b = Bytes.to_list Bytes.empty |> List.map (+ 1) |> List.fold_left (+) 0
  let s_b = Result.with_default Bytes.empty (Bytes.from_list [42]) |> Bytes.to_list |> List.map (* 2) |> List.fold_left (+) 0
  let e_s = Seq.empty |> Seq.map (+ 1) |> Seq.fold (+) 0
  let s_s = Seq.singleton 19 |> Seq.map (+ 2) |> Seq.fold (+) 0
  let dups = [5, 5, 5, 2, 5, 2] |> List.take_while (>= 2) |> List.count_by (== 5)
  let wrap = [2147483647, 1, 2] |> List.map (+ 1) |> List.fold_left (+) 0
  let fnd = Seq.range 0 100 |> Seq.map (* 7) |> Seq.find (> 20) |> Option.with_default (-1)
  let fst = Seq.from 100 |> Seq.filter (_ % 17 == 0) |> Seq.first |> Option.with_default (-1)
  String.join "," [show e_b, show s_b, show e_s, show s_s, show dups, show wrap, show fnd, show fst]

aliased_view_snapshot : Int ->{Alloc, State} Int
let aliased_view_snapshot n =
  let arr = OwnedArray.initialize n (+ 1)
  let (sum_snap, _) =
    OwnedArray.borrow arr (fun sl ->
      let snap = OwnedArray.slice_to_list sl
      let _ = OwnedArray.slice_set sl 0 9999
      List.fold_left (+) 0 snap
    )
  sum_snap

failing_order_competing : Int -> Int
let failing_order_competing _ =
  let ys = List.map (fun x -> Int.unsafe_div 100 (x - 1)) [0, 1]
  List.length (List.filter (fun x -> Int.unsafe_rem 100 (x + 100) == 0) ys)

failing_order_short_circuit : Int -> Int
let failing_order_short_circuit _ =
  let ys = List.map (fun x -> Int.unsafe_div 100 (x - 1)) [0, 1]
  List.length (List.take_while (< 0) ys)

effectful_cleanup_once : Int ->{Alloc, State} String
let effectful_cleanup_once n =
  let cleaned = Ref.make 0
  let visited = Ref.make 0
  let total =
    Scope.run (fun _ ->
      Scope.defer (fun _ -> Ref.set cleaned (Ref.get cleaned + 1))
      Seq.fold
        (fun acc x ->
          Ref.set visited (Ref.get visited + 1)
          acc + x)
        0
        (Seq.range 0 n)
    )
  show total ++ ":" ++ show (Ref.get visited) ++ ":" ++ show (Ref.get cleaned)

multi_consumer_bytes : Int -> String
let multi_consumer_bytes n =
  let xs = Bytes.to_list (make_bytes n)
  show (List.fold_left (+) 0 xs) ++ ":" ++ show (List.length xs) ++ ":" ++ show (List.count_by (> 100) xs)

run_opaque_seq : Seq Int -> Int
let run_opaque_seq = Seq.fold (+) 0 _

opaque_seq_refused : Int -> Int
let opaque_seq_refused n = run_opaque_seq (Seq.range 0 n)
"#;

fn assert_all_tiers(func: &str, args: &[i32], expected: Option<&str>) -> FusionReport {
    let entry = Name::new("Pipe2561", func);
    let (fused, report) = lower_source(SUITE_SRC, slice::from_ref(&entry), true);
    let (unfused, _) = lower_source(SUITE_SRC, slice::from_ref(&entry), false);
    let prep_f = engine::prepare(&fused, &entry).expect("prep fused");
    let prep_u = engine::prepare(&unfused, &entry).expect("prep unfused");
    let prep_t2 = native::prepare(&fused, &entry).expect("prep t2");

    let ref_u = run_ref(&unfused, &entry, args);
    let ref_f = run_ref(&fused, &entry, args);
    let (t1_u, _, _) = run_t1(&prep_u, args);
    let (t1_f, _, _) = run_t1(&prep_f, args);
    let (t2_f, _, _) = run_t2(&prep_t2, args);

    if let Some(exp) = expected {
        assert_eq!(ref_u, exp, "{func}");
    }
    assert_eq!(ref_f, ref_u, "{func} ref");
    assert_eq!(t1_u, ref_u, "{func} t1 unfused");
    assert_eq!(t1_f, ref_u, "{func} t1 fused");
    assert_eq!(t2_f, ref_u, "{func} t2 fused");
    report
}

fn allocs_per_elem(func: &str, n: i32, reps: i32, list_fuse: bool) -> (String, f64, u64) {
    let entry = Name::new("Pipe2561", func);
    let (prog, _) = lower_source(SUITE_SRC, slice::from_ref(&entry), list_fuse);
    let prep = engine::prepare(&prog, &entry).expect("prep");
    let (out, m1, a1) = run_t1(&prep, &[n, reps]);
    let (_, m0, a0) = run_t1(&prep, &[n, 0]);
    let delta = f64::from(u32::try_from(a1.saturating_sub(a0)).expect("u32")) / f64::from(n * reps);
    (out, delta, m1.dispatches.saturating_sub(m0.dispatches))
}

/// The fused pipeline allocates nothing for an item and takes no more steps than
/// the loop `ctrl`, written by hand.
fn assert_fused_like_loop(func: &str, ctrl: &str, n: i32, reps: i32) {
    let (unfused_out, _, _) = allocs_per_elem(func, n, reps, false);
    let (fused_out, fused_alloc, fused_d) = allocs_per_elem(func, n, reps, true);
    let (ctrl_out, _, ctrl_d) = allocs_per_elem(ctrl, n, reps, true);
    assert_eq!(fused_out, unfused_out, "{func}");
    assert_eq!(fused_out, ctrl_out, "{func} vs {ctrl}");
    assert!(fused_alloc < 0.05, "{func} {fused_alloc:.2}");
    assert!(fused_d < ctrl_d, "{func} {fused_d} vs {ctrl} {ctrl_d}");
}

#[test]
fn bytes_owned_array_and_seq_pipelines_fuse_with_zero_allocs_per_element() {
    let (n, reps) = (128, 12);
    assert_fused_like_loop("bytes_pipeline", "bytes_control", n, reps);
    assert_fused_like_loop("owned_slice_pipeline", "owned_slice_control", n, reps);

    for func in [
        "seq_range_pipeline",
        "seq_from_take_fold",
        "seq_unfold_pipeline",
        "bytes_seq_early_exit",
    ] {
        let (off, a_off, _) = allocs_per_elem(func, n, reps, false);
        let (on, a_on, _) = allocs_per_elem(func, n, reps, true);
        assert_eq!(on, off, "{func}");
        assert!(
            a_on < 0.05 && a_off > a_on + 0.1,
            "{func} {a_off:.2}->{a_on:.2}"
        );
    }

    // Early exit stops after exact O(k) dispatches regardless of Bytes length N.
    let (_, _, early_small) = allocs_per_elem("bytes_seq_early_exit", 64, 4, true);
    let (_, _, early_large) = allocs_per_elem("bytes_seq_early_exit", 1024, 4, true);
    assert_eq!(
        early_large, early_small,
        "early-exit Bytes seq must execute identical O(k) dispatches regardless of N"
    );

    for (func, args) in [
        ("bytes_pipeline", [64, 3]),
        ("owned_slice_pipeline", [64, 3]),
        ("owned_into_pipeline", [64, 3]),
        ("seq_range_pipeline", [64, 3]),
        ("seq_from_take_fold", [5, 3]),
        ("seq_unfold_pipeline", [64, 3]),
        ("bytes_seq_early_exit", [64, 3]),
    ] {
        let _ = assert_all_tiers(func, &args, None);
    }
}

#[test]
fn edge_cases_aliasing_error_order_cleanup_and_reports() {
    let _ = assert_all_tiers(
        "edge_empty_singleton_dups_wrap",
        &[0],
        Some("\"0,84,0,21,4,-2147483643,21,102\""),
    );
    let r_max = assert_all_tiers("seq_range_to_max", &[4], Some("5"));
    assert!(r_max.loop_count(FusedLoopKind::ScalarIndexLoop) >= 1);

    let r_alias = assert_all_tiers("aliased_view_snapshot", &[10], Some("55"));
    assert!(r_alias.reason_count(FusionSkipReason::AliasedMutableView) >= 1);

    let r_f1 = assert_all_tiers(
        "failing_order_competing",
        &[0],
        Some("Defect(Int.unsafe_div: division by zero)"),
    );
    assert!(r_f1.reason_count(FusionSkipReason::ChangedFailureOrder) >= 1);

    let r_f2 = assert_all_tiers(
        "failing_order_short_circuit",
        &[0],
        Some("Defect(Int.unsafe_div: division by zero)"),
    );
    assert!(r_f2.reason_count(FusionSkipReason::NonTotalCallback) >= 1);

    let r_clean = assert_all_tiers("effectful_cleanup_once", &[10], Some("\"45:10:1\""));
    assert!(r_clean.reason_count(FusionSkipReason::UnresolvedEffect) >= 1);

    let r_multi = assert_all_tiers("multi_consumer_bytes", &[16], None);
    assert!(r_multi.reason_count(FusionSkipReason::MultiConsumerMaterialized) >= 1);

    let r_opaque = assert_all_tiers("opaque_seq_refused", &[10], Some("45"));
    assert!(r_opaque.reason_count(FusionSkipReason::IteratorCleanupProtocol) >= 1);

    let roots = [
        Name::new("Pipe2561", "bytes_pipeline"),
        Name::new("Pipe2561", "owned_slice_pipeline"),
        Name::new("Pipe2561", "seq_unfold_pipeline"),
        Name::new("Pipe2561", "aliased_view_snapshot"),
        Name::new("Pipe2561", "opaque_seq_refused"),
    ];
    let (_, combined) = lower_source(SUITE_SRC, &roots, true);
    assert!(combined.loop_count(FusedLoopKind::BytesScalarLoop) >= 1);
    assert!(combined.loop_count(FusedLoopKind::OwnedArrayScalarLoop) >= 1);
    assert!(combined.loop_count(FusedLoopKind::IteratorStateLoop) >= 1);
    assert!(combined.reason_count(FusionSkipReason::AliasedMutableView) >= 1);
    assert!(combined.reason_count(FusionSkipReason::IteratorCleanupProtocol) >= 1);
}

fn sample_ns(elems: f64, mut f: impl FnMut()) -> f64 {
    let mut ts = Vec::with_capacity(5);
    for _ in 0..5 {
        let t = Instant::now();
        f();
        ts.push(t.elapsed().as_secs_f64() * 1e9 / elems);
    }
    ts.sort_by(f64::total_cmp);
    ts[2]
}

fn rate(delta: u64, elems: f64) -> f64 {
    f64::from(u32::try_from(delta).expect("u32")) / elems
}

#[test]
#[ignore = "benchmark probe; run with --profile e2e -- --ignored --nocapture"]
fn measure_pipeline_fusion_2561_vm() {
    let (n, reps) = (256, 20);
    let elems = f64::from(n * reps);
    for func in [
        "bytes_pipeline",
        "bytes_control",
        "owned_slice_pipeline",
        "owned_slice_control",
        "seq_range_pipeline",
        "seq_unfold_pipeline",
    ] {
        let entry = Name::new("Pipe2561", func);
        let (p_off, _) = lower_source(SUITE_SRC, slice::from_ref(&entry), false);
        let (p_on, _) = lower_source(SUITE_SRC, slice::from_ref(&entry), true);
        let prep_off = engine::prepare(&p_off, &entry).expect("prep off");
        let prep_on = engine::prepare(&p_on, &entry).expect("prep on");
        let t2_off = native::prepare(&p_off, &entry).expect("t2 off");
        let t2_on = native::prepare(&p_on, &entry).expect("t2 on");
        let (_, unfused_m, unfused_a) = run_t1(&prep_off, &[n, reps]);
        let (_, base_unfused_m, base_unfused_a) = run_t1(&prep_off, &[n, 0]);
        let (_, fused_m, fused_a) = run_t1(&prep_on, &[n, reps]);
        let (_, base_fused_m, base_fused_a) = run_t1(&prep_on, &[n, 0]);
        let t1_off = sample_ns(elems, || {
            let _ = run_t1(&prep_off, &[n, reps]);
        });
        let t1_on = sample_ns(elems, || {
            let _ = run_t1(&prep_on, &[n, reps]);
        });
        let t2_off_ns = sample_ns(elems, || {
            let _ = run_t2(&t2_off, &[n, reps]);
        });
        let t2_on_ns = sample_ns(elems, || {
            let _ = run_t2(&t2_on, &[n, reps]);
        });
        let bc_off: usize = prep_off
            .functions
            .iter()
            .map(|f| f.instructions.len())
            .sum();
        let bc_on: usize = prep_on.functions.iter().map(|f| f.instructions.len()).sum();
        let disp_off = rate(unfused_m.dispatches - base_unfused_m.dispatches, elems);
        let disp_on = rate(fused_m.dispatches - base_fused_m.dispatches, elems);
        let alloc_off = rate(unfused_a.saturating_sub(base_unfused_a) as u64, elems);
        let alloc_on = rate(fused_a.saturating_sub(base_fused_a) as u64, elems);
        println!(
            "{func:22} bc={bc_off:4}->{bc_on:4} disp={disp_off:5.2}->{disp_on:5.2} alloc/el={alloc_off:4.2}->{alloc_on:4.2} T1={t1_off:6.1}->{t1_on:6.1}ns T2={t2_off_ns:6.1}->{t2_on_ns:6.1}ns"
        );
    }
}
