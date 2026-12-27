//! Regression tests and T1/T2 benchmarks for #2114: fuse single-use `List`
//! pipelines (`range -> map/filter -> fold_left`, etc.) into a single loop on
//! the VM while preserving evaluation order, first observable failure,
//! ownership, fuel exhaustion, cancellation, and multi-consumer fallback.

use std::io;
use std::path::{Path, PathBuf};
use std::slice;
use std::time::Instant;

use flick_core::diagnostics::Severity;
use flick_core::ir::memory::{ListCallbackIntrinsic, Name, Program};
use flick_core::opt::perceus;
use flick_core::source::SourceMap;
use flick_core::{build, project};
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook};
use flick_vm::engine::opcode::Instr;
use flick_vm::engine::{self, EngineMetrics, Prepared};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::{EvalOutcome, ExecutionTier, StepEvalOutcome, VmSession, render_value};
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

fn lower_source_with_mode(src: &str, entries: &[Name], list_fuse: bool) -> Program {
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
    let entry_refs: Vec<&Name> = entries.iter().collect();
    if list_fuse {
        perceus::lower_roots_with_declarations(modules.iter(), decls, &entry_refs)
            .expect("perceus lower (fused)")
    } else {
        perceus::lower_roots_with_declarations_without_list_fuse(modules.iter(), decls, &entry_refs)
            .expect("perceus lower (unfused)")
    }
}

const BENCH_SRC: &str = r"
module ListPipe.Bench exposing (
  range_map_filter_fold,
  explicit_loop,
  list_map_filter_fold,
  range_any_miss,
  range_fold_sum,
)

import List

range_map_filter_fold : Int -> Int -> Int
let range_map_filter_fold n reps =
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let ys = List.map (+ 1) (List.range 0 n)
    let zs = List.filter (_ % 2 == 0) ys
    let total = List.fold_left (fun acc x -> acc + 130 + x % 2) 0 zs
    acc_all = acc_all + total
    r = r + 1
  acc_all

explicit_loop : Int -> Int -> Int
let explicit_loop n reps =
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let mut total = 0
    let mut i = 0
    while i < n do
      let x = i + 1
      if x % 2 == 0 then
        total = total + 130 + x % 2
      i = i + 1
    acc_all = acc_all + total
    r = r + 1
  acc_all

list_map_filter_fold : Int -> Int -> Int
let list_map_filter_fold n reps =
  let xs = List.range 0 n
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let ys = List.map (+ 1) xs
    let zs = List.filter (_ % 2 == 0) ys
    let total = List.fold_left (fun acc x -> acc + 130 + x % 2) 0 zs
    acc_all = acc_all + total
    r = r + 1
  acc_all

range_any_miss : Int -> Int -> Int
let range_any_miss n reps =
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let hit = List.any (< 0) (List.range 0 n)
    if hit then
      acc_all = acc_all + 1
    r = r + 1
  acc_all

range_fold_sum : Int -> Int -> Int
let range_fold_sum n reps =
  let mut acc_all = 0
  let mut r = 0
  while r < reps do
    let s = List.fold_left (+) 0 (List.range 0 n)
    acc_all = acc_all + s
    r = r + 1
  acc_all
";

const EDGE_SRC: &str = r#"
module ListPipe.Edge exposing (
  edges_and_captures,
  heap_ownership,
  multi_consumer_kept,
  escaping_intermediate,
  competing_failures,
  short_circuit_failure,
  short_circuit_total_stops_early,
  fuel_pipeline,
)

import Int
import List
import String

edges_and_captures : Int -> String
let edges_and_captures scale =
  let empty1 =
    List.fold_left (+) 17 (List.filter (_ % 2 == 0) (List.map (+ 1) (List.range 5 5)))
  let empty2 =
    List.fold_left (+) 19 (List.map (* scale) (List.range 10 3))
  let all_filtered =
    List.fold_left (+) 23 (List.filter (> 1000) (List.map (+ scale) (List.range 0 20)))
  let prefix = "k" ++ show scale
  let captured =
    let ys = List.map (_ * scale + String.length prefix) (List.range 0 8)
    let zs = List.filter (> scale) ys
    List.fold_left (fun acc x -> acc + x + String.length prefix) 0 zs
  let piped =
    List.range 1 10
      |> List.map (* 2)
      |> List.filter (_ % 4 == 0)
      |> List.fold_left (+) 0
  let taken =
    List.fold_left (+) 0 (List.take 3 (List.filter (_ % 2 == 0) (List.range 1 20)))
  let fm =
    List.sum (List.filter_map (fun i -> if i % 3 == 0 then Some (i + 1) else None) (List.range 0 10))
  String.join "," [
    show empty1,
    show empty2,
    show all_filtered,
    show captured,
    show piped,
    show taken,
    show fm,
  ]

heap_ownership : Int -> String
let heap_ownership n =
  let tag = "item-" ++ show n ++ ":"
  let total_len =
    let strs = List.map (tag ++ show _1) (List.range 0 n)
    let long = List.filter (String.length _1 >= 8) strs
    List.fold_left (_1 + String.length _2) 0 long
  let pairs_sum =
    let recs = List.map (tag ++ show _1, _1 * 3) (List.range 0 n)
    let kept = List.filter (fun (_, v) -> v % 2 == 0) recs
    List.fold_left (fun acc (k, v) -> acc + v + String.length k) 0 kept
  show total_len ++ ":" ++ show pairs_sum

multi_consumer_kept : Int -> String
let multi_consumer_kept n =
  let ys = List.map (+ 1) (List.range 0 n)
  show (List.length ys) ++ ":" ++ show (List.sum ys)

escaping_intermediate : Int -> List Int
let escaping_intermediate n =
  let ys = List.map (+ 2) (List.range 0 n)
  let _ = List.fold_left (+) 0 ys
  ys

competing_failures : Int -> Int
let competing_failures k =
  let ys = List.map (fun x -> Int.unsafe_div 10 (x - k)) [0, 1]
  let zs = List.filter (fun x -> Int.unsafe_rem 10 (x + 10) == 0) ys
  List.length zs

short_circuit_failure : Int -> Bool
let short_circuit_failure k =
  let ys = List.map (fun x -> Int.unsafe_div 10 (x - k)) [0, 1]
  List.any (== -10) ys

short_circuit_total_stops_early : Int -> Bool
let short_circuit_total_stops_early n =
  List.any (> 10) (List.map (_ * 5 + 1) (List.range 0 n))

fuel_pipeline : Int -> Int
let fuel_pipeline n =
  let ys = List.map (+ 1) (List.range 0 n)
  let zs = List.filter (_ % 2 == 0) ys
  List.fold_left (+) 0 zs
"#;

fn format_outcome(heap: &mut Heap, outcome: ProgramOutcome) -> (String, bool) {
    let returned = matches!(outcome, ProgramOutcome::Returned(_));
    let out = match outcome {
        ProgramOutcome::Returned(v) => {
            let s = render_value(heap, &v).expect("render");
            heap.drop_value(v).expect("drop");
            s
        }
        ProgramOutcome::Failed(cause) => {
            let msg = first_defect_message(heap, cause.object_id())
                .expect("cause query")
                .unwrap_or_else(|| "Failed(non-defect)".to_owned());
            heap.drop_cause(cause).expect("drop cause");
            format!("Defect({msg})")
        }
        other => {
            let s = format!("{other:?}");
            other.release(heap).expect("release");
            s
        }
    };
    (out, returned)
}

fn ints(xs: &[i32]) -> Vec<Value> {
    xs.iter().copied().map(Value::Int).collect()
}

fn run_ref(program: &Program, entry: &Name, args: &[i32], fuel: u64) -> String {
    let mut heap = Heap::new();
    let rep = reference::execute_program_outcome(&mut heap, program, entry, ints(args), fuel);
    let (out, _) = format_outcome(&mut heap, rep.outcome);
    heap.finish().expect("reference leak");
    out
}

fn run_t1(prep: &Prepared, args: &[i32], fuel: u64) -> (String, EngineMetrics, usize, bool) {
    let mut heap = Heap::new();
    let (rep, metrics) = engine::execute_prepared_outcome_measured(
        &mut heap,
        prep,
        ints(args),
        fuel,
        HostMode::Deterministic,
    );
    let (out, returned) = format_outcome(&mut heap, rep.outcome);
    let hs = heap.finish().expect("t1 leak");
    assert_eq!(hs.live_objects, 0);
    (out, metrics, hs.allocations, returned)
}

fn run_t2(prep: &native::Prepared, args: &[i32], fuel: u64) -> (String, ExecutionCounters, usize) {
    let mut heap = Heap::new();
    let nat = native::execute_prepared_with_region_hook(
        &mut heap,
        prep,
        ints(args),
        fuel,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let allocs = heap.stats().allocations;
    let (out, _) = format_outcome(&mut heap, nat.report.outcome);
    heap.finish().expect("t2 leak");
    (out, nat.counters, allocs)
}

fn makes_mapped_list(prep: &Prepared) -> bool {
    let map = ListCallbackIntrinsic::Map;
    (prep.functions.iter().flat_map(|f| &f.instructions))
        .any(|instr| matches!(instr, Instr::ListCb { op, .. } if *op == map))
}

fn bc_instrs(prep: &Prepared) -> usize {
    prep.functions.iter().map(|f| f.instructions.len()).sum()
}

fn assert_all_tiers_agree(
    src: &str,
    module: &str,
    func: &str,
    args: &[i32],
    expected: Option<&str>,
) {
    let entry = Name::new(module, func);
    let fused_prog = lower_source_with_mode(src, slice::from_ref(&entry), true);
    let unfused_prog = lower_source_with_mode(src, slice::from_ref(&entry), false);
    let prep_fused = engine::prepare(&fused_prog, &entry).expect("prep fused");
    let prep_unfused = engine::prepare(&unfused_prog, &entry).expect("prep unfused");
    let prep_t2 = native::prepare(&fused_prog, &entry).expect("prep t2");

    let ref_unfused = run_ref(&unfused_prog, &entry, args, 20_000_000);
    let ref_fused = run_ref(&fused_prog, &entry, args, 20_000_000);
    let (t1_unfused, _, _, _) = run_t1(&prep_unfused, args, 20_000_000);
    let (t1_fused, _, _, _) = run_t1(&prep_fused, args, 20_000_000);
    let (t2_fused, _, _) = run_t2(&prep_t2, args, 20_000_000);

    if let Some(exp) = expected {
        assert_eq!(ref_unfused, exp, "{func} ref_unfused");
    }
    assert_eq!(ref_fused, ref_unfused, "{func} ref fused vs unfused");
    assert_eq!(t1_unfused, ref_unfused, "{func} t1 unfused vs ref");
    assert_eq!(t1_fused, ref_unfused, "{func} t1 fused vs ref");
    assert_eq!(t2_fused, ref_unfused, "{func} t2 fused vs ref");
}

#[test]
fn range_map_filter_fold_eliminates_intermediate_lists_and_matches_control() {
    let entry = Name::new("ListPipe.Bench", "range_map_filter_fold");
    let fused = lower_source_with_mode(BENCH_SRC, slice::from_ref(&entry), true);
    let unfused = lower_source_with_mode(BENCH_SRC, slice::from_ref(&entry), false);
    let prep_on = engine::prepare(&fused, &entry).expect("prep on");
    let prep_off = engine::prepare(&unfused, &entry).expect("prep off");
    let prep_t2 = native::prepare(&fused, &entry).expect("prep t2");

    let args = [256, 20];
    let args0 = [256, 0];
    let (out_off, _, _, ok_off) = run_t1(&prep_off, &args, 50_000_000);
    let (out_on, metrics_on, allocs_on, ok_on) = run_t1(&prep_on, &args, 50_000_000);
    let (_, base_metrics_on, base_allocs_on, _) = run_t1(&prep_on, &args0, 50_000_000);

    assert!(ok_off && ok_on);
    assert!(makes_mapped_list(&prep_off) && !makes_mapped_list(&prep_on));
    assert_eq!(out_off, "332800");
    assert_eq!(out_on, "332800");
    assert!(
        allocs_on - base_allocs_on <= 40,
        "fused pipeline must allocate only O(reps) loop vars (0 per element), got {}",
        allocs_on - base_allocs_on
    );
    assert!(
        metrics_on.frames - base_metrics_on.frames <= 20,
        "fused pipeline must push only 1 loop frame per pass (0 per element), got {}",
        metrics_on.frames - base_metrics_on.frames
    );

    let (t2_out, c2, _) = run_t2(&prep_t2, &args, 50_000_000);
    assert_eq!(t2_out, "332800");
    assert!(c2.region_calls >= 1, "expected native region call: {c2:?}");
    assert_eq!(c2.region_bailouts, 0, "expected 0 T2 bailouts: {c2:?}");

    let ctrl = Name::new("ListPipe.Bench", "explicit_loop");
    let ctrl_prog = lower_source_with_mode(BENCH_SRC, slice::from_ref(&ctrl), true);
    let ctrl_prep = engine::prepare(&ctrl_prog, &ctrl).expect("prep ctrl");
    let (_, ctrl_metrics, _, _) = run_t1(&ctrl_prep, &args, 50_000_000);
    assert!(metrics_on.dispatches <= ctrl_metrics.dispatches);
    assert_eq!(run_ref(&ctrl_prog, &ctrl, &args, 50_000_000), "332800");
}

#[test]
fn edges_captures_ownership_failures_and_negative_cases_match_reference() {
    for (func, arg, exp) in [
        ("edges_and_captures", 3, Some("\"17,19,23,112,40,12,22\"")),
        ("heap_ownership", 12, Some("\"110:145\"")),
        ("multi_consumer_kept", 10, Some("\"10:55\"")),
        ("escaping_intermediate", 5, Some("[2, 3, 4, 5, 6]")),
        (
            "competing_failures",
            1,
            Some("Defect(Int.unsafe_div: division by zero)"),
        ),
        (
            "short_circuit_failure",
            1,
            Some("Defect(Int.unsafe_div: division by zero)"),
        ),
        ("short_circuit_total_stops_early", 1000, Some("true")),
    ] {
        assert_all_tiers_agree(EDGE_SRC, "ListPipe.Edge", func, &[arg], exp);
    }
    let mc = Name::new("ListPipe.Edge", "multi_consumer_kept");
    let mc_prog = lower_source_with_mode(EDGE_SRC, slice::from_ref(&mc), true);
    let mc_prep = engine::prepare(&mc_prog, &mc).expect("prep mc");
    assert!(
        makes_mapped_list(&mc_prep),
        "multi-consumer must keep list materialization"
    );
}

#[test]
fn fuel_exhaustion_and_session_cancellation_cleanly_release_heap() {
    let entry = Name::new("ListPipe.Edge", "fuel_pipeline");
    let prog = lower_source_with_mode(EDGE_SRC, slice::from_ref(&entry), true);
    let prep = engine::prepare(&prog, &entry).expect("prep fuel");
    let (out, _, _, returned) = run_t1(&prep, &[10_000], 200);
    assert!(
        !returned && out.contains("OutOfFuel"),
        "expected OutOfFuel, got {out}"
    );

    let cancel_src = r"
module ListPipe.Cancel exposing (run)
import List
run : Int
let run =
  let ys = List.map (+ 1) (List.range 0 500)
  let zs = List.filter (_ % 2 == 0) ys
  List.fold_left (+) 0 zs
";
    let run_name = Name::new("ListPipe.Cancel", "run");
    let cprog = lower_source_with_mode(cancel_src, slice::from_ref(&run_name), true);
    let mut session = VmSession::with_host_mode(HostMode::Deterministic);
    session.set_tier(ExecutionTier::Engine);
    assert_eq!(
        session.eval_declarations(&cprog, "ListPipe.Cancel", &[], None, None),
        EvalOutcome::Declaration {
            stdout: String::new()
        }
    );
    let task = session
        .start_step_existing(&run_name, ExecutionTier::Engine)
        .expect("start");
    assert!(matches!(
        session.step_eval(task, 50).expect("step"),
        StepEvalOutcome::Running { .. }
    ));
    session.cancel_step_eval(task).expect("cancel");
    assert_eq!(session.shutdown(), Ok(()));
}

fn median_ns(mut run: impl FnMut(&[i32]), args: &[i32], args0: &[i32], elems: f64) -> f64 {
    let mut times = Vec::with_capacity(7);
    for _ in 0..7 {
        let t0 = Instant::now();
        run(args);
        let dt = t0.elapsed().as_secs_f64() * 1e9;
        let t00 = Instant::now();
        run(args0);
        let dt0 = t00.elapsed().as_secs_f64() * 1e9;
        times.push((dt - dt0).max(0.0) / elems);
    }
    times.sort_by(f64::total_cmp);
    times[times.len() / 2]
}

fn per_elem(delta: u64, elems: f64) -> f64 {
    f64::from(u32::try_from(delta).expect("delta fits u32")) / elems
}

#[test]
#[ignore = "timing benchmark; run with cargo test -p flick-vm --test list_pipeline_fused --profile e2e -- --ignored --nocapture"]
fn measure_list_pipeline_fusion_t1_and_t2() {
    let (count, reps) = (256_i32, 20_i32);
    let elems = f64::from(count * reps);
    let (args, args0) = ([count, reps], [count, 0]);
    for (name, expected) in [
        ("range_map_filter_fold", "332800"),
        ("explicit_loop", "332800"),
        ("list_map_filter_fold", "332800"),
        ("range_any_miss", "0"),
        ("range_fold_sum", "652800"),
    ] {
        let entry = Name::new("ListPipe.Bench", name);
        let prog_off = lower_source_with_mode(BENCH_SRC, slice::from_ref(&entry), false);
        let prog_on = lower_source_with_mode(BENCH_SRC, slice::from_ref(&entry), true);
        let prep_off = engine::prepare(&prog_off, &entry).expect("prep off");
        let prep_on = engine::prepare(&prog_on, &entry).expect("prep on");
        let t2_off_p = native::prepare(&prog_off, &entry).expect("t2 off");
        let t2_on_p = native::prepare(&prog_on, &entry).expect("t2 on");

        let meas_t1 = |prep: &Prepared| {
            let (out, metrics, allocs, _) = run_t1(prep, &args, 50_000_000);
            assert_eq!(out, expected);
            let (_, base_metrics, base_allocs, _) = run_t1(prep, &args0, 50_000_000);
            let ns = median_ns(
                |xs| {
                    let mut heap = Heap::new();
                    let rep = engine::execute_prepared_outcome(
                        &mut heap,
                        prep,
                        ints(xs),
                        50_000_000,
                        HostMode::Deterministic,
                    );
                    rep.outcome.release(&mut heap).expect("release");
                    heap.finish().expect("finish");
                },
                &args,
                &args0,
                elems,
            );
            (
                per_elem(metrics.dispatches - base_metrics.dispatches, elems),
                per_elem((allocs - base_allocs) as u64, elems),
                per_elem(metrics.frames - base_metrics.frames, elems),
                ns,
            )
        };
        let meas_t2 = |prep: &native::Prepared| {
            let (out, counters, _) = run_t2(prep, &args, 50_000_000);
            assert_eq!(out, expected);
            let ns = median_ns(
                |xs| {
                    let mut heap = Heap::new();
                    let nat = native::execute_prepared_with_region_hook(
                        &mut heap,
                        prep,
                        ints(xs),
                        50_000_000,
                        HostMode::Deterministic,
                        RegionBailoutHook::None,
                    );
                    nat.report.outcome.release(&mut heap).expect("release");
                    heap.finish().expect("finish");
                },
                &args,
                &args0,
                elems,
            );
            (ns, counters.region_calls, counters.region_bailouts)
        };

        let (disp_off, alloc_off, frame_off, ns_off) = meas_t1(&prep_off);
        let (disp_on, alloc_on, frame_on, ns_on) = meas_t1(&prep_on);
        let (t2_off, reg_off, bail_off) = meas_t2(&t2_off_p);
        let (t2_on, reg_on, bail_on) = meas_t2(&t2_on_p);
        println!(
            "{name:22} bc {:4}->{:4} | T1 d={disp_off:5.2}->{disp_on:5.2} a={alloc_off:4.2}->{alloc_on:4.2} f={frame_off:4.2}->{frame_on:4.2} {ns_off:6.1}->{ns_on:6.1} ns | T2 {t2_off:6.1}->{t2_on:6.1} ns (r={reg_off}->{reg_on},b={bail_off}->{bail_on})",
            bc_instrs(&prep_off),
            bc_instrs(&prep_on),
        );
    }
}
