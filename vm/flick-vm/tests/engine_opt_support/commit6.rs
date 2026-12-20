//! Benchmark and runtime guard fallback tests for `#981` Commit 6
//! (fused integer calls under `try` and pure `Unit` `OpClass::Tail` arm scalar
//! result memoization, plus end-to-end 6-pass `examples/mtl` summary).

use flick_core::ir::memory::Name;
use flick_vm::engine::{
    self, PrepareOpts, execute_prepared_outcome_measured, execute_prepared_outcome_with_guard_fail,
};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};

use super::{
    lower_mtl_with_bench, lower_standalone, prepare_ab, run_engine_guard_fail, run_engine_measured,
    run_reference_rendered,
};

const MTL_FINAL_BENCH_SRC: &str = r#"
module App.OptBench6 exposing (run_plan_batch)

import App.Plan as Plan

run_plan_batch : Int -> Int
let run_plan_batch rounds =
  let cfg = { budget = 60.0; overhead = 0.0 }
  let items = ["docs", "tests", "lint"]
  let mut i = 0
  let mut ok_count = 0
  while i < rounds do
    match Plan.plan cfg items with
    | (Some _, _) ->
      ok_count = ok_count + 1
    | (None, _) -> ()
    i = i + 1
  ok_count
"#;

const TRY_UNIT_BENCH_SRC: &str = r#"
module TryUnitBench exposing (
  run_bench,
  run_defect_uncaught,
  run_unmatched_reraise,
  run_mutable_unit_arm,
  run_echo_unit_arm,
  run_try_unused_capture
)

import Int
import Ref

effect Config =
  limit : Unit ->{} Int

type error BadInput = BadInput Int
  deriving Show

type error UnhandledRow = UnhandledRow Int
  deriving Show

derive_limit : Int ->{} Int
let derive_limit seed =
  let mut k = 1
  let mut acc = seed
  while k <= 20 do
    acc = acc + (k * 3)
    k = k + 1
  acc

check_row : Int -> Int ->{; BadInput} Int
let check_row max_allowed raw =
  if raw < 0 || raw > max_allowed then
    Fail.fail (BadInput raw)
  else
    (raw * 3) + 7

with_config : Int -> (Unit ->{Config | r; e} a) ->{r; e} a
let with_config base_seed body =
  // Pure `Unit` tail arm capturing immutable `Int` `base_seed`: evaluated on
  // the first `Config.limit ()` call and scalar-memoized across the remaining
  // 4,999 iterations in the same handler installation!
  try body () with
  | Config.limit () -> derive_limit base_seed

validate_rows : Int ->{Config} Int
let validate_rows n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    let cap = Config.limit ()
    // Every 10th row (`i % 10 == 0`) produces a negative `raw` (`-25`),
    // exercising the `BadInput` `try` recovery selector; the other 90% of rows
    // execute `check_row` speculatively in stack registers under `TryCall`!
    let raw = if (i % 10) == 0 then 0 - 25 else (i * 3) % 500
    let val =
      try check_row cap raw with
      | BadInput bad -> 0 - bad
    acc = acc + val
    i = i + 1
  acc

run_bench : Int ->{} Int
let run_bench n =
  with_config 400 (fun () -> validate_rows n)

div_or_fail : Int -> Int ->{; BadInput} Int
let div_or_fail denom x =
  if x < 0 then
    Fail.fail (BadInput x)
  else
    Int.unsafe_div x denom

run_defect_uncaught : Int ->{} Int
let run_defect_uncaught denom =
  // `denom = 0` triggers a division-by-zero language defect inside `TryCall`,
  // which `try` MUST NEVER catch!
  let numer = denom + (100 - denom)
  try div_or_fail denom numer with
  | BadInput v -> v

raise_unhandled : Int ->{; BadInput, UnhandledRow} Int
let raise_unhandled x =
  if x < 0 then
    Fail.fail (UnhandledRow (0 - x))
  else
    x + 1

run_unmatched_reraise : Int ->{; UnhandledRow} Int
let run_unmatched_reraise x =
  // Partial `try` handles `BadInput` only; `UnhandledRow` must re-raise!
  try raise_unhandled x with
  | BadInput v -> v

run_mutable_unit_arm : Unit ->{State} Int
let run_mutable_unit_arm () =
  // `Unit` tail arm capturing a mutable `Ref` cell MUST NOT be memoized!
  let cell = Ref.make 0
  try
    let a = Config.limit ()
    let b = Config.limit ()
    let c = Config.limit ()
    let d = Config.limit ()
    a + b + c + d
  with
  | Config.limit () ->
    let next = Ref.get cell + 1
    Ref.set cell next
    next

run_echo_unit_arm : Unit ->{} Int
let run_echo_unit_arm () =
  // `Unit` tail arm calling `echo` (`DebugIntrinsic::Echo`) MUST NOT be memoized!
  try
    let a = Config.limit ()
    let b = Config.limit ()
    a + b
  with
  | Config.limit () ->
    let _ = echo 7
    7

run_try_unused_capture : Int ->{} Int
let run_try_unused_capture raw =
  // `try` body captures heap-allocated `label` only to ignore it; must not leak!
  let label = show raw ++ "-unused-heap-label"
  try
    let _ = label
    check_row 100 raw
  with
  | BadInput v -> 0 - v
"#;

#[test]
fn commit6_try_call_and_unit_tail_memo_collapse_validation_and_end_to_end_mtl() {
    let entry = Name::new("TryUnitBench", "run_bench");
    let prog = lower_standalone(TRY_UNIT_BENCH_SRC, &[&entry]);
    let rows = 5_000;
    let expected = run_reference_rendered(&prog, &entry, vec![Value::Int(rows)], 80_000_000);

    let opts_c5 = PrepareOpts {
        closed_dict_pool: true,
        closure_spec: true,
        short_apply: true,
        owned_proj: true,
        scalar_handlers: true,
        ..PrepareOpts::fused_only()
    };
    let opts_c6 = PrepareOpts::all();
    let (prep_c5, prep_c6) = prepare_ab(&prog, &entry, opts_c5, opts_c6);
    assert!(
        prep_c6.stats().try_call > 0 && prep_c6.stats().perform_unit_memo > 0,
        "expected TryCall and PerformUnitMemo sites in TryUnitBench, got {:?}",
        prep_c6.stats()
    );

    let (out_c5, heap_c5, vm_c5) =
        run_engine_measured(&prep_c5, |_| vec![Value::Int(rows)], 80_000_000);
    let (out_c6, heap_c6, vm_c6) =
        run_engine_measured(&prep_c6, |_| vec![Value::Int(rows)], 80_000_000);
    assert_eq!(out_c5, expected);
    assert_eq!(out_c6, expected);
    assert_eq!(vm_c6.guard_fallbacks, 0);

    eprintln!(
        "[#981 Commit 6 - TryUnitBench x{rows}]\n  \
         before (c5): allocs={} dups={} drops={} dispatches={} frames={}\n  \
         after  (c6): allocs={} dups={} drops={} dispatches={} frames={}",
        heap_c5.allocations,
        heap_c5.dups,
        heap_c5.drops,
        vm_c5.dispatches,
        vm_c5.frames,
        heap_c6.allocations,
        heap_c6.dups,
        heap_c6.drops,
        vm_c6.dispatches,
        vm_c6.frames,
    );

    // Under #1819, in-place tail-call frame reuses count as 0 pushed frames
    // (previously `c5` counted ~15k tail reuses on `derive_limit`/`check_row`),
    // so `c5 -> c6` eliminates ~10k real frame pushes (`25,510 -> 15,505`) while
    // `c6` also eliminates ~20k allocs and ~880k dispatches.
    assert!(
        heap_c6.allocations + 9_000 <= heap_c5.allocations
            && vm_c6.frames + 9_500 <= vm_c5.frames
            && vm_c6.dispatches + 400_000 <= vm_c5.dispatches,
        "expected Commit 6 to cut >=9k allocs, >=9.5k pushed frames, and >=400k dispatches ({heap_c6:?}/{vm_c6:?} vs {heap_c5:?}/{vm_c5:?})"
    );

    // End-to-end 6-pass check on `examples/mtl` (`PrepareOpts::fused_only() -> PrepareOpts::all()`)
    let mtl_entry = Name::new("App.OptBench6", "run_plan_batch");
    let mtl_prog = lower_mtl_with_bench(Some(("OptBench6.fl", MTL_FINAL_BENCH_SRC)), &[&mtl_entry]);
    let rounds = 40;
    let expected_mtl =
        run_reference_rendered(&mtl_prog, &mtl_entry, vec![Value::Int(rounds)], 50_000_000);
    let (mtl_base, mtl_all) = prepare_ab(
        &mtl_prog,
        &mtl_entry,
        PrepareOpts::fused_only(),
        PrepareOpts::all(),
    );
    let (out_base, heap_base, vm_base) =
        run_engine_measured(&mtl_base, |_| vec![Value::Int(rounds)], 50_000_000);
    let (out_opt, heap_opt, vm_opt) =
        run_engine_measured(&mtl_all, |_| vec![Value::Int(rounds)], 50_000_000);
    assert_eq!(out_base, expected_mtl);
    assert_eq!(out_opt, expected_mtl);

    eprintln!(
        "[#981 End-to-End 6-Pass Summary - App.Plan.plan x{rounds}]\n  \
         fused_only: allocs={} dups={} drops={} dispatches={} frames={}\n  \
         all_6_opts: allocs={} dups={} drops={} dispatches={} frames={}",
        heap_base.allocations,
        heap_base.dups,
        heap_base.drops,
        vm_base.dispatches,
        vm_base.frames,
        heap_opt.allocations,
        heap_opt.dups,
        heap_opt.drops,
        vm_opt.dispatches,
        vm_opt.frames,
    );
}

#[test]
fn commit6_defect_bypass_unmatched_reraise_mutable_ref_guard_and_force_fail() {
    // 1. Mutable `Ref`-capturing `Unit` tail arm MUST NOT be memoized (`1+2+3+4 = 10`).
    let mut_entry = Name::new("TryUnitBench", "run_mutable_unit_arm");
    let mut_prog = lower_standalone(TRY_UNIT_BENCH_SRC, &[&mut_entry]);
    let expected_mut = run_reference_rendered(&mut_prog, &mut_entry, vec![Value::Unit], 500_000);
    assert_eq!(expected_mut, "10");
    let mut_prep = engine::prepare(&mut_prog, &mut_entry).expect("prepare mut_prog");
    let (mut_out, _, _) = run_engine_measured(&mut_prep, |_| vec![Value::Unit], 500_000);
    assert_eq!(mut_out, "10");
    let (mut_ff, _, _) = run_engine_guard_fail(&mut_prep, |_| vec![Value::Unit], 500_000);
    assert_eq!(mut_ff, "10");

    // 2. `GuardMode::ForceFail` on `run_bench` falls back to original instructions cleanly.
    let bench_entry = Name::new("TryUnitBench", "run_bench");
    let bench_prog = lower_standalone(TRY_UNIT_BENCH_SRC, &[&bench_entry]);
    let expected_25 =
        run_reference_rendered(&bench_prog, &bench_entry, vec![Value::Int(25)], 2_000_000);
    let bench_prep = engine::prepare(&bench_prog, &bench_entry).expect("prepare bench_prog");
    let (ff_out, _, ff_m) = run_engine_guard_fail(&bench_prep, |_| vec![Value::Int(25)], 2_000_000);
    assert_eq!(ff_out, expected_25);
    assert!(ff_m.guard_fallbacks >= 50);

    // 3. Defects (`Int.unsafe_div _ 0`) inside `TryCall` MUST NEVER be caught by `try`!
    let def_entry = Name::new("TryUnitBench", "run_defect_uncaught");
    let def_prog = lower_standalone(TRY_UNIT_BENCH_SRC, &[&def_entry]);
    let def_prep = engine::prepare(&def_prog, &def_entry).expect("prepare def_prog");
    assert!(def_prep.stats().try_call > 0);
    let (ok_div, _, ok_m) = run_engine_measured(&def_prep, |_| vec![Value::Int(5)], 500_000);
    assert_eq!(ok_div, "20");
    assert_eq!(ok_m.guard_fallbacks, 0);

    let mut t0_heap = Heap::new();
    let t0_def = reference::execute_program_outcome(
        &mut t0_heap,
        &def_prog,
        &def_entry,
        vec![Value::Int(0)],
        500_000,
    );
    assert!(matches!(t0_def.outcome, ProgramOutcome::Failed(_)));
    let _ = t0_def.outcome.release(&mut t0_heap);
    t0_heap.finish().expect("t0 zero leaks");

    let mut t1_heap = Heap::new();
    let (t1_def, _) = execute_prepared_outcome_measured(
        &mut t1_heap,
        &def_prep,
        vec![Value::Int(0)],
        500_000,
        HostMode::Deterministic,
    );
    assert!(matches!(t1_def.outcome, ProgramOutcome::Failed(_)));
    let _ = t1_def.outcome.release(&mut t1_heap);
    t1_heap.finish().expect("t1 zero leaks");

    // 4. Unmatched ordinary error constructor (`UnhandledRow`) MUST re-raise!
    let unr_entry = Name::new("TryUnitBench", "run_unmatched_reraise");
    let unr_prog = lower_standalone(TRY_UNIT_BENCH_SRC, &[&unr_entry]);
    let unr_prep = engine::prepare(&unr_prog, &unr_entry).expect("prepare unr_prog");
    assert!(unr_prep.stats().try_call > 0);

    let mut u0_heap = Heap::new();
    let u0 = reference::execute_program_outcome(
        &mut u0_heap,
        &unr_prog,
        &unr_entry,
        vec![Value::Int(-7)],
        500_000,
    );
    assert!(matches!(u0.outcome, ProgramOutcome::Raised(_)));
    let _ = u0.outcome.release(&mut u0_heap);
    u0_heap.finish().expect("u0 zero leaks");

    let mut u1_heap = Heap::new();
    let (u1, _) = execute_prepared_outcome_measured(
        &mut u1_heap,
        &unr_prep,
        vec![Value::Int(-7)],
        500_000,
        HostMode::Deterministic,
    );
    assert!(matches!(u1.outcome, ProgramOutcome::Raised(_)));
    let _ = u1.outcome.release(&mut u1_heap);
    u1_heap.finish().expect("u1 zero leaks");

    let mut uff_heap = Heap::new();
    let (uff, _) = execute_prepared_outcome_with_guard_fail(
        &mut uff_heap,
        &unr_prep,
        vec![Value::Int(-7)],
        500_000,
        HostMode::Deterministic,
    );
    assert!(matches!(uff.outcome, ProgramOutcome::Raised(_)));
    let _ = uff.outcome.release(&mut uff_heap);
    uff_heap.finish().expect("uff zero leaks");
}

#[test]
fn commit6_impure_echo_arm_not_memoized_and_unused_try_capture_leak_free() {
    // 5. Impure `DebugIntrinsic::Echo` in a `Unit` tail arm MUST NOT be memoized!
    let echo_entry = Name::new("TryUnitBench", "run_echo_unit_arm");
    let echo_prog = lower_standalone(TRY_UNIT_BENCH_SRC, &[&echo_entry]);
    let mut echo0_heap = Heap::new();
    let echo0 = reference::execute_program_outcome(
        &mut echo0_heap,
        &echo_prog,
        &echo_entry,
        vec![Value::Unit],
        500_000,
    );
    let echo0_stderr = echo0.stderr.clone();
    let _ = echo0.outcome.release(&mut echo0_heap);
    echo0_heap.finish().expect("echo0 zero leaks");

    let echo_prep = engine::prepare(&echo_prog, &echo_entry).expect("prepare echo_prog");
    assert!(
        echo_prep.stats().perform_unit_memo == 0,
        "echo-calling Unit tail arm must not be memoized"
    );
    let mut echo1_heap = Heap::new();
    let echo1 = engine::execute_prepared_outcome(
        &mut echo1_heap,
        &echo_prep,
        vec![Value::Unit],
        500_000,
        HostMode::Deterministic,
    );
    assert_eq!(echo1.stderr, echo0_stderr);
    let _ = echo1.outcome.release(&mut echo1_heap);
    echo1_heap.finish().expect("echo1 zero leaks");

    // 6. `try` body dropping an unused heap capture MUST NOT leak on either path!
    let cap_entry = Name::new("TryUnitBench", "run_try_unused_capture");
    let cap_prog = lower_standalone(TRY_UNIT_BENCH_SRC, &[&cap_entry]);
    let cap_prep = engine::prepare(&cap_prog, &cap_entry).expect("prepare cap_prog");
    let (cap_ok, _, _) = run_engine_measured(&cap_prep, |_| vec![Value::Int(10)], 500_000);
    assert_eq!(cap_ok, "37");
    let (cap_err, _, _) = run_engine_measured(&cap_prep, |_| vec![Value::Int(-5)], 500_000);
    assert_eq!(cap_err, "5");
}
