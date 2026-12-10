//! Benchmark and runtime guard fallback tests for `#981` Commit 4
//! (`UnpackOwned`, intermediate constructor removal, and constructor retagging).

use flick_core::ir::memory::Name;
use flick_vm::engine::{self, PrepareOpts};
use flick_vm::reference::Value;

use super::{
    lower_mtl_with_bench, lower_standalone, prepare_ab, run_engine_guard_fail, run_engine_measured,
    run_reference_rendered,
};

const MTL_PLAN_BENCH_SRC: &str = r#"
module App.OptBench4 exposing (run_plan_batch)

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

const OWNED_PROJ_RETAG_SRC: &str = r#"
module OwnedProjRetag exposing (run_bench, run_shared_fallback)

type Stage =
  | Raw String Int Int
  | Validated String Int Int
  | Scored String Int Int

retag_stage : Stage -> Stage
let retag_stage st =
  match st with
  | Raw label a b -> Validated label (a + 1) (b + 2)
  | Validated label a b -> Scored label (a * 2) (b + a)
  | Scored label a b -> Raw label (a - b) (b + 1)

step_once : Stage -> Int
let step_once st =
  let s1 = retag_stage st
  let s2 = retag_stage s1
  // Intermediate constructor `(s2, 10)` immediately unpacked in same function.
  let (final_st, bonus) = (s2, 10)
  match final_st with
  | Raw _ a b -> a + b + bonus
  | Validated _ a b -> a + b + bonus
  | Scored _ a b -> a + b + bonus

run_bench : Int -> Int
let run_bench n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    acc = acc + step_once (Raw "item" i (i + 3))
    i = i + 1
  acc

consume_pair : Int -> (Int, Int) -> Int
let rec consume_pair depth pair =
  if depth <= 0 then
    let (a, b) = pair
    a + b
  else
    let (a, b) = pair
    consume_pair (depth - 1) (a + 1, b + 1)

run_shared_fallback : Int
let run_shared_fallback =
  let shared = (7, 11)
  consume_pair 0 shared + consume_pair 0 shared + step_once (Raw "shared" 7 11)
"#;

#[test]
fn commit4_owned_proj_and_retag_lower_mtl_and_adt_counters() {
    let mtl_entry = Name::new("App.OptBench4", "run_plan_batch");
    let mtl_prog = lower_mtl_with_bench(Some(("OptBench4.fl", MTL_PLAN_BENCH_SRC)), &[&mtl_entry]);
    let rounds = 40;
    let expected_mtl =
        run_reference_rendered(&mtl_prog, &mtl_entry, vec![Value::Int(rounds)], 50_000_000);

    let opts_c3 = PrepareOpts {
        closed_dict_pool: true,
        closure_spec: true,
        short_apply: true,
        ..PrepareOpts::fused_only()
    };
    let opts_c4 = PrepareOpts {
        owned_proj: true,
        ..opts_c3
    };
    let (mtl_c3, mtl_c4) = prepare_ab(&mtl_prog, &mtl_entry, opts_c3, opts_c4);
    assert!(
        mtl_c4.stats().unpack_owned > 0,
        "expected UnpackOwned sites on examples/mtl, got {:?}",
        mtl_c4.stats()
    );

    let (out_c3, heap_c3, vm_c3) =
        run_engine_measured(&mtl_c3, |_| vec![Value::Int(rounds)], 50_000_000);
    let (out_c4, heap_c4, vm_c4) =
        run_engine_measured(&mtl_c4, |_| vec![Value::Int(rounds)], 50_000_000);
    assert_eq!(out_c3, expected_mtl);
    assert_eq!(out_c4, expected_mtl);

    eprintln!(
        "[#981 Commit 4 - OwnedProj+Retag on App.Plan.plan x{rounds}]\n  \
         before (c3): allocs={} reuses={} dups={} drops={} dispatches={} frames={}\n  \
         after  (c4): allocs={} reuses={} dups={} drops={} dispatches={} frames={} fallbacks={}",
        heap_c3.allocations,
        heap_c3.reuses,
        heap_c3.dups,
        heap_c3.drops,
        vm_c3.dispatches,
        vm_c3.frames,
        heap_c4.allocations,
        heap_c4.reuses,
        heap_c4.dups,
        heap_c4.drops,
        vm_c4.dispatches,
        vm_c4.frames,
        vm_c4.guard_fallbacks,
    );
    assert!(
        heap_c4.dups < heap_c3.dups
            && heap_c4.drops < heap_c3.drops
            && vm_c4.dispatches < vm_c3.dispatches,
        "expected Commit 4 to lower dups/drops/dispatches on mtl ({heap_c4:?} / {vm_c4:?} vs {heap_c3:?} / {vm_c3:?})"
    );

    let adt_entry = Name::new("OwnedProjRetag", "run_bench");
    let adt_prog = lower_standalone(OWNED_PROJ_RETAG_SRC, &[&adt_entry]);
    let n = 1_000;
    let expected_adt =
        run_reference_rendered(&adt_prog, &adt_entry, vec![Value::Int(n)], 50_000_000);
    let (adt_before, adt_after) = prepare_ab(&adt_prog, &adt_entry, opts_c3, opts_c4);
    let (adt_out3, adt_h3, adt_vm3) =
        run_engine_measured(&adt_before, |_| vec![Value::Int(n)], 50_000_000);
    let (adt_out4, adt_h4, adt_vm4) =
        run_engine_measured(&adt_after, |_| vec![Value::Int(n)], 50_000_000);
    assert_eq!(adt_out3, expected_adt);
    assert_eq!(adt_out4, expected_adt);
    assert_eq!(adt_vm4.guard_fallbacks, 0);

    eprintln!(
        "[#981 Commit 4 - OwnedProjRetag x{n}]\n  \
         before (c3): allocs={} reuses={} dups={} drops={} dispatches={} frames={}\n  \
         after  (c4): allocs={} reuses={} dups={} drops={} dispatches={} frames={}",
        adt_h3.allocations,
        adt_h3.reuses,
        adt_h3.dups,
        adt_h3.drops,
        adt_vm3.dispatches,
        adt_vm3.frames,
        adt_h4.allocations,
        adt_h4.reuses,
        adt_h4.dups,
        adt_h4.drops,
        adt_vm4.dispatches,
        adt_vm4.frames,
    );
    assert!(
        adt_h4.allocations < adt_h3.allocations
            && adt_h4.dups < adt_h3.dups
            && adt_h4.drops < adt_h3.drops
            && adt_vm4.dispatches < adt_vm3.dispatches,
        "expected Commit 4 to lower allocations, dups, drops, and dispatches on OwnedProjRetag"
    );
}

#[test]
fn commit4_shared_rc_and_forced_guard_fallbacks() {
    let shared_entry = Name::new("OwnedProjRetag", "run_shared_fallback");
    let shared_prog = lower_standalone(OWNED_PROJ_RETAG_SRC, &[&shared_entry]);
    let expected = run_reference_rendered(&shared_prog, &shared_entry, Vec::new(), 500_000);

    let prep = engine::prepare(&shared_prog, &shared_entry).expect("prepare shared_prog");
    let (out, _, metrics) = run_engine_measured(&prep, |_| Vec::new(), 500_000);
    assert_eq!(out, expected);
    assert!(
        metrics.guard_fallbacks > 0,
        "expected natural shared rc > 1 fallback on UnpackOwned"
    );

    let (forced_out, _, forced_metrics) = run_engine_guard_fail(&prep, |_| Vec::new(), 500_000);
    assert_eq!(forced_out, expected);
    assert!(forced_metrics.guard_fallbacks > metrics.guard_fallbacks);

    let mtl_entry = Name::new("App.OptBench4", "run_plan_batch");
    let mtl_prog = lower_mtl_with_bench(Some(("OptBench4.fl", MTL_PLAN_BENCH_SRC)), &[&mtl_entry]);
    let expected_mtl =
        run_reference_rendered(&mtl_prog, &mtl_entry, vec![Value::Int(5)], 20_000_000);
    let mtl_c4 = engine::prepare(&mtl_prog, &mtl_entry).expect("prepare mtl c4");
    let (forced_mtl, _, mtl_fail_m) =
        run_engine_guard_fail(&mtl_c4, |_| vec![Value::Int(5)], 20_000_000);
    assert_eq!(forced_mtl, expected_mtl);
    assert!(mtl_fail_m.guard_fallbacks > 0);
}
