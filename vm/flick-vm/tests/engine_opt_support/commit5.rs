//! Benchmark and runtime guard fallback tests for `#981` Commit 5
//! (straight-line/acyclic scalar integer `OpClass::Tail` handlers with
//! immutable integer captures folded at installation).

use flick_core::ir::memory::Name;
use flick_vm::engine::{
    self, PrepareOpts, execute_prepared_outcome_measured, execute_prepared_outcome_with_guard_fail,
};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};

use super::{
    lower_standalone, prepare_ab, run_engine_guard_fail, run_engine_measured,
    run_reference_rendered,
};

const SCALAR_HANDLER_BENCH_SRC: &str = r"
module ScalarHandlerBench exposing (run_bench, run_shadowed, run_div_zero_defect)

import Ref
import Int

effect Policy =
  validate : Int ->{} Int

with_bounds : Int -> Int -> Int -> (Unit ->{Policy | r; e} a) ->{r; e} a
let with_bounds min_bound max_bound weight body =
  // Installs a scalar tail handler capturing 3 immutable `Int`s (`min_bound`,
  // `max_bound`, `weight`) folded into immediate scalar constants once at
  // installation outside the 10,000-record loop!
  try body () with
  | Policy.validate x ->
    if x < min_bound then
      min_bound * weight
    else if x > max_bound then
      max_bound * weight
    else
      (x + min_bound) * weight

validate_batch : Int ->{Policy} Int
let validate_batch n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    let raw = (i * 7) - 500
    acc = acc + Policy.validate raw
    i = i + 1
  acc

run_bench : Int ->{} Int
let run_bench n =
  with_bounds 10 4000 3 (fun () -> validate_batch n)

run_shadowed : Unit ->{State} Int
let run_shadowed () =
  // Outer handler IS a folded scalar arm, while the inner handler shadows
  // `Policy.validate` with a stateful `Ref`-allocating arm (`scalar_arm: None`),
  // forcing `PerformScalar` inside `validate_batch` to fall back dynamically!
  with_bounds 5 100 2 (fun () ->
    let outer_one = Policy.validate 12
    let inner_sum =
      try validate_batch 8 with
      | Policy.validate x ->
        let cell = Ref.make (x + 1)
        Ref.get cell
    outer_one + inner_sum
  )

run_div_zero_defect : Int ->{} Int
let run_div_zero_defect divisor =
  try Policy.validate 100 with
  | Policy.validate x -> Int.unsafe_div x divisor
";

#[test]
fn commit5_scalar_int_handlers_collapse_10k_record_validation_loop() {
    let entry = Name::new("ScalarHandlerBench", "run_bench");
    let prog = lower_standalone(SCALAR_HANDLER_BENCH_SRC, &[&entry]);
    let records = 10_000;
    let expected = run_reference_rendered(&prog, &entry, vec![Value::Int(records)], 80_000_000);

    let opts_c4 = PrepareOpts {
        closed_dict_pool: true,
        closure_spec: true,
        short_apply: true,
        owned_proj: true,
        ..PrepareOpts::fused_only()
    };
    let opts_c5 = PrepareOpts {
        scalar_handlers: true,
        ..opts_c4
    };
    let (prep_c4, prep_c5) = prepare_ab(&prog, &entry, opts_c4, opts_c5);
    assert!(
        prep_c5.stats().perform_scalar > 0,
        "expected PerformScalar sites in ScalarHandlerBench, got {:?}",
        prep_c5.stats()
    );

    let (out_c4, heap_c4, vm_c4) =
        run_engine_measured(&prep_c4, |_| vec![Value::Int(records)], 80_000_000);
    let (out_c5, heap_c5, vm_c5) =
        run_engine_measured(&prep_c5, |_| vec![Value::Int(records)], 80_000_000);
    assert_eq!(out_c4, expected);
    assert_eq!(out_c5, expected);
    assert_eq!(vm_c5.guard_fallbacks, 0);

    eprintln!(
        "[#981 Commit 5 - ScalarHandlerBench x{records}]\n  \
         before (c4): allocs={} dups={} drops={} dispatches={} frames={}\n  \
         after  (c5): allocs={} dups={} drops={} dispatches={} frames={}",
        heap_c4.allocations,
        heap_c4.dups,
        heap_c4.drops,
        vm_c4.dispatches,
        vm_c4.frames,
        heap_c5.allocations,
        heap_c5.dups,
        heap_c5.drops,
        vm_c5.dispatches,
        vm_c5.frames,
    );

    assert!(
        vm_c5.frames + 10_000 <= vm_c4.frames
            && vm_c5.dispatches + 80_000 <= vm_c4.dispatches
            && heap_c5.dups + 10_000 <= heap_c4.dups
            && heap_c5.drops + 10_000 <= heap_c4.drops,
        "expected Commit 5 to eliminate >=10k frames/dups/drops and >=80k dispatches ({heap_c5:?}/{vm_c5:?} vs {heap_c4:?}/{vm_c4:?})"
    );
}

#[test]
fn commit5_shadowing_div_zero_and_forced_guard_fallbacks() {
    let shadow_entry = Name::new("ScalarHandlerBench", "run_shadowed");
    let shadow_prog = lower_standalone(SCALAR_HANDLER_BENCH_SRC, &[&shadow_entry]);
    let expected_shadow =
        run_reference_rendered(&shadow_prog, &shadow_entry, vec![Value::Unit], 2_000_000);

    let shadow_prep = engine::prepare(&shadow_prog, &shadow_entry).expect("prepare shadow_prog");
    let (shadow_out, _, shadow_m) =
        run_engine_measured(&shadow_prep, |_| vec![Value::Unit], 2_000_000);
    assert_eq!(shadow_out, expected_shadow);
    assert!(
        shadow_m.guard_fallbacks >= 8,
        "expected inner non-scalar shadowing handler to fall back cleanly, got {shadow_m:?}"
    );

    let (forced_shadow, _, forced_m) =
        run_engine_guard_fail(&shadow_prep, |_| vec![Value::Unit], 2_000_000);
    assert_eq!(forced_shadow, expected_shadow);
    assert!(forced_m.guard_fallbacks > shadow_m.guard_fallbacks);

    // Unsafe division inside scalar tail arm: non-zero runs on scalar registers;
    // zero divisor bails to `exec_perform` and raises identical language defect!
    let div_entry = Name::new("ScalarHandlerBench", "run_div_zero_defect");
    let div_prog = lower_standalone(SCALAR_HANDLER_BENCH_SRC, &[&div_entry]);
    let expected_ok = run_reference_rendered(&div_prog, &div_entry, vec![Value::Int(4)], 500_000);
    let div_prep = engine::prepare(&div_prog, &div_entry).expect("prepare div_prog");
    let (div_ok_out, _, div_ok_m) =
        run_engine_measured(&div_prep, |_| vec![Value::Int(4)], 500_000);
    assert_eq!(div_ok_out, expected_ok);
    assert_eq!(div_ok_m.guard_fallbacks, 0);

    let mut t0_heap = Heap::new();
    let t0_def = reference::execute_program_outcome(
        &mut t0_heap,
        &div_prog,
        &div_entry,
        vec![Value::Int(0)],
        500_000,
    );
    assert!(matches!(t0_def.outcome, ProgramOutcome::Failed(_)));
    if let ProgramOutcome::Failed(c) = t0_def.outcome {
        t0_heap.drop_cause(c).expect("drop t0 cause");
    }
    t0_heap.finish().expect("t0 zero leaks");

    let mut t1_heap = Heap::new();
    let (t1_def, t1_def_m) = execute_prepared_outcome_measured(
        &mut t1_heap,
        &div_prep,
        vec![Value::Int(0)],
        500_000,
        HostMode::Deterministic,
    );
    assert!(matches!(t1_def.outcome, ProgramOutcome::Failed(_)));
    assert_eq!(t1_def_m.guard_fallbacks, 1);
    if let ProgramOutcome::Failed(c) = t1_def.outcome {
        t1_heap.drop_cause(c).expect("drop t1 cause");
    }
    t1_heap.finish().expect("t1 zero leaks");

    let mut t1_ff_heap = Heap::new();
    let (t1_ff, _) = execute_prepared_outcome_with_guard_fail(
        &mut t1_ff_heap,
        &div_prep,
        vec![Value::Int(0)],
        500_000,
        HostMode::Deterministic,
    );
    assert!(matches!(t1_ff.outcome, ProgramOutcome::Failed(_)));
    if let ProgramOutcome::Failed(c) = t1_ff.outcome {
        t1_ff_heap.drop_cause(c).expect("drop t1 force-fail cause");
    }
    t1_ff_heap.finish().expect("t1 force-fail zero leaks");
}
