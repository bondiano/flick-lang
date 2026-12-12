//! Regression tests for persistent 32-way HAMT `HashMap` and `HashSet` (#1835):
//! O(log n) scaling across Reference and Engine, 100k inserts < 1 s in release,
//! exact JS/Go walk-order parity, persistence under Perceus in-place reuse,
//! custom/unboxed `EqHash` soundness, and zero leaks on `OutOfFuel` / heap byte limits.

#[path = "hamt_collections_support/mod.rs"]
mod support;

use std::time::Instant;

use flick_core::ir::memory::Name;
use flick_vm::engine::{self, execute_prepared_outcome_measured};
use flick_vm::reference::{Error, Heap, HostMode, LimitKind, ProgramOutcome, Value};

use support::{
    SCALING_SRC, SEMANTICS_SRC, WALK_ORDER_EXPECTED, WALK_ORDER_SRC, lower_src,
    measure_reference_fuel, run_engine, run_reference,
};

#[test]
fn hamt_scaling_is_logarithmic_across_reference_and_engine() {
    let entries = [
        (Name::new("App.Scale", "set_loop"), "1000", "10000"),
        (Name::new("App.Scale", "set_fold"), "1000", "10000"),
        (
            Name::new("App.Scale", "map_ops"),
            "(1000, 1000, 0)",
            "(10000, 10000, 0)",
        ),
        (
            Name::new("App.Scale", "custom_collide"),
            "(1000, 1000)",
            "(10000, 10000)",
        ),
    ];
    let roots: Vec<&Name> = entries.iter().map(|(n, _, _)| n).collect();
    let program = lower_src(SCALING_SRC, &roots);

    for (entry, exp_1k, exp_10k) in &entries {
        let fuel_1k = measure_reference_fuel(&program, entry, 1_000, 50_000_000);
        let (r1, ref_small) =
            run_reference(&program, entry, vec![Value::Int(1_000)], fuel_1k, true);
        // Running 10x input within 15x of the 1k Reference fuel proves O(log n) per op.
        let (r10, ref_large) = run_reference(
            &program,
            entry,
            vec![Value::Int(10_000)],
            fuel_1k * 15,
            true,
        );
        assert_eq!(r1, *exp_1k, "reference 1k mismatch for {entry:?}");
        assert_eq!(r10, *exp_10k, "reference 10k mismatch for {entry:?}");
        assert!(
            ref_large.allocations < ref_small.allocations * 15,
            "reference {entry:?} allocations scaled super-logarithmically: 1k={}, 10k={}",
            ref_small.allocations,
            ref_large.allocations
        );

        let prepared = engine::prepare(&program, entry).expect("prepare");
        let (e1, eng_small, m1) = run_engine(&prepared, vec![Value::Int(1_000)], 500_000_000, true);
        let (e10, eng_large, m10) =
            run_engine(&prepared, vec![Value::Int(10_000)], 500_000_000, true);
        let (e1_no_reuse, _, _) =
            run_engine(&prepared, vec![Value::Int(1_000)], 500_000_000, false);
        assert_eq!(e1, *exp_1k);
        assert_eq!(e1_no_reuse, *exp_1k);
        assert_eq!(e10, *exp_10k);
        assert!(
            eng_large.allocations < eng_small.allocations * 15,
            "engine {entry:?} allocations scaled super-logarithmically: 1k={}, 10k={}",
            eng_small.allocations,
            eng_large.allocations
        );
        assert!(
            m10.dispatches < m1.dispatches * 15,
            "engine dispatches {entry:?} scaled super-logarithmically: 1k={}, 10k={}",
            m1.dispatches,
            m10.dispatches
        );
    }
}

#[test]
fn hamt_100k_hashset_and_hashmap_inserts_fast_and_leak_free() {
    let set_loop = Name::new("App.Scale", "set_loop");
    let map_ops = Name::new("App.Scale", "map_ops");
    let program = lower_src(SCALING_SRC, &[&set_loop, &map_ops]);

    let prep_set = engine::prepare(&program, &set_loop).expect("prepare set_loop");
    let t0 = Instant::now();
    let (out_set, _, _) = run_engine(&prep_set, vec![Value::Int(100_000)], 2_000_000_000, true);
    let set_elapsed = t0.elapsed();
    assert_eq!(out_set, "100000");
    #[cfg(not(debug_assertions))]
    assert!(
        set_elapsed.as_secs_f64() < 1.0,
        "100k HashSet inserts exceeded 1 s budget in release: {set_elapsed:?}"
    );
    let _ = set_elapsed;

    let prep_map = engine::prepare(&program, &map_ops).expect("prepare map_ops");
    let (out_map, _, _) = run_engine(&prep_map, vec![Value::Int(100_000)], 2_000_000_000, true);
    assert_eq!(out_map, "(100000, 100000, 0)");
}

#[test]
fn hamt_walk_order_matches_js_and_go_contract() {
    let entry = Name::new("App.Walk", "walk_order");
    let program = lower_src(WALK_ORDER_SRC, &[&entry]);
    let prepared = engine::prepare(&program, &entry).expect("prepare");

    for reuse in [true, false] {
        let (r_out, _) = run_reference(&program, &entry, vec![Value::Unit], 50_000_000, reuse);
        assert_eq!(r_out, WALK_ORDER_EXPECTED);

        let (e_out, _, _) = run_engine(&prepared, vec![Value::Unit], 50_000_000, reuse);
        assert_eq!(e_out, WALK_ORDER_EXPECTED);
    }
}

#[test]
fn hamt_persistence_custom_keep_and_unboxed_soundness() {
    let entry = Name::new("App.Sem", "check_all");
    let program = lower_src(SEMANTICS_SRC, &[&entry]);
    let prepared = engine::prepare(&program, &entry).expect("prepare");

    let (ref_on, _) = run_reference(&program, &entry, vec![Value::Unit], 100_000_000, true);
    let (ref_off, _) = run_reference(&program, &entry, vec![Value::Unit], 100_000_000, false);
    let (eng_on, _, _) = run_engine(&prepared, vec![Value::Unit], 100_000_000, true);
    let (eng_off, _, _) = run_engine(&prepared, vec![Value::Unit], 100_000_000, false);

    assert_eq!(ref_on, ref_off);
    assert_eq!(ref_on, eng_on);
    assert_eq!(ref_on, eng_off);
    assert!(
        ref_on.contains(
            "(Some \\\"a\\\", Some \\\"A\\\", Some \\\"b\\\", None, true, false, [\\\"A\\\"], "
        ),
        "unexpected semantics output: {ref_on}"
    );
    assert!(
        ref_on.contains("(\\\"B\\\", 20)")
            && ref_on.contains("1, Some 2, 1, Some 42, (5, 2, 2, true, Some \\\"b!\\\", 2, 1)"),
        "custom/unboxed/combinator assertion failed: {ref_on}"
    );
}

#[test]
fn hamt_out_of_fuel_and_heap_byte_limit_zero_leaks() {
    let entry = Name::new("App.Scale", "map_ops");
    let custom = Name::new("App.Scale", "custom_collide");
    let program = lower_src(SCALING_SRC, &[&entry, &custom]);

    for target in [&entry, &custom] {
        let prepared = engine::prepare(&program, target).expect("prepare");
        let full_fuel = measure_reference_fuel(&program, target, 40, 50_000_000);
        let step = (full_fuel / 25).max(1);
        for budget in (step..full_fuel).step_by(usize::try_from(step).expect("step")) {
            let mut heap = Heap::new();
            let (report, _) = execute_prepared_outcome_measured(
                &mut heap,
                &prepared,
                vec![Value::Int(40)],
                budget,
                HostMode::Deterministic,
            );
            if let ProgramOutcome::Returned(val) = report.outcome {
                heap.drop_value(val).expect("drop");
            }
            heap.finish()
                .unwrap_or_else(|leak| panic!("OutOfFuel leak at budget {budget}: {leak}"));
        }

        // Tight heap byte limit exercising both in-place growth and path-copying rejection.
        for reuse in [true, false] {
            let mut heap = if reuse {
                Heap::new()
            } else {
                Heap::without_reuse()
            };
            heap.set_byte_limit(Some(4_096));
            let (report, _) = execute_prepared_outcome_measured(
                &mut heap,
                &prepared,
                vec![Value::Int(80)],
                100_000_000,
                HostMode::Deterministic,
            );
            assert!(
                matches!(
                    report.outcome,
                    ProgramOutcome::Fault(Error::LimitExceeded(LimitKind::HeapMemory))
                ),
                "expected HeapMemory limit error for {target:?} (reuse={reuse}), got {:?}",
                report.outcome
            );
            heap.finish()
                .unwrap_or_else(|leak| panic!("HeapMemory limit leak for {target:?}: {leak}"));
        }
    }
}
