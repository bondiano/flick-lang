//! Additional differential and natural bailout edge-case tests for Tier-2 integer loops.

use std::slice;

use flick_core::ir::Lit;
use flick_core::ir::memory::Name;
use flick_vm::tier0::{Heap, HostMode, ProgramOutcome};
use flick_vm::tier2::{self, BailoutHook, BailoutKind};

use super::tier2_loops_support::{
    LOOPS_SRC, assert_differential, build_synthetic_invalid_cell_program,
    build_synthetic_non_int_param_program, build_synthetic_ref_non_int_cell_program, lower_source,
    run_tier0_int, run_tier2_prepared,
};

#[test]
fn differential_literal_zero_negative_divisors_and_step_two_countdown() {
    let entries = [
        Name::new("Loops.Test", "mod_zero_loop"),
        Name::new("Loops.Test", "mod_neg_five_loop"),
        Name::new("Loops.Test", "step_two_loop"),
    ];
    let program = lower_source(LOOPS_SRC, &entries);
    let counts = [i32::MIN, -5, -1, 0, 1, 2, 3, 4, 5, 10, 15, 25];
    for entry in &entries {
        let cases_owned: Vec<[i32; 2]> = counts
            .iter()
            .flat_map(|&n| [[n, 7], [n, i32::MAX - 3], [n, i32::MIN + 2]])
            .collect();
        let case_slices: Vec<&[i32]> = cases_owned.iter().map(<[i32; 2]>::as_slice).collect();
        assert_differential(&program, entry, &case_slices, true);
    }
}

#[test]
fn natural_non_int_input_on_int_param_and_ref_cell_bail_out_cleanly() {
    // 1. Non-Int argument passed to a `LoopInput::Int` parameter.
    let (param_prog, param_entry) = build_synthetic_non_int_param_program();
    let expected = run_tier0_int(&param_prog, &param_entry, &[], 10_000);
    assert_eq!(expected, 0);
    let prepared_param = tier2::prepare(&param_prog, &param_entry).expect("prepare non_int_param");
    if tier2::is_native_regions_enabled() {
        assert_eq!(prepared_param.compiled_loops(), 1);
    }
    let (out, counters) = run_tier2_prepared(&prepared_param, &[], 10_000, BailoutHook::None);
    assert_eq!(out, expected);
    if tier2::is_native_regions_enabled() {
        assert_eq!(counters.native_calls, 0);
        assert_eq!(counters.bailouts_of(BailoutKind::NonIntInput), 1);
    }

    // 2. Non-Int initial payload inside a `Ref` cell (`CellHandle`).
    let (ref_prog, ref_entry) =
        build_synthetic_ref_non_int_cell_program(Lit::Int(0), Lit::String("unmodified-ref".into()));
    let prepared_ref = tier2::prepare(&ref_prog, &ref_entry).expect("prepare ref_non_int_cell");
    if tier2::is_native_regions_enabled() {
        assert_eq!(prepared_ref.compiled_loops(), 1);
    }
    let mut heap = Heap::new();
    let res = tier2::execute_prepared_with_counters(
        &mut heap,
        &prepared_ref,
        vec![],
        10_000,
        HostMode::Deterministic,
    );
    let ProgramOutcome::Returned(val) = res.report.outcome else {
        let desc = format!("{:?}", res.report.outcome);
        let _ = res.report.outcome.release(&mut heap);
        panic!("expected Returned(String), got {desc}");
    };
    assert_eq!(
        heap.string(&val).expect("returned string"),
        "unmodified-ref"
    );
    heap.drop_value(val).expect("drop returned string");
    heap.finish()
        .expect("zero heap leaks after Ref NonIntInput bailout");
    if tier2::is_native_regions_enabled() {
        assert_eq!(res.counters.native_calls, 0);
        assert_eq!(res.counters.bailouts_of(BailoutKind::NonIntInput), 1);
    }
}

#[test]
fn read_write_ref_cell_aliasing_bails_out_cleanly() {
    let rw_alias = Name::new("Loops.Test", "ref_rw_aliased_loop");
    let program = lower_source(LOOPS_SRC, slice::from_ref(&rw_alias));
    let prepared = tier2::prepare(&program, &rw_alias).expect("prepare ref_rw_aliased_loop");
    if tier2::is_native_regions_enabled() {
        assert!(
            prepared.compiled_loops() >= 1,
            "expected ref_rw_aliased_loop to compile for Tier 2"
        );
    }
    for n in [0, 1, 2, 5, 10] {
        let t0 = run_tier0_int(&program, &rw_alias, &[n, 7], 100_000);
        let (t2, counters) = run_tier2_prepared(&prepared, &[n, 7], 100_000, BailoutHook::None);
        assert_eq!(t2, t0, "rw aliased ref loop mismatch for n={n}");
        if tier2::is_native_regions_enabled() {
            assert_eq!(counters.native_calls, 0);
            assert_eq!(counters.bailouts_of(BailoutKind::AliasedCell), 1);
        }
    }
}

#[test]
fn natural_invalid_cell_bails_out_cleanly_without_leaks() {
    let (prog, entry) = build_synthetic_invalid_cell_program();
    let expected = run_tier0_int(&prog, &entry, &[], 10_000);
    assert_eq!(expected, 0);
    let prepared = tier2::prepare(&prog, &entry).expect("prepare invalid_cell");
    if tier2::is_native_regions_enabled() {
        assert_eq!(prepared.compiled_loops(), 1);
    }
    let (out, counters) = run_tier2_prepared(&prepared, &[], 10_000, BailoutHook::None);
    assert_eq!(out, expected);
    if tier2::is_native_regions_enabled() {
        assert_eq!(counters.native_calls, 0);
        assert_eq!(counters.bailouts_of(BailoutKind::InvalidCell), 1);
    }
}

#[test]
fn spawned_runnable_fiber_triggers_scheduler_active_bailout() {
    let entry = Name::new("Loops.Test", "spawn_loop");
    let program = lower_source(LOOPS_SRC, slice::from_ref(&entry));
    let prepared = tier2::prepare(&program, &entry).expect("prepare spawn_loop");
    if tier2::is_native_regions_enabled() {
        assert!(
            prepared.compiled_loops() >= 1,
            "expected spawn_loop body to have a compiled tier2 loop"
        );
    }
    for n in [0, 5, 25] {
        let t0 = run_tier0_int(&program, &entry, &[n], 100_000);
        let (t2, counters) = run_tier2_prepared(&prepared, &[n], 100_000, BailoutHook::None);
        assert_eq!(t2, t0, "tier2 spawn_loop({n}) must match tier0");
        if tier2::is_native_regions_enabled() {
            assert_eq!(counters.native_calls, 0);
            assert_eq!(counters.bailouts_of(BailoutKind::SchedulerActive), 1);
        }
    }
}
