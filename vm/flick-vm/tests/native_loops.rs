//! Differential, period-unrolling, cell-identity, bailout, and numeric workload
//! tests for `flick_vm::engine::native` Cranelift integer loops.

#[path = "native_loops_support/bailouts.rs"]
mod bailouts;
mod native_loops_support;

use std::slice;
use std::time::Instant;

use flick_core::ir::Lit;
use flick_core::ir::memory::Name;
use flick_vm::engine;
use flick_vm::engine::native::{self, BailoutHook, BailoutKind};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};

use native_loops_support::{
    LOOPS_SRC, assert_differential, build_ignored_heap_loop_program,
    build_synthetic_ref_same_program, build_synthetic_var_loop_program, lower_source,
    run_native_prepared, run_reference_int,
};

#[test]
fn differential_overflow_divisors_and_edge_iterations() {
    let entries = [
        Name::new("Loops.Test", "overflow_add"),
        Name::new("Loops.Test", "overflow_sub"),
        Name::new("Loops.Test", "overflow_mul_neg"),
        Name::new("Loops.Test", "div_rem_loop"),
        Name::new("Loops.Test", "nested_div_loop"),
    ];
    let program = lower_source(LOOPS_SRC, &entries);

    assert_differential(
        &program,
        &entries[0],
        &[
            &[0, i32::MAX],
            &[1, i32::MAX],
            &[5, i32::MAX - 2],
            &[-1, 42],
            &[i32::MIN, 99],
        ],
        true,
    );
    assert_differential(
        &program,
        &entries[1],
        &[
            &[0, i32::MIN],
            &[1, i32::MIN],
            &[5, i32::MIN + 2],
            &[-3, 17],
        ],
        true,
    );
    assert_differential(
        &program,
        &entries[2],
        &[
            &[0, i32::MIN],
            &[1, i32::MIN],
            &[4, i32::MAX],
            &[4, i32::MIN],
        ],
        true,
    );
    assert_differential(
        &program,
        &entries[3],
        &[
            &[0, 10, 0],
            &[1, 10, 0],
            &[3, -7, 2],
            &[3, 7, -2],
            &[3, -7, -2],
            &[1, i32::MIN, -1],
            &[2, i32::MIN, -1],
            &[2, i32::MIN, 0],
            &[2, i32::MAX, -1],
        ],
        true,
    );
    assert_differential(
        &program,
        &entries[4],
        &[
            &[i32::MIN, -1, 3, 2],
            &[i32::MIN, -1, -3, 2],
            &[i32::MIN, 0, -3, 2],
            &[-29, 4, 5, 3],
            &[-29, 4, 5, 0],
        ],
        true,
    );
}

#[test]
fn numeric_policy_boundary_values_match_specification() {
    let entries = [
        Name::new("Loops.Test", "overflow_add"),
        Name::new("Loops.Test", "overflow_sub"),
        Name::new("Loops.Test", "div_rem_loop"),
    ];
    let program = lower_source(LOOPS_SRC, &entries);

    let prepared_add = native::prepare(&program, &entries[0]).expect("prepare overflow_add");
    assert_eq!(
        run_native_prepared(&prepared_add, &[0, i32::MAX], 100_000, BailoutHook::None).0,
        i32::MAX
    );
    assert_eq!(
        run_native_prepared(&prepared_add, &[1, i32::MAX], 100_000, BailoutHook::None).0,
        i32::MIN
    );
    assert_eq!(
        run_native_prepared(
            &prepared_add,
            &[5, i32::MAX - 2],
            100_000,
            BailoutHook::None
        )
        .0,
        i32::MIN + 2
    );
    assert_eq!(
        run_native_prepared(&prepared_add, &[-1, 42], 100_000, BailoutHook::None).0,
        42
    );

    let prepared_sub = native::prepare(&program, &entries[1]).expect("prepare overflow_sub");
    assert_eq!(
        run_native_prepared(&prepared_sub, &[0, i32::MIN], 100_000, BailoutHook::None).0,
        i32::MIN
    );
    assert_eq!(
        run_native_prepared(&prepared_sub, &[1, i32::MIN], 100_000, BailoutHook::None).0,
        i32::MAX
    );

    let prepared_div = native::prepare(&program, &entries[2]).expect("prepare div_rem_loop");
    assert_eq!(
        run_native_prepared(&prepared_div, &[1, 10, 0], 100_000, BailoutHook::None).0,
        0
    );
    assert_eq!(
        run_native_prepared(
            &prepared_div,
            &[1, i32::MIN, -1],
            100_000,
            BailoutHook::None
        )
        .0,
        i32::MIN
    );
    assert_eq!(
        run_native_prepared(&prepared_div, &[3, -7, 2], 100_000, BailoutHook::None).0,
        -12
    );
    assert_eq!(
        run_native_prepared(&prepared_div, &[3, 7, -2], 100_000, BailoutHook::None).0,
        -6
    );
    assert_eq!(
        run_native_prepared(&prepared_div, &[3, -7, -2], 100_000, BailoutHook::None).0,
        6
    );
}

#[test]
fn differential_divisors_two_through_nine_and_double_counter_write() {
    let mod_names = [
        "mod2", "mod3", "mod4", "mod5", "mod6", "mod7", "mod8", "mod9",
    ];
    let mut entries: Vec<Name> = mod_names
        .iter()
        .map(|name| Name::new("Loops.Test", name))
        .collect();
    let double_write = Name::new("Loops.Test", "double_write_counter");
    let ordered = Name::new("Loops.Test", "periodic_ordered");
    entries.push(double_write.clone());
    entries.push(ordered.clone());
    let program = lower_source(LOOPS_SRC, &entries);

    let counts = [i32::MIN, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 25];
    for (idx, _) in mod_names.iter().enumerate() {
        let cases_owned: Vec<[i32; 2]> = counts
            .iter()
            .flat_map(|&n| [[n, 7], [n, i32::MAX - 3], [n, i32::MIN + 2]])
            .collect();
        let case_slices: Vec<&[i32]> = cases_owned.iter().map(<[i32; 2]>::as_slice).collect();
        assert_differential(&program, &entries[idx], &case_slices, true);
    }

    assert_differential(
        &program,
        &double_write,
        &[
            &[0, 5],
            &[1, 5],
            &[2, 5],
            &[3, 5],
            &[10, 5],
            &[11, i32::MAX],
        ],
        true,
    );
    assert_differential(
        &program,
        &ordered,
        &[
            &[i32::MIN, 7],
            &[0, 7],
            &[1, 7],
            &[5, 7],
            &[9, 7],
            &[11, i32::MIN],
            &[6, i32::MAX],
        ],
        true,
    );
}

#[test]
fn ref_cell_identity_preserved_and_aliased_cells_bail_out_cleanly() {
    let identity = Name::new("Loops.Test", "ref_identity_loop");
    let aliased = Name::new("Loops.Test", "ref_aliased_loop");
    let program = lower_source(LOOPS_SRC, &[identity.clone(), aliased.clone()]);

    assert_differential(&program, &identity, &[&[0, 11], &[1, 11], &[20, 11]], true);

    let prepared_alias = native::prepare(&program, &aliased).expect("prepare aliased");
    for n in [0, 1, 2, 3, 7] {
        let t0 = run_reference_int(&program, &aliased, &[n], 100_000);
        let (t2, counters) = run_native_prepared(&prepared_alias, &[n], 100_000, BailoutHook::None);
        assert_eq!(t2, t0, "aliased ref loop mismatch for n={n}");
        if native::is_native_regions_enabled() && prepared_alias.compiled_loops() > 0 {
            assert_eq!(counters.native_calls, 0);
            assert_eq!(counters.bailouts_of(BailoutKind::AliasedCell), 1);
        }
    }
}

#[test]
fn aliased_var_and_non_int_cell_bail_out_cleanly_without_leaks() {
    // 1. Aliased VarHandle: both decrements hit the same cell (3 -> 1 -> -1).
    let (aliased_prog, aliased_entry) =
        build_synthetic_var_loop_program(Lit::Int(3), Lit::Int(0), true);
    let t0 = run_reference_int(&aliased_prog, &aliased_entry, &[], 10_000);
    assert_eq!(t0, -1);
    let prepared = native::prepare(&aliased_prog, &aliased_entry).expect("prepare aliased var");
    let (t2, counters) = run_native_prepared(&prepared, &[], 10_000, BailoutHook::None);
    assert_eq!(t2, t0);
    if native::is_native_regions_enabled() {
        assert_eq!(counters.native_calls, 0);
        assert_eq!(counters.bailouts_of(BailoutKind::AliasedCell), 1);
    }

    // 2. Non-i32 initial cell value: native code bails out with NonIntInput, replays on the Engine,
    // returns the untouched heap String, and leaves zero live heap slots.
    let (non_int_prog, non_int_entry) = build_synthetic_var_loop_program(
        Lit::Int(0),
        Lit::String("unmodified-heap-string".into()),
        false,
    );
    let prepared_non_int = native::prepare(&non_int_prog, &non_int_entry).expect("prepare non-int");
    let mut heap = Heap::new();
    let res = native::execute_prepared_with_counters(
        &mut heap,
        &prepared_non_int,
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
        "unmodified-heap-string"
    );
    heap.drop_value(val).expect("drop returned string");
    heap.finish()
        .expect("zero heap leaks after NonIntInput bailout");
    if native::is_native_regions_enabled() {
        assert_eq!(res.counters.native_calls, 0);
        assert_eq!(res.counters.bailouts_of(BailoutKind::NonIntInput), 1);
    }
}

#[test]
fn forced_bailout_hooks_cover_every_kind_with_original_inputs_and_zero_leaks() {
    let entry = Name::new("Loops.Test", "numeric_workload");
    let program = lower_source(LOOPS_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare numeric_workload");
    let n = 50;
    let seed = 13;
    let expected = run_reference_int(&program, &entry, &[n, seed], 100_000);

    for kind in BailoutKind::ALL {
        let (out, counters) = run_native_prepared(
            &prepared,
            &[n, seed],
            100_000,
            BailoutHook::ForceBeforeCall(kind),
        );
        assert_eq!(out, expected, "pre-call forced bailout {kind:?} mismatch");
        if native::is_native_regions_enabled() {
            assert_eq!(counters.native_calls, 0);
            assert_eq!(counters.loop_bailouts, 1);
            assert_eq!(counters.bailouts_of(kind), 1);
        }
    }

    let (trap_out, trap_counters) =
        run_native_prepared(&prepared, &[n, seed], 100_000, BailoutHook::ForceWasmTrap);
    assert_eq!(trap_out, expected, "ForceWasmTrap must replay cleanly");
    if native::is_native_regions_enabled() {
        assert_eq!(trap_counters.native_calls, 1);
        assert_eq!(trap_counters.bailouts_of(BailoutKind::Trap), 1);
    }

    for partial in [0, 1, 3, 10, 49] {
        let (fuel_out, fuel_counters) = run_native_prepared(
            &prepared,
            &[n, seed],
            100_000,
            BailoutHook::ForceFuelBailoutAfter(partial),
        );
        assert_eq!(
            fuel_out, expected,
            "ForceFuelBailoutAfter({partial}) double-applied or corrupted cells"
        );
        if native::is_native_regions_enabled() {
            assert_eq!(fuel_counters.native_calls, 1);
            assert_eq!(fuel_counters.bailouts_of(BailoutKind::FuelBudget), 1);
        }
    }

    let (clean_out, clean_counters) =
        run_native_prepared(&prepared, &[n, seed], 100_000, BailoutHook::None);
    assert_eq!(clean_out, expected);
    if native::is_native_regions_enabled() {
        assert_eq!(clean_counters.native_calls, 1);
        assert_eq!(clean_counters.loop_bailouts, 0);
    }
}

#[test]
fn real_fuel_exhaustion_bails_out_to_engine_with_zero_leaks() {
    let entry = Name::new("Loops.Test", "numeric_workload");
    let program = lower_source(LOOPS_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let mut heap = Heap::new();
    let res = native::execute_prepared_with_counters(
        &mut heap,
        &prepared,
        vec![Value::Int(10_000), Value::Int(7)],
        100,
        HostMode::Deterministic,
    );
    assert!(
        matches!(
            res.report.outcome,
            ProgramOutcome::Fault(reference::Error::OutOfFuel)
        ),
        "expected OutOfFuel, got {:?}",
        res.report.outcome
    );
    heap.finish().expect("zero leaks on OutOfFuel");
    if native::is_native_regions_enabled() {
        assert_eq!(res.counters.bailouts_of(BailoutKind::FuelBudget), 1);
    }
}

fn formula_sum_mod7(n: i32, seed: i32) -> i32 {
    if n <= 0 {
        return seed;
    }
    let n64 = i64::from(n);
    let full = n64 / 7;
    let rem = n64 % 7;
    let sum = full * 21 + rem * (rem + 1) / 2;
    #[expect(
        clippy::cast_possible_truncation,
        reason = "Flick Int wraps modulo 2^32"
    )]
    let sum_i32 = sum as i32;
    seed.wrapping_add(sum_i32)
}

#[test]
fn numeric_workload_one_million_iterations_single_native_call() {
    let entry = Name::new("Loops.Test", "numeric_workload");
    let program = lower_source(LOOPS_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare numeric_workload");

    for (n, seed) in [
        (0, 7),
        (1, 7),
        (7, 7),
        (8, 7),
        (1_000, 19),
        (2_000, i32::MAX - 500),
    ] {
        let t0 = run_reference_int(&program, &entry, &[n, seed], 1_000_000);
        assert_eq!(
            formula_sum_mod7(n, seed),
            t0,
            "formula mismatch for ({n}, {seed})"
        );
    }

    let n = 1_000_000;
    for seed in [7, 42, i32::MAX - 100] {
        let expected = formula_sum_mod7(n, seed);
        let started = Instant::now();
        let (actual, counters) =
            run_native_prepared(&prepared, &[n, seed], u64::MAX, BailoutHook::None);
        let elapsed = started.elapsed();
        assert_eq!(
            actual, expected,
            "1M numeric workload mismatch for seed={seed}"
        );
        if native::is_native_regions_enabled() {
            assert_eq!(counters.native_calls, 1);
            assert_eq!(counters.loop_bailouts, 0);
            assert!(
                counters.instructions_dispatched < 100,
                "expected <100 dispatched bytecode instructions for 1M native loop, got {}",
                counters.instructions_dispatched
            );
            eprintln!(
                "native numeric_workload(1_000_000, {seed}) = {actual} in {:.3} ms \
                 (native_calls={}, bailouts={}, instrs={})",
                elapsed.as_secs_f64() * 1_000.0,
                counters.native_calls,
                counters.loop_bailouts,
                counters.instructions_dispatched,
            );
        } else {
            assert_eq!(counters.native_calls, 0);
        }
    }
}

#[test]
fn ignored_heap_loop_argument_is_dropped_without_leaking() {
    let (program, entry) = build_ignored_heap_loop_program();
    assert_differential(&program, &entry, &[&[]], true);
}

#[test]
fn synthetic_ref_same_cell_identity_checked_in_ir() {
    let (program, entry) = build_synthetic_ref_same_program();
    let prepared = native::prepare(&program, &entry).expect("prepare ref_same");
    let mut heap = Heap::new();
    let res = native::execute_prepared_with_counters(
        &mut heap,
        &prepared,
        vec![],
        10_000,
        HostMode::Deterministic,
    );
    assert!(matches!(
        res.report.outcome,
        ProgramOutcome::Returned(Value::Bool(true))
    ));
    heap.finish().expect("zero leaks");
    if native::is_native_regions_enabled() {
        assert_eq!(res.counters.native_calls, 1);
        assert_eq!(res.counters.loop_bailouts, 0);
    }
}

#[test]
fn armed_timer_with_empty_run_queue_triggers_scheduler_active_bailout() {
    let entry = Name::new("Loops.Test", "timeout_loop");
    let program = lower_source(LOOPS_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare timeout_loop");
    if native::is_native_regions_enabled() {
        assert!(
            prepared.compiled_loops() >= 1,
            "expected timeout_loop body to have a compiled native loop"
        );
    }

    for (n, short_timeout, expected) in [(5, 0, 15), (100_000, 1, -1)] {
        let t0 = run_reference_int(&program, &entry, &[n, short_timeout], 5_000_000);
        assert_eq!(t0, expected, "reference timeout_loop({n}, {short_timeout})");
        let (t2, counters) =
            run_native_prepared(&prepared, &[n, short_timeout], 5_000_000, BailoutHook::None);
        assert_eq!(
            t2, t0,
            "native timeout_loop({n}, {short_timeout}) must match reference"
        );
        if native::is_native_regions_enabled() {
            assert_eq!(counters.native_calls, 0);
            assert_eq!(counters.bailouts_of(BailoutKind::SchedulerActive), 1);
        }
    }
}

#[test]
fn issue_1854_shift_right_loop_counters_and_single_native_region() {
    let entry = Name::new("Loops.Test", "shift_right_sum");
    let program = lower_source(LOOPS_SRC, slice::from_ref(&entry));
    let n = 100_000i32;
    let expected = 624_950_000i32;

    let mut h_t1 = Heap::new();
    let prepared_t1 = engine::prepare(&program, &entry).expect("prepare Tier 1");
    let (r_t1, metrics_t1) = engine::execute_prepared_outcome_measured(
        &mut h_t1,
        &prepared_t1,
        vec![Value::Int(n)],
        2_000_000,
        HostMode::Deterministic,
    );
    assert!(matches!(
        r_t1.outcome,
        ProgramOutcome::Returned(Value::Int(v)) if v == expected
    ));
    let allocs_t1 = h_t1.stats().allocations;
    h_t1.finish().expect("Tier 1 zero leaks");
    assert!(
        metrics_t1.dispatches <= 800_250,
        "expected <= 8 instructions/iter on Tier 1, got {}",
        metrics_t1.dispatches
    );
    assert!(
        metrics_t1.frames <= 10,
        "expected 0 extra frames/iter on Tier 1, got {}",
        metrics_t1.frames
    );
    assert!(
        allocs_t1 <= 10,
        "expected 0 heap allocations/iter on Tier 1, got {allocs_t1}"
    );

    let prepared_t2 = native::prepare(&program, &entry).expect("prepare Tier 2");
    let (t2, counters_t2) = run_native_prepared(&prepared_t2, &[n], 2_000_000, BailoutHook::None);
    assert_eq!(t2, expected);
    if native::is_native_regions_enabled() {
        assert_eq!(counters_t2.native_calls, 1);
        assert_eq!(counters_t2.loop_bailouts, 0);
        assert_eq!(counters_t2.region_bailouts, 0);
        assert!(
            counters_t2.instructions_dispatched < 100,
            "expected loop in 1 native region, got {} instrs",
            counters_t2.instructions_dispatched
        );
    }

    let bit_entry = Name::new("Loops.Test", "bit_ops_loop");
    let bit_program = lower_source(LOOPS_SRC, slice::from_ref(&bit_entry));
    assert_differential(
        &bit_program,
        &bit_entry,
        &[
            &[0, -1],
            &[1, 7],
            &[31, i32::MIN],
            &[32, 0x5555_5555],
            &[1000, -1],
        ],
        true,
    );
}
