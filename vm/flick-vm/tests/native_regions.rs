//! Standalone Wasm validation, differential semantics, curried MTL closures,
//! 1-word nominal wrappers, large heaps, `CellHandle` identity, and bailout
//! replay tests for native pure regions.

#[path = "native_regions_support/bailouts.rs"]
mod bailouts;
#[path = "native_regions_support/called.rs"]
mod called;
#[path = "native_regions_support/heap_bigs.rs"]
mod heap_bigs;
#[path = "native_regions_support/heap_builds.rs"]
mod heap_builds;
#[path = "native_regions_support/heap_callbacks.rs"]
mod heap_callbacks;
#[path = "native_regions_support/heap_control.rs"]
mod heap_control;
#[path = "native_regions_support/heap_dictionaries.rs"]
mod heap_dictionaries;
#[path = "native_regions_support/heap_equality.rs"]
mod heap_equality;
#[path = "native_regions_support/heap_flat_lists.rs"]
mod heap_flat_lists;
#[path = "native_regions_support/heap_generators.rs"]
mod heap_generators;
#[path = "native_regions_support/heap_items_in_lists.rs"]
mod heap_items_in_lists;
#[path = "native_regions_support/heap_known_closures.rs"]
mod heap_known_closures;
#[path = "native_regions_support/heap_list_costs.rs"]
mod heap_list_costs;
#[path = "native_regions_support/heap_lists.rs"]
mod heap_lists;
#[path = "native_regions_support/heap_loop_entries.rs"]
mod heap_loop_entries;
#[path = "native_regions_support/heap_loops.rs"]
mod heap_loops;
#[path = "native_regions_support/heap_numbers.rs"]
mod heap_numbers;
#[path = "native_regions_support/heap_objects.rs"]
mod heap_objects;
#[path = "native_regions_support/heap_operations.rs"]
mod heap_operations;
#[path = "native_regions_support/heap_patterns.rs"]
mod heap_patterns;
#[path = "native_regions_support/heap_raise.rs"]
mod heap_raise;
#[path = "native_regions_support/heap_reads.rs"]
mod heap_reads;
#[path = "native_regions_support/heap_refs.rs"]
mod heap_refs;
#[path = "native_regions_support/heap_sorts.rs"]
mod heap_sorts;
#[path = "native_regions_support/heap_strings.rs"]
mod heap_strings;
#[path = "native_regions_support/heap_wide.rs"]
mod heap_wide;
#[path = "native_regions_support/int64.rs"]
mod int64;
#[path = "native_regions_support/mtl.rs"]
mod mtl;
mod native_regions_support;
#[path = "native_regions_support/over_heap.rs"]
mod over_heap;
#[path = "native_regions_support/provided_operations.rs"]
mod provided_operations;
#[path = "native_regions_support/regressions.rs"]
mod regressions;
#[path = "native_regions_support/regressions_tail_scope.rs"]
mod regressions_tail_scope;

#[cfg(feature = "native-regions")]
#[path = "native_regions_support/hot_programs.rs"]
mod hot_programs;
#[cfg(feature = "native-regions")]
#[path = "native_regions_support/hot_queues.rs"]
mod hot_queues;

use std::slice;
use std::sync::Arc;
use std::thread;

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};

use native_regions_support::{
    assert_diff_rendered, lower_source, run_native_prepared_rendered, run_reference_rendered,
};

const REGIONS_SRC: &str = r#"
module Regions.Test exposing (
  curried_state_pipeline,
  nominal_wrapper_roundtrip,
  record_update_and_field,
  numeric_and_nan_guards,
  div_zero_bail_recovery,
  compacting_loop_over_64mib,
  retaining_loop,
  cell_identity_preserved,
  route_cells_in_region,
  seq_take_from,
)

import Ref
import Seq

type Wrap = Wrap Int
type CellBox = CellBox (Ref Int)
type NestedWrap = NestedWrap (Int, Int)
type Chain = Nil | Cons (String, Int) Chain

curried_state_pipeline : Int -> Int -> Int
let curried_state_pipeline init delta =
  let pure_s = fun x -> (x, _)
  let bind_s = fun m k -> fun s ->
    let (a, s1) = m s
    k a s1
  let get_s = (_1, _1)
  let put_s = fun s1 -> fun _ -> ((), s1)
  let comp = bind_s get_s (fun s ->
    bind_s (put_s (s + delta)) (fun _ ->
      pure_s (s * 2 + delta)
    )
  )
  let (out, final_s) = comp init
  out + final_s

nominal_wrapper_roundtrip : Int -> Int
let nominal_wrapper_roundtrip n =
  let w = Wrap n
  let nw = NestedWrap (n + 1, n + 2)
  let a = match w with | Wrap v -> v
  let b = match nw with | NestedWrap (x, y) -> x + y
  a + b

record_update_and_field : Int -> Int
let record_update_and_field x =
  let r1 = { left = x; right = x * 2; label = "ok" }
  let r2 = { ...r1; right = r1.right + 10 }
  let _lbl = r2.label
  r2.left + r2.right

numeric_and_nan_guards : Float -> Int -> (Bool, Bool, Int)
let numeric_and_nan_guards f i =
  let zero = 0.0
  let nan = zero / zero
  let same_nan = nan == f
  let neg_zero = -0.0 == 0.0
  let wrapped = i + 2147483647 + 1
  (same_nan, neg_zero, wrapped)

div_zero_bail_recovery : Int -> Int -> Result String Int
let div_zero_bail_recovery a b =
  if b == 0 then Err "zero" else Ok (a / b + a % b)

compacting_loop_over_64mib : Int -> Int
let compacting_loop_over_64mib iters =
  let mut i = 0
  let mut acc = { sum = 0; tag = 1; pad0 = 0; pad1 = 1; pad2 = 2; pad3 = 3; pad4 = 4; pad5 = 5 }
  while i < iters do
    // Allocate transient nested tuples/records per iteration so cumulative > 64 MiB
    // while live surviving state remains a single small record.
    let tmp = (
      (i, i + 1, i + 2, i + 3),
      (i + 4, i + 5, i + 6, i + 7),
      { a = i; b = i + 1; c = i + 2; d = i + 3; e = i + 4; f = i + 5; g = i + 6; h = i + 7 }
    )
    let (_, _, row) = tmp
    acc = { sum = acc.sum + row.a + (row.b - row.a); tag = acc.tag; pad0 = 0; pad1 = 1; pad2 = 2; pad3 = 3; pad4 = 4; pad5 = 5 }
    i = i + 1
  acc.sum + acc.tag

retaining_loop : Int -> Int
let retaining_loop count =
  let pad0 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
  let pad1 = pad0 ++ pad0 ++ pad0 ++ pad0
  let pad2 = pad1 ++ pad1 ++ pad1 ++ pad1
  let pad3 = pad2 ++ pad2 ++ pad2 ++ pad2
  let pad4 = pad3 ++ pad3 ++ pad3 ++ pad3
  let pad5 = pad4 ++ pad4 ++ pad4 ++ pad4
  let big = pad5 ++ pad5 ++ pad5 ++ pad5
  let mut i = 0
  let mut live = Nil
  while i < count do
    let chunk = (big ++ show i, i)
    live = Cons chunk live
    i = i + 1
  match live with
  | Nil -> 0
  | Cons (_, h) _ -> h + count

cell_identity_preserved : Int ->{State} Int
let cell_identity_preserved seed =
  let c1 = Ref.make seed
  let c2 = c1
  let c3 = Ref.make seed
  let (same12, same13, chosen) = route_cells_in_region c1 c2 c3 4
  Ref.set chosen (Ref.get chosen + 10)
  let same_out = Ref.same chosen c1
  let v = Ref.get c2
  if same12 && not same13 && same_out then v else -1

route_cells_in_region : Ref Int -> Ref Int -> Ref Int -> Int -> (Bool, Bool, Ref Int)
let route_cells_in_region c1 c2 c3 steps =
  let mut i = 0
  let mut boxed = CellBox c1
  while i < steps do
    let _tmp = (i, i + 1, { tag = "iter"; step = i })
    boxed = match boxed with | CellBox cell -> if Ref.same cell c2 then CellBox c2 else CellBox c3
    i = i + 1
  let out = match boxed with | CellBox cell -> cell
  (out == c1 && Ref.same out c1, (out, 1) == (c3, 1) || Ref.same out c3, out)

seq_take_from : Int -> Int -> List Int
let seq_take_from k n =
  Seq.to_list (Seq.take n (k..))
"#;

#[test]
fn seq_take_from_matches_reference_without_hanging() {
    let entry = Name::new("Regions.Test", "seq_take_from");
    let program = lower_source(REGIONS_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare seq_take_from");
    for (k, n) in [(1, 0), (1, 3), (-5, 5)] {
        let (t0, _) = run_reference_rendered(
            &program,
            &entry,
            vec![Value::Int(k), Value::Int(n)],
            100_000,
        );
        let (t2, _, _) = run_native_prepared_rendered(
            &prepared,
            vec![Value::Int(k), Value::Int(n)],
            100_000,
            RegionBailoutHook::None,
        );
        assert_eq!(t2, t0, "mismatch on seq_take_from({k}, {n})");
    }
}

#[test]
fn standalone_wasm_validates_strictly_flick_vm_imports() {
    let entries = [
        Name::new("Regions.Test", "curried_state_pipeline"),
        Name::new("Regions.Test", "nominal_wrapper_roundtrip"),
        Name::new("Regions.Test", "record_update_and_field"),
    ];
    let program = lower_source(REGIONS_SRC, &entries);
    for entry in &entries {
        let prepared = native::prepare(&program, entry).expect("native prepare");
        #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
        {
            assert!(
                prepared.compiled_regions() >= 1,
                "expected compiled region for {}.{}",
                entry.module,
                entry.name
            );
            native_regions_support::assert_valid_standalone_wasm(&prepared);
        }
        #[cfg(not(all(feature = "native-regions", not(target_arch = "wasm32"))))]
        {
            assert_eq!(prepared.compiled_regions(), 0);
        }
    }
}

#[test]
fn differential_curried_closures_nominal_records_and_numeric_semantics() {
    let entries = [
        Name::new("Regions.Test", "curried_state_pipeline"),
        Name::new("Regions.Test", "nominal_wrapper_roundtrip"),
        Name::new("Regions.Test", "record_update_and_field"),
        Name::new("Regions.Test", "numeric_and_nan_guards"),
        Name::new("Regions.Test", "div_zero_bail_recovery"),
        Name::new("Regions.Test", "cell_identity_preserved"),
    ];
    let program = lower_source(REGIONS_SRC, &entries);
    assert_diff_rendered(
        &program,
        &entries[0],
        &[
            || vec![Value::Int(10), Value::Int(7)],
            || vec![Value::Int(-3), Value::Int(5)],
        ],
        true,
    );
    assert_diff_rendered(
        &program,
        &entries[1],
        &[|| vec![Value::Int(42)], || vec![Value::Int(-9)]],
        true,
    );
    assert_diff_rendered(
        &program,
        &entries[2],
        &[|| vec![Value::Int(15)], || vec![Value::Int(0)]],
        true,
    );
    assert_diff_rendered(
        &program,
        &entries[3],
        &[
            || vec![Value::Float(1.5), Value::Int(0)],
            || vec![Value::Float(f64::NAN), Value::Int(5)],
            || vec![Value::Float(-0.0), Value::Int(-1)],
        ],
        true,
    );
    assert_diff_rendered(
        &program,
        &entries[4],
        &[
            || vec![Value::Int(17), Value::Int(5)],
            || vec![Value::Int(17), Value::Int(0)],
        ],
        true,
    );
    // the contents of a `Ref` are outside the heap, so the Engine runs this
    assert_diff_rendered(&program, &entries[5], &[|| vec![Value::Int(25)]], false);
}

#[test]
fn concurrent_calls_to_same_prepared_region_serialize_safely_and_match_reference() {
    let entry = Name::new("Regions.Test", "curried_state_pipeline");
    let program = lower_source(REGIONS_SRC, slice::from_ref(&entry));
    let prepared = Arc::new(native::prepare(&program, &entry).expect("prepare region"));
    let expected: Vec<(i32, i32, String)> = (0..8)
        .map(|i| {
            let init = i * 5 - 3;
            let delta = i + 2;
            let (t0, _) = run_reference_rendered(
                &program,
                &entry,
                vec![Value::Int(init), Value::Int(delta)],
                200_000,
            );
            (init, delta, t0)
        })
        .collect();

    let handles: Vec<_> = (0..4)
        .map(|tid| {
            let prep = Arc::clone(&prepared);
            let cases = expected.clone();
            thread::spawn(move || {
                for round in 0..16 {
                    let (init, delta, ref want) = cases[(tid + round) % cases.len()];
                    let (got, _, counters) = run_native_prepared_rendered(
                        &prep,
                        vec![Value::Int(init), Value::Int(delta)],
                        200_000,
                        RegionBailoutHook::None,
                    );
                    assert_eq!(&got, want, "concurrent call mismatch on thread {tid}");
                    if native::is_native_regions_enabled() {
                        assert!(counters.region_calls >= 1);
                        assert_eq!(counters.region_bailouts, 0);
                    }
                }
            })
        })
        .collect();
    for h in handles {
        h.join().expect("worker thread panicked");
    }
}

#[test]
fn closed_record_field_slot_fast_and_reordered_presentation_match_reference() {
    let src = r"
module Regions.RecSlot exposing (sum_fields)
sum_fields : { a : Int; b : Int; c : Int } -> Int
let sum_fields r =
  r.a * 100 + r.b * 10 + r.c
";
    let entry = Name::new("Regions.RecSlot", "sum_fields");
    let prog = lower_source(src, slice::from_ref(&entry));
    let prep = native::prepare(&prog, &entry).expect("prepare sum_fields");

    for order in [
        [("a", 2), ("b", 5), ("c", 9)],
        [("c", 9), ("a", 2), ("b", 5)],
    ] {
        let make = |heap: &mut Heap| {
            let pairs = order
                .iter()
                .map(|&(k, v)| (k.to_owned(), Value::Int(v)))
                .collect();
            heap.record(pairs).expect("alloc record")
        };
        let mut h0 = Heap::new();
        let input0 = make(&mut h0);
        let t0_report =
            reference::execute_program_outcome(&mut h0, &prog, &entry, vec![input0], 100_000);
        let ProgramOutcome::Returned(Value::Int(v0)) = t0_report.outcome else {
            panic!("expected Int from reference");
        };
        h0.finish().expect("reference leaked");
        assert_eq!(v0, 259);

        let (t2, _, counters) = {
            let mut h2 = Heap::new();
            let rec2 = make(&mut h2);
            let res = native::execute_prepared_with_region_hook(
                &mut h2,
                &prep,
                vec![rec2],
                100_000,
                HostMode::Deterministic,
                RegionBailoutHook::None,
            );
            let ProgramOutcome::Returned(Value::Int(v2)) = res.report.outcome else {
                panic!("expected Int from native");
            };
            h2.finish().expect("native zero leaks");
            (v2, res.report.stdout, res.counters)
        };
        assert_eq!(t2, v0);
        if native::is_native_regions_enabled() {
            assert!(counters.region_calls >= 1);
            assert_eq!(counters.region_bailouts, 0);
        }
    }
}

#[test]
fn a_loop_makes_over_64mib_while_little_is_live() {
    let entry = Name::new("Regions.Test", "compacting_loop_over_64mib");
    let program = lower_source(REGIONS_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare compacting loop");
    // 250,000 iterations * ~300 bytes/iter > 75 MiB cumulative, yet only 1 live
    // record survives each iteration.
    let iters = 250_000;
    let (t0, _) = run_reference_rendered(&program, &entry, vec![Value::Int(iters)], 50_000_000);
    let (t2, _, counters) = run_native_prepared_rendered(
        &prepared,
        vec![Value::Int(iters)],
        50_000_000,
        RegionBailoutHook::None,
    );
    assert_eq!(t2, t0);
    if native::is_native_regions_enabled() {
        assert!(counters.region_calls >= 1);
        assert_eq!(counters.region_bailouts, 0, "{counters:?}");
        assert!(counters.heap_words < 100_000, "{counters:?}");
    }
}

#[test]
fn a_region_can_keep_over_64mib_live() {
    let entry = Name::new("Regions.Test", "retaining_loop");
    let program = lower_source(REGIONS_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare retaining loop");
    // 350 live strings of 256 KiB take more than 87 MiB
    let count = 350;
    let (t0, _) = run_reference_rendered(&program, &entry, vec![Value::Int(count)], 50_000_000);
    let (t2, _, counters) = run_native_prepared_rendered(
        &prepared,
        vec![Value::Int(count)],
        50_000_000,
        RegionBailoutHook::None,
    );
    assert_eq!(t2, t0);
    if native::is_native_regions_enabled() {
        assert!(counters.region_completed >= 1, "{counters:?}");
        assert_eq!(counters.region_bailouts, 0, "{counters:?}");
    }
}

#[test]
fn a_foreign_cell_handle_faults_without_leaks() {
    let cell_src = r"
module Regions.CellArg exposing (make_cell, check_same)

import Ref
make_cell : Int ->{Alloc} Ref Int
let make_cell n = Ref.make n

check_same : Ref Int -> (Bool, Int)
let check_same r =
  let ok = Ref.same r r
  let n = if ok then 1 + 2 else 0
  (ok, n)
";
    let make_entry = Name::new("Regions.CellArg", "make_cell");
    let cell_entry = Name::new("Regions.CellArg", "check_same");
    let cell_prog = lower_source(cell_src, &[make_entry.clone(), cell_entry.clone()]);
    let cell_prep = native::prepare(&cell_prog, &cell_entry).expect("prepare check_same");

    let mut h_foreign = Heap::new();
    let foreign_rep = reference::execute_program_outcome(
        &mut h_foreign,
        &cell_prog,
        &make_entry,
        vec![Value::Int(10)],
        10_000,
    );
    let ProgramOutcome::Returned(fcell) = foreign_rep.outcome else {
        panic!("expected Cell returned from make_cell");
    };

    let mut h_run = Heap::new();
    let r2 = native::execute_prepared_with_region_hook(
        &mut h_run,
        &cell_prep,
        vec![fcell],
        100_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    assert!(matches!(r2.report.outcome, ProgramOutcome::Fault(_)));
    let _ = r2.report.outcome.release(&mut h_run);
    h_run.finish().expect("zero leaks on foreign cell replay");
    h_foreign.finish().expect("zero leaks on foreign heap");
}
