//! The Engine's copy counter of native C calls (#1829): scalars, handles and
//! `Bytes` reach C without a copy, while strings and by-value structs are copied.
#![cfg(all(feature = "ffi", not(target_arch = "wasm32")))]

mod c_ffi_support;

use c_ffi_support::{LoweredVm, assert_int_on_all_tiers, compile_sample_source};
use flick_vm::engine::native::{self, ExecutionCounters};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};

const BINDINGS: &str = r#"module App.Main exposing (main)

import Bytes exposing (Bytes)
import Int64

@c "struct"
type Vec2 = Vec2 Float Float

@c from "./flick_test_ffi_sample" "sample_counter_free"
type Counter

sample_add : Int -> Int -> Int
foreign pure sample_add from "./flick_test_ffi_sample" "sample_add"

sample_mix : Int64 -> Float -> Bool -> Float
foreign pure sample_mix from "./flick_test_ffi_sample" "sample_mix"

sample_sum_bytes : Bytes -> Int -> Int
foreign pure sample_sum_bytes from "./flick_test_ffi_sample" "sample_sum_bytes"

sample_counter_new : Int ->{IO} Counter
foreign sample_counter_new from "./flick_test_ffi_sample" "sample_counter_new"

sample_counter_add : Counter -> Int ->{IO} Int
foreign sample_counter_add from "./flick_test_ffi_sample" "sample_counter_add"

sample_bytes_fold : Bytes -> Int -> Int -> FuncRef (Int -> Int -> Int) ->{IO} Int
foreign sample_bytes_fold from "./flick_test_ffi_sample" "sample_bytes_fold"

sample_strlen : String -> Int
foreign pure sample_strlen from "./flick_test_ffi_sample" "sample_strlen"

sample_vec2_scale : Vec2 -> Float -> Vec2
foreign pure sample_vec2_scale from "./flick_test_ffi_sample" "sample_vec2_scale"
"#;

/// Runs `main` on the Engine and returns its `Int` and the run's counters.
fn engine_run(lowered: &LoweredVm) -> (i32, ExecutionCounters) {
    let prepared = match &lowered.root {
        Some(root) => native::prepare_rooted(&lowered.program, &lowered.entry, root),
        None => native::prepare(&lowered.program, &lowered.entry),
    }
    .expect("native prepare");
    let mut heap = Heap::new();
    let run = native::execute_prepared_with_counters(
        &mut heap,
        &prepared,
        vec![Value::Unit],
        u64::MAX,
        HostMode::LiveOs,
    );
    let ProgramOutcome::Returned(Value::Int(result)) = run.report.outcome else {
        panic!("expected an Int, got {:?}", run.report.outcome);
    };
    heap.finish().expect("no leaks");
    (result, run.counters)
}

#[test]
fn scalars_handles_and_bytes_cross_without_a_copy() {
    let lowered = compile_sample_source(&format!(
        r"{BINDINGS}
main : Unit ->{{IO}} Int
let main () =
  let counter = sample_counter_new 1
  let total = sample_counter_add counter 2
  let summed = match Bytes.from_list [1, 2, 3, 250] with
    | Ok bs -> sample_sum_bytes bs (Bytes.length bs)
    | Err _ -> -1
  if sample_mix 2i64 2.0 true == 4.0 then sample_add total summed else 0
"
    ));
    assert_int_on_all_tiers(&lowered, 259);
    let (result, counters) = engine_run(&lowered);
    assert_eq!(result, 259);
    assert_eq!(counters.ffi_calls, 5);
    assert_eq!(counters.ffi_copies, 0, "{counters:?}");
}

/// A string argument is copied out of the flat heap and into a C string; a
/// struct is copied out by value, and its result read from C and back in.
#[test]
fn strings_and_by_value_structs_are_counted_as_copies() {
    let lowered = compile_sample_source(&format!(
        r#"{BINDINGS}
main : Unit -> Int
let main () =
  let len = sample_strlen "héllo"
  match sample_vec2_scale (Vec2 1.0 2.0) 3.0 with
    | Vec2 x y -> if x == 3.0 && y == 6.0 then len else 0
"#
    ));
    assert_int_on_all_tiers(&lowered, 6);
    let (result, counters) = engine_run(&lowered);
    assert_eq!(result, 6);
    assert_eq!(counters.ffi_calls, 2);
    assert_eq!(counters.ffi_copies, 2 + 3, "{counters:?}");
}

/// C reads the lent bytes between callbacks that allocate on the flat heap.
#[test]
fn lent_bytes_stay_valid_while_callbacks_allocate() {
    let lowered = compile_sample_source(&format!(
        r"{BINDINGS}
weigh : Int -> Int -> Int
let weigh acc b = acc + b + String.length (Int.to_string (acc * 1000 + b))

main : Unit ->{{IO}} Int
let main () =
  match Bytes.from_list [7, 200, 0, 99, 31] with
    | Ok bs -> sample_bytes_fold bs (Bytes.length bs) 0 weigh
    | Err _ -> -1
"
    ));
    let expected = [7, 200, 0, 99, 31].iter().fold(0i32, |acc, &b| {
        let digits = i32::try_from((acc * 1000 + b).to_string().len()).expect("small");
        acc + b + digits
    });
    assert_int_on_all_tiers(&lowered, expected);
    assert_eq!(engine_run(&lowered).0, expected);
}

/// C gets the address of the first byte of a slice, inside the bytes it is of.
#[test]
fn a_slice_is_lent_where_it_lies() {
    let lowered = compile_sample_source(&format!(
        r"{BINDINGS}
summed : Bytes -> Int
let summed bs = sample_sum_bytes bs (Bytes.length bs)

main : Unit ->{{IO}} Int
let main () =
  match Bytes.from_list [100, 1, 2, 3, 100] with
    | Err _ -> -1
    | Ok whole ->
      match Bytes.slice 1 4 whole with
      | Some part -> summed part * 1000 + summed whole
      | None -> -2
"
    ));
    assert_int_on_all_tiers(&lowered, 6206);
    let (result, counters) = engine_run(&lowered);
    assert_eq!((result, counters.ffi_copies), (6206, 0), "{counters:?}");
}
