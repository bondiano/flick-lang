//! End-to-end native C FFI tests on Reference, the Engine, and native code (`#987`).
#![cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]

mod c_ffi_support;

use c_ffi_support::{
    ALL_TIERS, assert_int_on_all_tiers, compile_vm_source, lock_c_state, run_on_tier,
};
use flick_vm::engine::native;
use flick_vm::ffi::link_program;
use flick_vm::reference::{ProgramOutcome, Value};
use flick_vm::sandbox::CapabilitySet;
use flick_vm::session::VmSession;
use flick_vm::stdlib::format_uncaught_cause;

#[test]
fn scalars_strings_bytes_and_raw_pointers_round_trip_across_all_tiers() {
    let _guard = lock_c_state();
    let lowered = compile_vm_source(
        r#"module App.Main exposing (main)

import Bytes exposing (Bytes)
import Int8
import Int16
import Int64
import UInt8
import UInt16
import UInt32
import UInt64
import Float32

@c "pointer"
type RawPtr

c_noop : Unit ->{IO} Unit
foreign c_noop from "__FIXTURE_LIB__" "c_noop"
  arity 0

c_not_bool : Bool -> Bool
foreign pure c_not_bool from "__FIXTURE_LIB__" "c_not_bool"

c_add_i8 : Int8 -> Int8 -> Int8
foreign pure c_add_i8 from "__FIXTURE_LIB__" "c_add_i8"

c_add_u8 : UInt8 -> UInt8 -> UInt8
foreign pure c_add_u8 from "__FIXTURE_LIB__" "c_add_u8"

c_add_i16 : Int16 -> Int16 -> Int16
foreign pure c_add_i16 from "__FIXTURE_LIB__" "c_add_i16"

c_add_u16 : UInt16 -> UInt16 -> UInt16
foreign pure c_add_u16 from "__FIXTURE_LIB__" "c_add_u16"

c_add_i32 : Int -> Int -> Int
foreign pure c_add_i32 from "__FIXTURE_LIB__" "c_add_i32"

c_add_u32 : UInt32 -> UInt32 -> UInt32
foreign pure c_add_u32 from "__FIXTURE_LIB__" "c_add_u32"

c_add_i64 : Int64 -> Int64 -> Int64
foreign pure c_add_i64 from "__FIXTURE_LIB__" "c_add_i64"

c_add_u64 : UInt64 -> UInt64 -> UInt64
foreign pure c_add_u64 from "__FIXTURE_LIB__" "c_add_u64"

c_mul_f32 : Float32 -> Float32 -> Float32
foreign pure c_mul_f32 from "__FIXTURE_LIB__" "c_mul_f32"

c_fma_f64 : Float -> Float -> Float -> Float
foreign pure c_fma_f64 from "__FIXTURE_LIB__" "c_fma_f64"

c_utf8_byte_len : String -> Int
foreign pure c_utf8_byte_len from "__FIXTURE_LIB__" "c_utf8_byte_len"

c_greeting : Bool -> Option String
foreign pure c_greeting from "__FIXTURE_LIB__" "c_greeting"
  nullable

c_opt_str_len : Option String -> Int
foreign pure c_opt_str_len from "__FIXTURE_LIB__" "c_opt_str_len"
  optional 0

c_sum_bytes : Bytes -> Int -> Int
foreign pure c_sum_bytes from "__FIXTURE_LIB__" "c_sum_bytes"

c_ptr_slot_addr : Int ->{IO} Option RawPtr
foreign c_ptr_slot_addr from "__FIXTURE_LIB__" "c_ptr_slot_addr"
  nullable

c_ptr_write : RawPtr -> Int ->{IO} Unit
foreign c_ptr_write from "__FIXTURE_LIB__" "c_ptr_write"

c_ptr_read : Option RawPtr ->{IO} Int
foreign c_ptr_read from "__FIXTURE_LIB__" "c_ptr_read"
  optional 0

main : Unit ->{IO} Int
let main () =
  let _ = c_noop ()
  let ok_bool = c_not_bool false && not (c_not_bool true)
  let ok_i8 = Int8.to_int (c_add_i8 (-40i8) (-30i8)) == -70
  let ok_u8 = UInt8.to_int (c_add_u8 200u8 50u8) == 250
  let ok_i16 = Int16.to_int (c_add_i16 (-1000i16) (-234i16)) == -1234
  let ok_u16 = UInt16.to_int (c_add_u16 60000u16 5000u16) == 65000
  let ok_i32 = c_add_i32 (-100) 142 == 42
  let ok_u32 = c_add_u32 30000u32 12000u32 == 42000u32
  let ok_i64 = c_add_i64 (-500000i64) 500099i64 == 99i64
  let ok_u64 = c_add_u64 1000u64 2345u64 == 3345u64
  let ok_f32 = Float32.to_float (c_mul_f32 1.5f32 4.0f32) == 6.0
  let ok_f64 = c_fma_f64 2.5 4.0 0.5 == 10.5
  let ok_str = c_utf8_byte_len "привет" == 12
  let ok_opt_str = match (c_greeting true, c_greeting false) with
    | (Some s, None) -> s == "hello from C" && c_opt_str_len (Some "abcde") == 5 && c_opt_str_len None == -1
    | _ -> false
  let ok_bytes = match Bytes.from_list [10, 20, 30, 40] with
    | Ok bs -> c_sum_bytes bs (Bytes.length bs) == 100
    | Err _ -> false
  let ok_ptr = match (c_ptr_slot_addr 2, c_ptr_slot_addr (-1)) with
    | (Some p, None) ->
        let _ = c_ptr_write p 777
        c_ptr_read (Some p) == 777 && c_ptr_read None == -999
    | _ -> false
  if ok_bool && ok_i8 && ok_u8 && ok_i16 && ok_u16 && ok_i32 && ok_u32 && ok_i64 && ok_u64 && ok_f32 && ok_f64 && ok_str && ok_opt_str && ok_bytes && ok_ptr then 1 else 0
"#,
    );
    assert_int_on_all_tiers(&lowered, 1);
}

#[test]
fn c_structs_by_value_preserve_padding_and_declaration_field_order_across_all_tiers() {
    let lowered = compile_vm_source(
        r#"module App.Main exposing (main)

@c "struct"
type Vec2 = Vec2 Float Float

@c "struct"
type Padded = Padded Int8 Int64 Float32 Float Bool

@c "struct"
type NonAlpha = NonAlpha { z_first : Int; a_second : Float; m_third : Int8 }

@c "struct"
unboxed type NonAlphaUnboxed = NonAlphaUnboxed { z_first : Int; a_second : Float; m_third : Int8 }

c_vec2_scale : Vec2 -> Float -> Vec2
foreign pure c_vec2_scale from "__FIXTURE_LIB__" "c_vec2_scale"

c_vec2_dot : Vec2 -> Vec2 -> Float
foreign pure c_vec2_dot from "__FIXTURE_LIB__" "c_vec2_dot"

c_padded_roundtrip : Padded -> Padded
foreign pure c_padded_roundtrip from "__FIXTURE_LIB__" "c_padded_roundtrip"

c_padded_check : Padded -> Int64
foreign pure c_padded_check from "__FIXTURE_LIB__" "c_padded_check"

c_non_alpha_make : Int -> Float -> Int8 -> NonAlpha
foreign pure c_non_alpha_make from "__FIXTURE_LIB__" "c_non_alpha_make"

c_non_alpha_score : NonAlpha -> Float
foreign pure c_non_alpha_score from "__FIXTURE_LIB__" "c_non_alpha_score"

c_non_alpha_unboxed_make : Int -> Float -> Int8 -> NonAlphaUnboxed
foreign pure c_non_alpha_unboxed_make from "__FIXTURE_LIB__" "c_non_alpha_make"

c_non_alpha_unboxed_score : NonAlphaUnboxed -> Float
foreign pure c_non_alpha_unboxed_score from "__FIXTURE_LIB__" "c_non_alpha_score"

pure_hot_sum : Int -> Int -> Int
let rec pure_hot_sum n acc =
  if n <= 0 then acc else pure_hot_sum (n - 1) (acc + n)

main : Unit -> Int
let main () =
  let scaled = c_vec2_scale (Vec2 3.0 4.0) 2.0
  let dot = c_vec2_dot scaled (Vec2 1.0 0.5)
  let p0 = Padded 7i8 500i64 1.5f32 2.25 false
  let chk = match c_padded_roundtrip p0 with
    | Padded t2 b2 h2 pr2 fl2 -> c_padded_check (Padded t2 b2 h2 pr2 fl2)
  let score = match c_non_alpha_make 4 0.5 3i8 with
    | NonAlpha r -> c_non_alpha_score (NonAlpha { z_first = r.z_first + 1; a_second = r.a_second; m_third = r.m_third })
  let score_unboxed = match c_non_alpha_unboxed_make 4 0.5 3i8 with
    | NonAlphaUnboxed r -> c_non_alpha_unboxed_score (NonAlphaUnboxed { z_first = r.z_first + 1; a_second = r.a_second; m_third = r.m_third })
  let hot = pure_hot_sum 10 0
  if dot == 10.0 && chk == 1913i64 && score == 53.5 && score_unboxed == 53.5 && hot == 55 then 42 else 0
"#,
    );
    let prepared_t2 = native::prepare(&lowered.program, &lowered.entry).expect("native prepare");
    assert!(
        !cfg!(feature = "native-regions") || prepared_t2.compiled_regions() > 0,
        "pure helper alongside native C FFI should compile to a native region"
    );
    assert_int_on_all_tiers(&lowered, 42);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "covers scope close, owned transfer, typed raise unwind, defect unwind, and use-after-owned across all tiers"
)]
fn opaque_handles_finalize_exactly_once_across_exit_paths_and_owned_disarms_finalizer() {
    let _guard = lock_c_state();

    // 1. Normal exit + lexical `scope` close runs C finalizer once with zero leaks.
    let normal_and_scope = compile_vm_source(
        r#"module App.Main exposing (main)

@c from "__FIXTURE_LIB__" "c_counter_free"
type Counter

c_counter_reset_stats : Unit ->{IO} Unit
foreign c_counter_reset_stats from "__FIXTURE_LIB__" "c_counter_reset_stats"
  arity 0

c_counter_live_count : Unit ->{IO} Int
foreign c_counter_live_count from "__FIXTURE_LIB__" "c_counter_live_count"
  arity 0

c_counter_finalizer_runs : Unit ->{IO} Int
foreign c_counter_finalizer_runs from "__FIXTURE_LIB__" "c_counter_finalizer_runs"
  arity 0

c_counter_owned_consumes : Unit ->{IO} Int
foreign c_counter_owned_consumes from "__FIXTURE_LIB__" "c_counter_owned_consumes"
  arity 0

c_counter_bad_frees : Unit ->{IO} Int
foreign c_counter_bad_frees from "__FIXTURE_LIB__" "c_counter_bad_frees"
  arity 0

c_counter_new : Int ->{IO} Counter
foreign c_counter_new from "__FIXTURE_LIB__" "c_counter_new"

c_counter_add : Counter -> Int ->{IO} Int
foreign c_counter_add from "__FIXTURE_LIB__" "c_counter_add"

c_counter_get : Counter ->{IO} Int
foreign c_counter_get from "__FIXTURE_LIB__" "c_counter_get"

c_counter_consume_owned : Counter ->{IO} Int
foreign c_counter_consume_owned from "__FIXTURE_LIB__" "c_counter_consume_owned"
  owned 0

main : Unit ->{IO, Async} Int
let main () =
  let _ = c_counter_reset_stats ()
  let scoped_val = scope s {
    let h = c_counter_new 10
    let _ = c_counter_add h 5
    c_counter_get h
  }
  let freed_at_scope_end = c_counter_finalizer_runs () == 1 && c_counter_live_count () == 0
  let h2 = c_counter_new 30
  let _ = c_counter_add h2 12
  let consumed = c_counter_consume_owned h2
  let owned_ok =
    consumed == 42
    && c_counter_owned_consumes () == 1
    && c_counter_finalizer_runs () == 1
    && c_counter_live_count () == 0
    && c_counter_bad_frees () == 0
  if scoped_val == 15 && freed_at_scope_end && owned_ok then 100 else 0
"#,
    );
    assert_int_on_all_tiers(&normal_and_scope, 100);

    // Pin the fixture shared library across cross-program stat checks so `dlclose` does
    // not reset the C fixture's static counters when each program's `LinkedFfi` drops.
    let _pin_fixture_lib =
        link_program(&normal_and_scope.program, CapabilitySet::all()).expect("pin fixture dylib");

    // 2. Typed `Fail.fail` unwind drops live handle on the frame stack and runs C finalizer once.
    let raise_prog = compile_vm_source(
        r#"module App.Main exposing (main)

@c from "__FIXTURE_LIB__" "c_counter_free"
type Counter

type error AbortErr = AbortErr

c_counter_reset_stats : Unit ->{IO} Unit
foreign c_counter_reset_stats from "__FIXTURE_LIB__" "c_counter_reset_stats"
  arity 0

c_counter_new : Int ->{IO} Counter
foreign c_counter_new from "__FIXTURE_LIB__" "c_counter_new"

c_counter_add : Counter -> Int ->{IO} Int
foreign c_counter_add from "__FIXTURE_LIB__" "c_counter_add"

c_counter_get : Counter ->{IO} Int
foreign c_counter_get from "__FIXTURE_LIB__" "c_counter_get"

abort_now : Unit ->{; AbortErr} Int
let abort_now () = Fail.fail AbortErr

main : Unit ->{IO; AbortErr} Int
let main () =
  let _ = c_counter_reset_stats ()
  let h = c_counter_new 7
  let _ = c_counter_add h 3
  let after = abort_now ()
  after + c_counter_get h
"#,
    );
    let check_stats = compile_vm_source(
        r#"module App.Main exposing (main)

c_counter_live_count : Unit ->{IO} Int
foreign c_counter_live_count from "__FIXTURE_LIB__" "c_counter_live_count"
  arity 0

c_counter_finalizer_runs : Unit ->{IO} Int
foreign c_counter_finalizer_runs from "__FIXTURE_LIB__" "c_counter_finalizer_runs"
  arity 0

c_counter_bad_frees : Unit ->{IO} Int
foreign c_counter_bad_frees from "__FIXTURE_LIB__" "c_counter_bad_frees"
  arity 0

main : Unit ->{IO} Int
let main () =
  if c_counter_live_count () == 0 && c_counter_finalizer_runs () == 1 && c_counter_bad_frees () == 0
  then 1
  else 0
"#,
    );
    for tier in ALL_TIERS {
        let (mut heap, report) = run_on_tier(&raise_prog, tier);
        assert!(
            matches!(report.outcome, ProgramOutcome::Raised(_)),
            "expected Raised on {tier:?}, got {:?}",
            report.outcome
        );
        report.outcome.release(&mut heap).expect("release raised");
        heap.finish().expect("zero leaked heap slots after raise");

        let (stats_heap, stats_rep) = run_on_tier(&check_stats, tier);
        assert!(matches!(
            stats_rep.outcome,
            ProgramOutcome::Returned(Value::Int(1))
        ));
        stats_heap.finish().expect("clean stats heap");
    }

    // 3. Defect unwind (`die`) drops live handle and runs C finalizer once with zero leaks.
    let defect_prog = compile_vm_source(
        r#"module App.Main exposing (main)

@c from "__FIXTURE_LIB__" "c_counter_free"
type Counter

c_counter_reset_stats : Unit ->{IO} Unit
foreign c_counter_reset_stats from "__FIXTURE_LIB__" "c_counter_reset_stats"
  arity 0

c_counter_new : Int ->{IO} Counter
foreign c_counter_new from "__FIXTURE_LIB__" "c_counter_new"

c_counter_get : Counter ->{IO} Int
foreign c_counter_get from "__FIXTURE_LIB__" "c_counter_get"

boom : Int -> Int
let boom x =
  if x > 0 then todo else x

main : Unit ->{IO} Int
let main () =
  let _ = c_counter_reset_stats ()
  let h = c_counter_new 19
  let v = boom (c_counter_get h)
  v + c_counter_get h
"#,
    );
    for tier in ALL_TIERS {
        let (mut heap, report) = run_on_tier(&defect_prog, tier);
        assert!(
            matches!(report.outcome, ProgramOutcome::Failed(_)),
            "expected Failed defect on {tier:?}, got {:?}",
            report.outcome
        );
        report.outcome.release(&mut heap).expect("release defect");
        heap.finish().expect("zero leaked heap slots after defect");

        let (stats_heap, stats_rep) = run_on_tier(&check_stats, tier);
        assert!(matches!(
            stats_rep.outcome,
            ProgramOutcome::Returned(Value::Int(1))
        ));
        stats_heap.finish().expect("clean stats heap");
    }

    // 4. Borrowing an already `owned`-transferred handle raises a clean defect without touching freed C memory.
    let use_after_owned = compile_vm_source(
        r#"module App.Main exposing (main)

@c from "__FIXTURE_LIB__" "c_counter_free"
type Counter

c_counter_reset_stats : Unit ->{IO} Unit
foreign c_counter_reset_stats from "__FIXTURE_LIB__" "c_counter_reset_stats"
  arity 0

c_counter_new : Int ->{IO} Counter
foreign c_counter_new from "__FIXTURE_LIB__" "c_counter_new"

c_counter_get : Counter ->{IO} Int
foreign c_counter_get from "__FIXTURE_LIB__" "c_counter_get"

c_counter_consume_owned : Counter ->{IO} Int
foreign c_counter_consume_owned from "__FIXTURE_LIB__" "c_counter_consume_owned"
  owned 0

main : Unit ->{IO} Int
let main () =
  let _ = c_counter_reset_stats ()
  let h = c_counter_new 99
  let first = c_counter_consume_owned h
  first + c_counter_get h
"#,
    );
    for tier in ALL_TIERS {
        let (mut heap, report) = run_on_tier(&use_after_owned, tier);
        match report.outcome {
            ProgramOutcome::Failed(cause) => {
                let text = format_uncaught_cause(&heap, &cause);
                assert!(
                    text.contains("after ownership was transferred to C via `owned`"),
                    "expected owned-transfer defect on {tier:?}, got: {text}"
                );
                heap.drop_cause(cause).expect("drop cause");
            }
            other => panic!("expected Failed defect on {tier:?}, got {other:?}"),
        }
        heap.finish().expect("zero leaks after use-after-owned");

        let (stats_heap, stats_rep) = run_on_tier(&check_stats, tier);
        // `c_counter_consume_owned` freed the handle (`finalizer_runs` stays 0, `bad_frees` == 0, `live_count` == 0)
        assert!(matches!(
            stats_rep.outcome,
            ProgramOutcome::Returned(Value::Int(0))
        ));
        stats_heap.finish().expect("clean stats heap");
    }

    // 5. `VmSession` heap_inventory reports zero live slots after loading C handle code.
    let mut session = VmSession::new();
    session.load_program(&normal_and_scope.program);
    assert_eq!(session.heap_inventory().total, 0);
}
