//! Differential, bailout, and boundary tests for `Int64` operations in native pure regions.

use std::collections::BTreeMap;
use std::slice;

#[cfg(not(debug_assertions))]
use std::time::Instant;

use flick_core::ir::Lit;
use flick_core::ir::memory::{
    Block, Exit, FixedWidthIntrinsic, Function, Global, Instruction, Intrinsic, Name, Operation,
    Program,
};
use flick_core::opt::perceus;
use flick_vm::engine;
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::{self, DefectCode, Heap, HostMode, ProgramOutcome, Reason, Value};

#[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
use super::native_regions_support::assert_valid_standalone_wasm;
use super::native_regions_support::{
    assert_diff_rendered, lower_source, run_engine_rendered, run_native_prepared_rendered,
    run_reference_rendered,
};

const INT64_REPRO_SRC: &str = r"
module Regions.Int64 exposing (
  run_repro,
  int64_boundaries,
  int64_bitwise_and_conv,
  int64_all_conversions_and_pow,
  int64_float_to_int_boundaries,
  int64_checked_and_unsafe,
  d11_blink_pure,
)

import Float32
import Int8
import Int16
import Int32
import Int64
import Std.Base exposing (into)
import UInt8
import UInt16
import UInt32
import UInt64

f32_to_f64 : Float32 -> Float
let f32_to_f64 = into

step : Int64 -> Int64
let step n =
  if n < 10i64 then n * 2024i64
  else if n < 100i64 then n / 10i64
  else n * 3i64 % 1000003i64

run_repro : Int -> Int64
let run_repro iters =
  let mut i = 0
  let mut acc = 1i64
  while i < iters do
    acc = step acc
    i = i + 1
  acc

int64_boundaries : Int -> (Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Bool, Bool, Bool, Bool, Bool, Bool)
let int64_boundaries seed =
  let min_v = -9223372036854775808i64
  let max_v = 9223372036854775807i64
  let s64 = Int64.from_int seed
  let add_ov = max_v + 1i64 + s64
  let sub_ov = min_v - 1i64 - s64
  let mul_ov = 4294967296i64 * 4294967296i64
  let neg_min = -min_v
  let neg_s = -s64
  let div_zero = 42i64 / 0i64
  let rem_zero = 42i64 % 0i64
  let div_min_neg1 = min_v / -1i64
  let rem_min_neg1 = min_v % -1i64
  let div_max_neg1 = max_v / -1i64
  let rem_max_neg1 = max_v % -1i64
  let div_min_2 = min_v / 2i64
  let rem_min_2 = min_v % 2i64
  let div_neg = -7i64 / 2i64
  let rem_neg = -7i64 % 2i64
  let div_by_neg = 7i64 / -2i64
  let rem_by_neg = 7i64 % -2i64
  let div_both_neg = -7i64 / -2i64
  let rem_both_neg = -7i64 % -2i64
  let lt_check = min_v < max_v && not (max_v < min_v) && not (min_v < min_v)
  let le_check = min_v <= min_v && min_v <= max_v && not (max_v <= min_v)
  let gt_check = max_v > min_v && not (min_v > max_v) && not (max_v > max_v)
  let ge_check = max_v >= max_v && max_v >= min_v && not (min_v >= max_v)
  let eq_check = (s64 == Int64.from_int seed) && not (min_v == max_v)
  let ne_check = (min_v != max_v) && not (s64 != Int64.from_int seed)
  (
    add_ov, sub_ov, mul_ov, neg_min, neg_s,
    div_zero, rem_zero, div_min_neg1, rem_min_neg1,
    div_max_neg1, rem_max_neg1, div_min_2, rem_min_2,
    div_neg, rem_neg, div_by_neg, rem_by_neg, div_both_neg, rem_both_neg,
    lt_check, le_check, gt_check, ge_check, eq_check, ne_check,
  )

int64_bitwise_and_conv : Int -> (Int, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Float)
let int64_bitwise_and_conv seed =
  let a = Int64.from_int seed * 1000000007i64 + -7046029254386353131i64
  let b = 0x0F0F_0F0F_0F0F_0F0Fi64
  let low32 = Int32.wrapping_from_int64 a
  let band = Int64.bit_and a b
  let bor = Int64.bit_or a b
  let bxor = Int64.bit_xor a b
  let bnot = Int64.bit_not a
  let shl = Int64.shift_left a 67
  let shr = Int64.shift_right a 50
  let shru = Int64.shift_right_unsigned a 50
  let from_u64 = Int64.wrapping_from_uint64 18446744073709551615u64
  let flt = Int64.to_float a
  (low32, band, bor, bxor, bnot, shl, shr, shru, from_u64, flt)

int64_all_conversions_and_pow : Int -> (Int64, Int64, Int64, Int64, Int64, Int64, UInt64, Float, Float, Int64, Int64, Int64, Int64, Int64)
let int64_all_conversions_and_pow seed =
  let v = Int64.from_int seed * 4294967299i64 + -9223372036854775808i64
  let i8 = Int8.wrapping_from_int64 v
  let i16 = Int16.wrapping_from_int64 v
  let i32 = Int32.wrapping_from_int64 v
  let u8 = UInt8.wrapping_from_int64 v
  let u16 = UInt16.wrapping_from_int64 v
  let u32 = UInt32.wrapping_from_int64 v
  let u64 = UInt64.wrapping_from_int64 v
  let f32 = Int64.to_float32 v
  let f64 = Int64.to_float v
  let r_i8 = Int64.from_int8 i8
  let r_i16 = Int64.from_int16 i16
  let r_i32 = Int64.from_int32 i32
  let r_u8 = Int64.from_uint8 u8
  let r_u16 = Int64.from_uint16 u16
  let r_u32 = Int64.from_uint32 u32
  let r_f32 = f32_to_f64 f32
  let round_small = r_i8 + r_i16 + r_i32
  let round_unsigned = r_u8 + r_u16 + r_u32 + Int64.wrapping_from_uint64 u64
  let p0 = 0i64 ** 0i64
  let p63 = (-2i64) ** 63i64
  let pneg = 3i64 ** -1i64
  (r_i8, r_i16, r_i32, r_u8, r_u16, r_u32, u64, r_f32, f64, round_small, round_unsigned, p0, p63, pneg)

int64_float_to_int_boundaries : Int -> (Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Float, Float)
let int64_float_to_int_boundaries sel =
  let nan64 = 0.0 / 0.0
  let inf64 = 1.0 / 0.0
  let ninf64 = -1.0 / 0.0
  let big_f = if sel == 0 then 1.0e30 else if sel > 0 then 18446744073709551616.0 else -1.5e19
  let huge_f = 1.0e300
  let small_f = -1.9
  let from_u = Int64.wrapping_from_uint64 18446744073709551615u64
  let c_nan = Int64.truncate nan64
  let c_inf = Int64.truncate inf64
  let c_ninf = Int64.truncate ninf64
  let c_sat_neg = Int64.saturating_from_float ninf64
  let c_sat_pos = Int64.saturating_from_float inf64
  let c_wrap_neg = Int64.from_float32 (Float32.from_float small_f)
  let c_big = Int64.truncate big_f
  let c_huge = Int64.truncate huge_f
  let f32_max = f32_to_f64 (UInt64.to_float32 18446744073709551615u64)
  let f64_max = UInt64.to_float 18446744073709551615u64
  let c_wrap_val =
    match c_wrap_neg with
    | Some x -> x
    | None -> -123i64
  (
    from_u,
    c_nan,
    c_inf,
    c_ninf,
    c_sat_neg,
    c_sat_pos,
    c_wrap_val,
    c_big + c_huge,
    f32_max,
    f64_max,
  )

int64_checked_and_unsafe : Int -> Int64
let int64_checked_and_unsafe d =
  let a = -9223372036854775808i64
  let div_res = Int64.checked_div a (Int64.from_int d)
  let base =
    match div_res with
    | Ok q -> q
    | Err _ -> -7i64
  if d == -999 then Int64.unsafe_div base 0i64 else base + Int64.unsafe_rem 19i64 5i64

half_large : Int64 -> (Int64, Int64)
let half_large x =
  let mut p = 100000i64
  let mut p2 = 10000000000i64
  let mut stop = false
  while not stop do
    let np = p * 10i64
    let np2 = p2 * 100i64
    if np2 <= 0i64 || x < np2 then
      stop = true
    else
      p = np
      p2 = np2
  (x / p, x % p)

half : Int64 -> (Int64, Int64)
let half x =
  if x < 100i64 then (x / 10i64, x % 10i64)
  else if x < 10000i64 then (x / 100i64, x % 100i64)
  else if x < 1000000i64 then (x / 1000i64, x % 1000i64)
  else if x < 100000000i64 then (x / 10000i64, x % 10000i64)
  else half_large x

slot : Int64 -> Int
let slot x =
  if x < 1000i64 then Int32.wrapping_from_int64 x else -1

d11_blink_pure : Int -> Int64
let d11_blink_pure iters =
  let mut i = 0
  let mut x = 125i64
  let mut acc = 0i64
  while i < iters do
    if x == 0i64 then
      x = 1i64
    else if x < 10i64 || (x >= 100i64 && x < 1000i64) || (x >= 10000i64 && x < 100000i64) then
      x = x * 2024i64
    else
      let (l, r) = half x
      acc = acc + l + Int64.from_int (slot r)
      x = l + r + 17i64
    i = i + 1
  acc + x
";

#[test]
fn repro_1842_step_200k_runs_with_zero_bailouts_and_matches_reference() {
    let entry = Name::new("Regions.Int64", "run_repro");
    let program = lower_source(INT64_REPRO_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare run_repro");
    #[cfg(all(feature = "native-regions", not(target_arch = "wasm32")))]
    assert_valid_standalone_wasm(&prepared);
    let args = || vec![Value::Int(200_000)];
    let (t0, _) = run_reference_rendered(&program, &entry, args(), 20_000_000);
    let (t1, _) = run_engine_rendered(&program, &entry, args(), 20_000_000);
    let (t2, _, counters) =
        run_native_prepared_rendered(&prepared, args(), 20_000_000, RegionBailoutHook::None);
    assert_eq!(t1, t0);
    assert_eq!(t2, t0);
    if native::is_native_regions_enabled() {
        assert!(
            counters.region_calls >= 1,
            "expected region_calls >= 1, got {counters:?}"
        );
        assert_eq!(
            counters.region_bailouts, 0,
            "expected 0 bailouts on 200k Int64 step loop, got {counters:?}"
        );
    }
    #[cfg(not(debug_assertions))]
    if native::is_native_regions_enabled() {
        let engine_prep = engine::prepare(&program, &entry).expect("prepare engine");
        let t_eng = Instant::now();
        let mut h_eng = Heap::new();
        let eng_report = engine::execute_prepared_outcome(
            &mut h_eng,
            &engine_prep,
            args(),
            20_000_000,
            HostMode::Deterministic,
        );
        let eng_dt = t_eng.elapsed();
        let _ = eng_report.outcome.release(&mut h_eng);
        h_eng.finish().expect("engine zero leaks");

        let t_nat = Instant::now();
        let (_, _, fast_counters) =
            run_native_prepared_rendered(&prepared, args(), 20_000_000, RegionBailoutHook::None);
        let nat_dt = t_nat.elapsed();
        assert_eq!(fast_counters.region_bailouts, 0);
        assert!(
            nat_dt < eng_dt,
            "expected release native region ({nat_dt:?}) faster than interpreted Engine ({eng_dt:?})"
        );
        eprintln!(
            "repro_1842 200k release: native={nat_dt:?} engine={eng_dt:?} ratio={:.2}x",
            eng_dt.as_secs_f64() / nat_dt.as_secs_f64().max(1e-9)
        );
    }
}

#[test]
fn int64_boundaries_and_conversions_match_reference() {
    let pure_entries = [
        Name::new("Regions.Int64", "int64_boundaries"),
        Name::new("Regions.Int64", "int64_bitwise_and_conv"),
        Name::new("Regions.Int64", "int64_all_conversions_and_pow"),
    ];
    let fallback_entry = Name::new("Regions.Int64", "int64_float_to_int_boundaries");
    let d11_entry = Name::new("Regions.Int64", "d11_blink_pure");
    let all_entries = [
        pure_entries[0].clone(),
        pure_entries[1].clone(),
        pure_entries[2].clone(),
        fallback_entry.clone(),
        d11_entry.clone(),
    ];
    let program = lower_source(INT64_REPRO_SRC, &all_entries);
    for entry in &pure_entries {
        assert_diff_rendered(
            &program,
            entry,
            &[
                || vec![Value::Int(0)],
                || vec![Value::Int(7)],
                || vec![Value::Int(-13)],
                || vec![Value::Int(i32::MIN)],
                || vec![Value::Int(i32::MAX)],
            ],
            true,
        );
    }
    assert_diff_rendered(
        &program,
        &fallback_entry,
        &[
            || vec![Value::Int(-1)],
            || vec![Value::Int(0)],
            || vec![Value::Int(1)],
        ],
        false,
    );
    assert_diff_rendered(
        &program,
        &d11_entry,
        &[|| vec![Value::Int(1)], || vec![Value::Int(5_000)]],
        true,
    );
}

#[test]
fn direct_fixed_width_float_to_int64_wrapping_runs_with_zero_bailouts() {
    let entry = Name::new("Test", "f_to_i64");
    for lit in [
        Lit::Float(0.5),
        Lit::Float(-0.0),
        Lit::Float(-1.9),
        Lit::Float(f64::NAN),
        Lit::Float(f64::from_bits(0xFFFF_0000_0000_1234)),
        Lit::Float(f64::INFINITY),
        Lit::Float(f64::NEG_INFINITY),
        Lit::Float(18_446_744_073_709_551_616.0),
        Lit::Float(-1.5e19),
        Lit::Float(1.0e30),
        Lit::Float(1.0e300),
        Lit::Float32(-1.9),
        Lit::Float32(f32::NAN),
        Lit::Float32(f32::INFINITY),
        Lit::Float32(1.0e30),
    ] {
        let raw = Function {
            params: vec![],
            body: Block {
                instructions: vec![
                    Instruction::Let {
                        binding: 0,
                        value: Operation::Literal(lit.clone()),
                    },
                    Instruction::Let {
                        binding: 1,
                        value: Operation::Intrinsic {
                            kind: Intrinsic::FixedWidth(FixedWidthIntrinsic::ToInt64),
                            args: vec![0],
                        },
                    },
                ],
                exit: Exit::Return(1),
            },
        };
        let program = Program {
            functions: BTreeMap::from([(0, perceus::insert(&raw).expect("perceus"))]),
            globals: vec![Global {
                name: entry.clone(),
                initializer: 0,
            }],
            op_spans: BTreeMap::new(),
            ..Default::default()
        };
        assert_diff_rendered(&program, &entry, &[Vec::new], true);
    }
}

#[test]
fn int64_checked_and_unsafe_div_zero_defect_match_reference() {
    let entry = Name::new("Regions.Int64", "int64_checked_and_unsafe");
    let program = lower_source(INT64_REPRO_SRC, slice::from_ref(&entry));
    assert_diff_rendered(
        &program,
        &entry,
        &[
            || vec![Value::Int(-1)],
            || vec![Value::Int(0)],
            || vec![Value::Int(2)],
        ],
        true,
    );
    // Unsafe div by zero raises IntDivisionByZero cleanly across Reference, Engine, and Native.
    let prepared = native::prepare(&program, &entry).expect("prepare checked_and_unsafe");
    let assert_div_zero = |heap: &mut Heap, outcome: ProgramOutcome| {
        let ProgramOutcome::Failed(cause) = outcome else {
            panic!("expected Failed defect, got {outcome:?}");
        };
        let reasons: Vec<_> = heap.cause_reasons(&cause).expect("reasons").collect();
        let [Reason::Die(payload)] = reasons.as_slice() else {
            panic!("expected single Die reason");
        };
        assert_eq!(
            heap.defect(payload).expect("defect").code(),
            &DefectCode::IntDivisionByZero { remainder: false }
        );
        heap.drop_cause(cause).expect("drop cause");
    };
    let mut h0 = Heap::new();
    let r0 = reference::execute_program_outcome(
        &mut h0,
        &program,
        &entry,
        vec![Value::Int(-999)],
        1_000_000,
    );
    assert_div_zero(&mut h0, r0.outcome);
    h0.finish().expect("reference zero leaks");

    let mut h1 = Heap::new();
    let r1 = engine::execute_program_outcome(
        &mut h1,
        &program,
        &entry,
        vec![Value::Int(-999)],
        1_000_000,
    )
    .expect("engine exec");
    assert_div_zero(&mut h1, r1.outcome);
    h1.finish().expect("engine zero leaks");

    let mut h2 = Heap::new();
    let r2 = native::execute_prepared_with_region_hook(
        &mut h2,
        &prepared,
        vec![Value::Int(-999)],
        1_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    assert_div_zero(&mut h2, r2.report.outcome);
    h2.finish().expect("native zero leaks");
}
