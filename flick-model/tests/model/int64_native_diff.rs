//! Four-way differential check of `Int64` boundary semantics across `flick-model`,
//! `flick-vm::reference`, interpreted `flick-vm::engine`, and native regions.

use flick_core::{build, ir::memory::Name, opt::perceus};
use flick_model::eval::Outcome;
use flick_model::run;
use flick_model::syntax::{Lit as ModelLit, Path as ModelPath, Term};
use flick_vm::engine;
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value, execute_program};
use flick_vm::session::render_value;

const INT64_MODEL_DIFF_SRC: &str = r#"module App.Int64Diff exposing (main, pure_boundaries)

import Int8
import Int16
import Int32
import Int64
import UInt8
import UInt16
import UInt32
import UInt64
import Std.Base exposing (into)

f32_to_f64 : Float32 -> Float
let f32_to_f64 = into

pure_boundaries : Unit -> (Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Bool, Bool, Bool, Bool, Bool, Bool, Int64, Int64, Int64, Int64, Float, Float)
let pure_boundaries () =
  let min_v = -9223372036854775808i64
  let max_v = 9223372036854775807i64
  let add_ov = max_v + 1i64
  let sub_ov = min_v - 1i64
  let mul_ov = 4294967296i64 * 4294967296i64
  let neg_min = -min_v
  let div_zero = 42i64 / 0i64
  let rem_zero = 42i64 % 0i64
  let div_min_neg1 = min_v / -1i64
  let rem_min_neg1 = min_v % -1i64
  let div_neg = -7i64 / 2i64
  let rem_neg = -7i64 % 2i64
  let div_by_neg = 7i64 / -2i64
  let rem_by_neg = 7i64 % -2i64
  let shl = Int64.shift_left (-7046029254386353131i64) 67
  let shr = Int64.shift_right (-7046029254386353131i64) 50
  let shru = Int64.shift_right_unsigned (-7046029254386353131i64) 50
  let band = Int64.bit_and min_v 0x0F0F_0F0F_0F0F_0F0Fi64
  let bnot = Int64.bit_not min_v
  let lt_b = min_v < max_v
  let le_b = min_v <= max_v
  let gt_b = max_v > min_v
  let ge_b = max_v >= min_v
  let eq_b = min_v == min_v + 0i64
  let ne_b = min_v != max_v
  let v = -1234567890123456789i64
  let r_i8 = Int64.from_int8 (Int8.wrapping_from_int64 v)
  let r_i16 = Int64.from_int16 (Int16.wrapping_from_int64 v)
  let r_u8 = Int64.from_uint8 (UInt8.wrapping_from_int64 v)
  let r_u32 = Int64.from_uint32 (UInt32.wrapping_from_int64 v)
  let f32 = f32_to_f64 (Int64.to_float32 v)
  let f64 = Int64.to_float max_v
  (
    add_ov, sub_ov, mul_ov, neg_min,
    div_zero, rem_zero, div_min_neg1, rem_min_neg1,
    div_neg, rem_neg, div_by_neg, rem_by_neg,
    shl, shr, shru, band, bnot,
    lt_b, le_b, gt_b, ge_b, eq_b, ne_b,
    r_i8, r_i16, r_u8, r_u32, f32, f64,
  )

main : Unit -> String
let main () =
  let (
    add_ov, sub_ov, mul_ov, neg_min,
    div_zero, rem_zero, div_min_neg1, rem_min_neg1,
    div_neg, rem_neg, div_by_neg, rem_by_neg,
    shl, shr, shru, band, bnot,
    lt_b, le_b, gt_b, ge_b, eq_b, ne_b,
    r_i8, r_i16, r_u8, r_u32, f32, f64,
  ) = pure_boundaries ()
  Int64.to_string add_ov ++ "|" ++ Int64.to_string sub_ov ++ "|"
    ++ Int64.to_string mul_ov ++ "|" ++ Int64.to_string neg_min ++ "|"
    ++ Int64.to_string div_zero ++ "|" ++ Int64.to_string rem_zero ++ "|"
    ++ Int64.to_string div_min_neg1 ++ "|" ++ Int64.to_string rem_min_neg1 ++ "|"
    ++ Int64.to_string div_neg ++ "|" ++ Int64.to_string rem_neg ++ "|"
    ++ Int64.to_string div_by_neg ++ "|" ++ Int64.to_string rem_by_neg ++ "|"
    ++ Int64.to_string shl ++ "|" ++ Int64.to_string shr ++ "|"
    ++ Int64.to_string shru ++ "|" ++ Int64.to_string band ++ "|"
    ++ Int64.to_string bnot ++ "|" ++ show lt_b ++ "|" ++ show le_b ++ "|"
    ++ show gt_b ++ "|" ++ show ge_b ++ "|" ++ show eq_b ++ "|" ++ show ne_b ++ "|"
    ++ Int64.to_string r_i8 ++ "|" ++ Int64.to_string r_i16 ++ "|"
    ++ Int64.to_string r_u8 ++ "|" ++ Int64.to_string r_u32 ++ "|"
    ++ show f32 ++ "|" ++ show f64
"#;

#[test]
fn int64_boundaries_agree_across_model_reference_engine_and_native_region() {
    let modules = run::compile_source(INT64_MODEL_DIFF_SRC).expect("compile int64 diff");
    let model_prog = run::program(&modules);
    let ran = run::run_main(
        &model_prog,
        &ModelPath::new("App.Int64Diff", "main"),
        10_000_000,
    );
    let Outcome::Value(Term::Lit(ModelLit::String(model_text))) = ran.outcome else {
        panic!(
            "expected String outcome from flick-model, got {:?}",
            ran.outcome
        );
    };
    let model_text = model_text.as_ref();

    let entry = Name::new("App.Int64Diff", "main");
    let ir: Vec<_> = modules.iter().map(|m| (*m.ir).clone()).collect();
    let program = perceus::lower(ir.iter().chain(build::builtin_modules()), &entry)
        .expect("lower int64 diff");

    let mut h_ref = Heap::new();
    let r_ref = execute_program(&mut h_ref, &program, &entry, vec![Value::Unit], 10_000_000)
        .expect("reference run");
    let ref_text = h_ref.string(&r_ref.value).expect("ref string").to_owned();
    h_ref.drop_value(r_ref.value).expect("drop ref");
    h_ref.finish().expect("ref zero leaks");
    assert_eq!(ref_text, model_text);

    let mut h_eng = Heap::new();
    let r_eng = engine::execute_program_outcome(
        &mut h_eng,
        &program,
        &entry,
        vec![Value::Unit],
        10_000_000,
    )
    .expect("engine exec");
    let ProgramOutcome::Returned(eng_val) = r_eng.outcome else {
        panic!("unexpected engine outcome: {:?}", r_eng.outcome);
    };
    let eng_text = h_eng.string(&eng_val).expect("engine string").to_owned();
    h_eng.drop_value(eng_val).expect("drop engine");
    h_eng.finish().expect("engine zero leaks");
    assert_eq!(eng_text, model_text);

    let pure_entry = Name::new("App.Int64Diff", "pure_boundaries");
    let pure_program = perceus::lower(ir.iter().chain(build::builtin_modules()), &pure_entry)
        .expect("lower pure_boundaries");
    let prepared = native::prepare(&pure_program, &pure_entry).expect("native prepare");
    let mut h_nat = Heap::new();
    let r_nat = native::execute_prepared_with_region_hook(
        &mut h_nat,
        &prepared,
        vec![Value::Unit],
        10_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let ProgramOutcome::Returned(nat_val) = r_nat.report.outcome else {
        panic!("unexpected native outcome: {:?}", r_nat.report.outcome);
    };
    let nat_dbg = render_value(&h_nat, &nat_val).expect("render native");
    h_nat.drop_value(nat_val).expect("drop native");
    h_nat.finish().expect("native zero leaks");

    let mut h_pure_ref = Heap::new();
    let r_pure_ref = execute_program(
        &mut h_pure_ref,
        &pure_program,
        &pure_entry,
        vec![Value::Unit],
        10_000_000,
    )
    .expect("pure reference");
    let ref_dbg = render_value(&h_pure_ref, &r_pure_ref.value).expect("render pure ref");
    h_pure_ref
        .drop_value(r_pure_ref.value)
        .expect("drop pure ref");
    h_pure_ref.finish().expect("pure ref zero leaks");
    assert_eq!(nat_dbg, ref_dbg);

    if native::is_native_regions_enabled() {
        assert!(
            r_nat.counters.region_calls >= 1,
            "expected pure_boundaries to run as a native region, got {:?}",
            r_nat.counters
        );
        assert_eq!(
            r_nat.counters.region_bailouts, 0,
            "expected 0 region bailouts on pure_boundaries, got {:?}",
            r_nat.counters
        );
    }
}

const BITOP_MODEL_DIFF_SRC: &str = r#"module App.BitopDiff exposing (main, pure_bitops)

import Int64
import List

pure_bitops : Unit -> (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64, Int64)
let pure_bitops () =
  let min_i = -2147483648
  let min_l = -9223372036854775808i64
  (
    Int.shift_left 5 0,
    Int.shift_right (-8) 0,
    Int.shift_right_unsigned (-8) 0,
    Int.shift_left 1 31,
    Int.shift_left 1 32,
    Int.shift_left 1 33,
    Int.shift_left 1 (-1),
    Int.shift_right min_i (-1),
    Int.shift_right_unsigned min_i 31,
    Int.shift_right_unsigned min_i (-1),
    Int.bit_not min_i,
    List.fold_left Int.bit_or 0 [1, 2, 4, 8],
    Int64.shift_left 5i64 0,
    Int64.shift_right (-8i64) 0,
    Int64.shift_right_unsigned (-8i64) 0,
    Int64.shift_left 1i64 63,
    Int64.shift_left 1i64 64,
    Int64.shift_left 1i64 65,
    Int64.shift_left 1i64 (-1),
    Int64.shift_right min_l (-1),
    Int64.bit_xor (-1i64) 0x5555_5555_5555_5555i64,
    List.fold_left Int64.bit_or 0i64 [1i64, 2i64, 4i64, 8i64],
  )

main : Unit -> String
let main () =
  let (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9) = pure_bitops ()
  show a0 ++ "|" ++ show a1 ++ "|" ++ show a2 ++ "|" ++ show a3 ++ "|" ++ show a4 ++ "|"
    ++ show a5 ++ "|" ++ show a6 ++ "|" ++ show a7 ++ "|" ++ show a8 ++ "|" ++ show a9 ++ "|"
    ++ show a10 ++ "|" ++ show a11 ++ "|" ++ Int64.to_string b0 ++ "|" ++ Int64.to_string b1 ++ "|"
    ++ Int64.to_string b2 ++ "|" ++ Int64.to_string b3 ++ "|" ++ Int64.to_string b4 ++ "|"
    ++ Int64.to_string b5 ++ "|" ++ Int64.to_string b6 ++ "|" ++ Int64.to_string b7 ++ "|"
    ++ Int64.to_string b8 ++ "|" ++ Int64.to_string b9
"#;

#[test]
fn int_and_int64_bitops_agree_across_model_reference_engine_and_native_region() {
    let modules = run::compile_source(BITOP_MODEL_DIFF_SRC).expect("compile bitop diff");
    let model_prog = run::program(&modules);
    let ran = run::run_main(
        &model_prog,
        &ModelPath::new("App.BitopDiff", "main"),
        10_000_000,
    );
    let Outcome::Value(Term::Lit(ModelLit::String(model_text))) = ran.outcome else {
        panic!(
            "expected String outcome from flick-model, got {:?}",
            ran.outcome
        );
    };
    let model_text = model_text.as_ref();

    let entry = Name::new("App.BitopDiff", "main");
    let ir: Vec<_> = modules.iter().map(|m| (*m.ir).clone()).collect();
    let program = perceus::lower(ir.iter().chain(build::builtin_modules()), &entry)
        .expect("lower bitop diff");

    let mut h_ref = Heap::new();
    let r_ref = execute_program(&mut h_ref, &program, &entry, vec![Value::Unit], 10_000_000)
        .expect("reference run");
    let ref_text = h_ref.string(&r_ref.value).expect("ref string").to_owned();
    h_ref.drop_value(r_ref.value).expect("drop ref");
    h_ref.finish().expect("ref zero leaks");
    assert_eq!(ref_text, model_text);

    let mut h_eng = Heap::new();
    let r_eng = engine::execute_program_outcome(
        &mut h_eng,
        &program,
        &entry,
        vec![Value::Unit],
        10_000_000,
    )
    .expect("engine exec");
    let ProgramOutcome::Returned(eng_val) = r_eng.outcome else {
        panic!("unexpected engine outcome: {:?}", r_eng.outcome);
    };
    let eng_text = h_eng.string(&eng_val).expect("engine string").to_owned();
    h_eng.drop_value(eng_val).expect("drop engine");
    h_eng.finish().expect("engine zero leaks");
    assert_eq!(eng_text, model_text);

    let pure_entry = Name::new("App.BitopDiff", "pure_bitops");
    let pure_program = perceus::lower(ir.iter().chain(build::builtin_modules()), &pure_entry)
        .expect("lower pure_bitops");
    let prepared = native::prepare(&pure_program, &pure_entry).expect("native prepare");
    let mut h_nat = Heap::new();
    let r_nat = native::execute_prepared_with_region_hook(
        &mut h_nat,
        &prepared,
        vec![Value::Unit],
        10_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    let ProgramOutcome::Returned(nat_val) = r_nat.report.outcome else {
        panic!("unexpected native outcome: {:?}", r_nat.report.outcome);
    };
    let nat_dbg = render_value(&h_nat, &nat_val).expect("render native");
    h_nat.drop_value(nat_val).expect("drop native");
    h_nat.finish().expect("native zero leaks");

    let mut h_pure_ref = Heap::new();
    let r_pure_ref = execute_program(
        &mut h_pure_ref,
        &pure_program,
        &pure_entry,
        vec![Value::Unit],
        10_000_000,
    )
    .expect("pure reference");
    let ref_dbg = render_value(&h_pure_ref, &r_pure_ref.value).expect("render pure ref");
    h_pure_ref
        .drop_value(r_pure_ref.value)
        .expect("drop pure ref");
    h_pure_ref.finish().expect("pure ref zero leaks");
    assert_eq!(nat_dbg, ref_dbg);

    if native::is_native_regions_enabled() {
        assert!(
            r_nat.counters.region_calls >= 1,
            "expected pure_bitops to run as a native region, got {:?}",
            r_nat.counters
        );
        assert_eq!(
            r_nat.counters.region_bailouts, 0,
            "expected 0 region bailouts on pure_bitops, got {:?}",
            r_nat.counters
        );
    }
}
