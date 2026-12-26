//! Regression tests for native pure regions:
//! - Lazy `GL_CACHE_BASE` globals across loop compaction (`probe_while`);
//! - Nested loop/callee lazy global compaction, untaken diverging globals,
//!   and compaction `ArenaLimit` replay with live lazy globals;
//! - `Neg(Num::Float)` output `TAG_MASK` canonicalization for exotic NaN payloads.

use std::slice;

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::Value;

use super::native_regions_support::{
    assert_diff_rendered, lower_source, run_engine_rendered, run_native_prepared_rendered,
    run_reference_rendered,
};

const PROBE_WHILE_SRC: &str = r"
module Regions.ProbeWhile exposing (probe_while)

spin1 : Int -> Int
let rec spin1 n =
  if n <= 0 then 100 else 1 + spin1 (n - 1)

g_while : { x : Int; y : Int }
let g_while =
  let v = spin1 3000
  { x = v; y = v + 1 }

probe_while : Int -> Int -> Int
let probe_while n seed =
  let mut i = 0
  let mut acc = 0
  while i < n do
    if i == 0 then
      let g = g_while
      acc = acc + g.x
    else if i == 1 then
      let ow = { x = 999 + seed; y = 888 + i }
      acc = acc + ow.x + ow.y
    else
      let g2 = g_while
      acc = acc + g2.x
    i = i + 1
  acc
";

#[test]
fn loop_lazy_global_matching_layout_overwrite_matches_reference() {
    let entry = Name::new("Regions.ProbeWhile", "probe_while");
    let program = lower_source(PROBE_WHILE_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare probe_while");
    let args = || vec![Value::Int(5), Value::Int(0)];
    let (t0, _) = run_reference_rendered(&program, &entry, args(), 500_000);
    let (t1, _) = run_engine_rendered(&program, &entry, args(), 500_000);
    let (t2, _, counters) =
        run_native_prepared_rendered(&prepared, args(), 500_000, RegionBailoutHook::None);
    assert_eq!(t0, "14288");
    assert_eq!(t1, t0);
    assert_eq!(t2, t0);
    if native::is_native_regions_enabled() {
        assert!(
            counters.region_calls >= 1,
            "expected region_calls >= 1, got {counters:?}"
        );
        assert_eq!(
            counters.region_bailouts, 0,
            "expected 0 bailouts on probe_while, got {counters:?}"
        );
    }
}

const NESTED_AND_LAZY_GLOBALS_SRC: &str = r#"
module Regions.LazyGlobals exposing (
  nested_callee_loop,
  choose_safe,
  arena_limit_with_lazy_global,
)

import Int

type Chain = Nil | Cons (String, Int) Chain

g_nested : { x : Int; y : Int }
let g_nested =
  let a = 1200 + 34
  { x = a; y = a + 10 }

inner_read : Int -> Int
let inner_read steps =
  let mut j = 0
  let mut sum = 0
  while j < steps do
    let r = g_nested
    sum = sum + r.x
    j = j + 1
  sum

nested_callee_loop : Int -> Int
let nested_callee_loop n =
  let mut i = 0
  let mut acc = 0
  while i < n do
    if i == 0 then
      acc = acc + inner_read 2
    else if i == 1 then
      let ow = { x = 777; y = 666 }
      acc = acc + ow.x + ow.y
    else
      let g = g_nested
      acc = acc + g.y
    i = i + 1
  acc

bad_global : Int
let bad_global = Int.unsafe_div 1 0

choose_safe : Bool -> Int
let choose_safe cond =
  if cond then 42 else bad_global

g_pad : String
let g_pad =
  let p0 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
  let p1 = p0 ++ p0 ++ p0 ++ p0
  let p2 = p1 ++ p1 ++ p1 ++ p1
  let p3 = p2 ++ p2 ++ p2 ++ p2
  let p4 = p3 ++ p3 ++ p3 ++ p3
  let p5 = p4 ++ p4 ++ p4 ++ p4
  p5 ++ p5 ++ p5 ++ p5

arena_limit_with_lazy_global : Int -> Int
let arena_limit_with_lazy_global count =
  let mut i = 0
  let mut live = Nil
  while i < count do
    let chunk = (g_pad ++ show i, i)
    live = Cons chunk live
    i = i + 1
  match live with
  | Nil -> 0
  | Cons (_, h) _ -> h + count
"#;

#[test]
fn nested_loop_callee_lazy_global_unused_diverging_and_arena_limit() {
    let e_nested = Name::new("Regions.LazyGlobals", "nested_callee_loop");
    let e_safe = Name::new("Regions.LazyGlobals", "choose_safe");
    let e_limit = Name::new("Regions.LazyGlobals", "arena_limit_with_lazy_global");
    let program = lower_source(
        NESTED_AND_LAZY_GLOBALS_SRC,
        &[e_nested.clone(), e_safe.clone(), e_limit.clone()],
    );

    assert_diff_rendered(&program, &e_nested, &[|| vec![Value::Int(5)]], true);
    assert_diff_rendered(&program, &e_safe, &[|| vec![Value::Bool(true)]], true);

    let prep_limit =
        native::prepare(&program, &e_limit).expect("prepare arena_limit_with_lazy_global");
    let (t0, _) = run_reference_rendered(&program, &e_limit, vec![Value::Int(350)], 50_000_000);
    let (t2, _, counters) = run_native_prepared_rendered(
        &prep_limit,
        vec![Value::Int(350)],
        50_000_000,
        RegionBailoutHook::OnlyArena,
    );
    assert_eq!(t2, t0);
    if native::is_native_regions_enabled() {
        assert!(
            counters.region_bailouts_of(RegionBailoutKind::ArenaLimit) >= 1,
            "expected ArenaLimit bailout with live lazy global, got {counters:?}"
        );
    }
}

const NEG_NAN_SRC: &str = r"
module Regions.NegNaN exposing (neg_float, neg_float_is_nan)

import Float

neg_float : Float -> Float
let neg_float x =
  let a = -x
  let b = a
  b

neg_float_is_nan : Float -> Bool
let neg_float_is_nan x =
  let a = -x
  Float.is_nan a
";

#[test]
fn float_neg_exotic_nan_tag_mask_collision_matches_reference() {
    let e_neg = Name::new("Regions.NegNaN", "neg_float");
    let e_is_nan = Name::new("Regions.NegNaN", "neg_float_is_nan");
    let program = lower_source(NEG_NAN_SRC, &[e_neg.clone(), e_is_nan.clone()]);
    let inputs = [
        || vec![Value::Float(f64::from_bits(0x7FFC_0000_0000_0001))],
        || vec![Value::Float(f64::from_bits(0x7FFF_0000_0000_0001))],
        || vec![Value::Float(f64::NAN)],
        || vec![Value::Float(0.0)],
    ];
    assert_diff_rendered(&program, &e_neg, &inputs, true);
    assert_diff_rendered(&program, &e_is_nan, &inputs, true);
}
