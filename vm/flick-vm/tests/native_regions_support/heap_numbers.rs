//! Regions over the heap compute on numbers of every size that is a word.

use flick_core::ir::memory::Name;
use flick_vm::engine::native;
use flick_vm::reference::Heap;

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Numbers exposing (floats, ints, bytes, halves, signs, powers)

import Float
import Host
import Int
import Int16
import Int8
import UInt8

// each function keeps a list, so an arena would need a copy of it

of_floats : List Float -> List Float -> List Float
let rec of_floats items acc =
  match items with
  | [] -> acc
  | [x, ...rest] ->
    let kinds = if Float.is_nan x || not (Float.is_finite x) || Float.is_integer x then 1.0 else 0.0
    of_floats rest
      (acc
        ++ [Float.floor x, Float.ceil x, Float.trunc x, Float.round x, Float.abs x, -x, kinds]
        ++ [Float.sqrt x, Float.log x, Float.min x 1.5, Float.max x 1.5, x ** 2.0, x % 3.0])

of_ints : List Int -> List Int -> List Int
let rec of_ints items acc =
  match items with
  | [] -> acc
  | [n, ...rest] ->
    of_ints rest
      (acc
        ++ [Int.abs n, Int.bit_and n 6, Int.bit_or n 6, Int.bit_xor n 6, Int.bit_not n]
        ++ [Int.shift_left n 33, Int.shift_right n 3, Int.shift_right_unsigned n 35, n ** 3, -n])

of_bytes : List Int -> List UInt8 -> List UInt8
let rec of_bytes items acc =
  match items with
  | [] -> acc
  | [n, ...rest] ->
    let a = UInt8.wrapping_from_int n
    let b = UInt8.wrapping_from_int (n * 7 + 1)
    let larger = if a < b then b else a
    let same = if a == b || larger != b then 1u8 else 0u8
    of_bytes rest (acc ++ [a + b, a - b, a * b, larger, same, UInt8.bit_xor a b])

of_halves : List Int -> List Int16 -> List Int16
let rec of_halves items acc =
  match items with
  | [] -> acc
  | [n, ...rest] ->
    let a = Int16.wrapping_from_int (n * 5000)
    of_halves rest (acc ++ [a + 30000i16, -a, if a >= 0i16 then a else 1i16])

// a number read from an object is the same word as a constant
of_signs : List Int8 -> List Int8 -> List Int8
let rec of_signs items acc =
  match items with
  | [] -> acc
  | [n, ...rest] ->
    let sign = if n == -1i8 then -1i8 else if n == Int8.min_value then -2i8 else if n != 5i8 then n else 0i8
    of_signs rest (acc ++ [sign, n - 5i8])

power : Int -> List Int -> Int
let rec power n items =
  match items with
  | [] -> n
  | [item, ...rest] -> power (n ** 2 % 1009 + item) rest

given : Int -> List Int
let given n = [n, -n, 0, n * 1000, -2147483648, 2147483647]

floats : Int ->{IO} List Float
let floats n =
  let items = [Int.to_float n / 4.0, -0.5, -0.0, 2.5, Float.nan, Float.infinity, -7.25]
  Host.raw_stdout_line "run"
  of_floats items []

ints : Int ->{IO} List Int
let ints n =
  Host.raw_stdout_line "run"
  of_ints (given n) []

bytes : Int ->{IO} List UInt8
let bytes n =
  Host.raw_stdout_line "run"
  of_bytes (given n) []

halves : Int ->{IO} List Int16
let halves n =
  Host.raw_stdout_line "run"
  of_halves (given n) []

signs : Int ->{IO} List Int8
let signs n =
  Host.raw_stdout_line "run"
  of_signs [Int8.wrapping_from_int n, -1i8, 5i8, -128i8, 127i8] []

powers : Int ->{IO} Int
let powers n =
  Host.raw_stdout_line "run"
  power n (given n)
"#;

#[test]
fn numbers_are_computed_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let module = "Regions.Numbers";
    let functions = ["floats", "ints", "bytes", "halves", "signs", "powers"];
    let program = lower_source(SRC, &functions.map(|function| Name::new(module, function)));
    for function in functions {
        for n in [-1, 3, -9] {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}
