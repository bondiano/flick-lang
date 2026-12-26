//! Regions over the heap compute with 64-bit integers.

use flick_core::ir::memory::Name;
use flick_vm::engine::native;
use flick_vm::reference::Heap;

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Wide exposing (powers, hashed, unsigned, bits, converted, ordered, matched, kept, shown, looped)

import Host
import Int
import Int8
import Int16
import Int32
import Int64
import List
import UInt16
import UInt32
import UInt64

type Entry = Entry Int64 UInt64

step : Int64 -> Int -> Int64
let step state n =
  let mixed = Int64.bit_xor state (Int64.shift_right_unsigned state 29)
  mixed * (-4658895280553007687i64) + Int64.from_int n

hash : Int -> Int64 -> Int64
let rec hash n state = if n <= 0 then state else hash (n - 1) (step state n)

mixed : Int -> UInt64 -> UInt64 -> List UInt64 -> List UInt64
let rec mixed n a b acc =
  if n <= 0 then acc
  else mixed (n - 1) (a * 6364136223846793005u64 + b) (b - a) (acc ++ [a / b, a % b, a / 0u64, b % 0u64])

folded : Int -> Int64 -> List Int64 -> List Int64
let rec folded n x acc =
  if n <= 0 then acc
  else
    let next = Int64.bit_or (Int64.shift_left x n) (Int64.bit_and (Int64.bit_not x) 255i64)
    folded (n - 1) next (acc ++ [next, -next, Int64.shift_right next 3, next / (-1i64), next % 7i64, next / 0i64])

type alias Sizes = { floats : (Float, Float32, Float, Float32); narrow : (Int, Int8, UInt16, UInt32); wide : (Int64, UInt64, Int64, Int64) }

sizes : Int -> List Sizes -> List Sizes
let rec sizes n acc =
  if n < (-2) then acc
  else
    let wide = Int64.from_int (n * 1000003) * 4294967311i64
    let unsigned = UInt64.wrapping_from_int n
    let narrow = (
      Int32.wrapping_from_int64 wide,
      Int8.wrapping_from_int64 wide,
      UInt16.wrapping_from_int64 wide,
      UInt32.wrapping_from_uint64 unsigned
    )
    let floats = (
      Int64.to_float wide,
      Int64.to_float32 wide,
      UInt64.to_float unsigned,
      UInt64.to_float32 unsigned
    )
    let small = Int8.wrapping_from_int64 wide
    let wides = (
      Int64.from_int8 small,
      UInt64.wrapping_from_int16 (Int16.wrapping_from_int64 wide),
      Int64.from_uint32 (UInt32.wrapping_from_int64 wide),
      Int64.wrapping_from_uint64 (unsigned * 4294967311u64)
    )
    sizes (n - 1) (acc ++ [{ narrow; floats; wide = wides }])

compared : Int -> Int64 -> UInt64 -> Int
let rec compared n a b =
  if n <= 0 then 0
  else
    let first = if a < 0i64 then 1 else if a >= 9i64 then 2 else 3
    let second = if b > 9223372036854775807u64 then 10 else if b <= 5u64 then 20 else 30
    let third = match compare a (Int64.from_int n) with
      | LT -> 100
      | EQ -> 200
      | GT -> 300
    first + second + third + compared (n - 1) (a - 5i64) (b - 4u64)

named : Int -> Int64 -> UInt64 -> Int
let rec named n a b =
  if n <= 0 then 0
  else
    let first = match a with
      | 0i64 -> 1
      | -1i64 | 3i64 -> 2
      | _ -> 3
    let second = match Entry a b with
      | Entry 2i64 _ -> 10
      | Entry _ 18446744073709551615u64 -> 20
      | Entry x y -> if x == Int64.from_int n && y != 0u64 then 30 else 40
    first + second + named (n - 1) (a - 1i64) (b - 1u64)

entries : Int -> Entry -> List Entry -> (Entry, List Entry)
let rec entries n entry acc =
  if n <= 0 then (entry, acc)
  else match entry with
    | Entry a b -> entries (n - 1) (Entry (a + 1i64) b) ([entry, Entry a (b + 1u64)] ++ acc)

texts : Int -> Int64 -> String -> String
let rec texts n x acc =
  if n <= 0 then acc
  else texts (n - 1) (x * (-10i64)) (acc ++ show x ++ " " ++ show (UInt64.wrapping_from_int n - 3u64) ++ ";")

total : Int -> Int64
let total n = mut {
  let mut sum = 0i64
  let mut at = 0
  while at < n * n do
    let step = Int64.from_int at * 3000000019i64
    if step % 5i64 != 0i64 then sum += step
    at += 1
  sum
}

raised : Int -> Int64 -> UInt64 -> List (Int64, UInt64) -> List (Int64, UInt64)
let rec raised n a b acc =
  if n < (-2) then acc
  else raised (n - 1) (a - 3i64) (b + 5u64) (acc ++ [(a ** Int64.from_int n, b ** UInt64.wrapping_from_int n)])

powers : Int ->{IO} List (Int64, UInt64)
let powers n =
  Host.raw_stdout_line "run"
  raised (n + 1) 7i64 4u64 []

hashed : Int ->{IO} (Int64, Int64)
let hashed n =
  Host.raw_stdout_line "run"
  (hash (n * 100) 1469598103934665603i64, hash 1 0i64)

unsigned : Int ->{IO} List UInt64
let unsigned n =
  Host.raw_stdout_line "run"
  mixed n 18446744073709551557u64 97u64 []

bits : Int ->{IO} List Int64
let bits n =
  Host.raw_stdout_line "run"
  folded n (-81985529216486896i64) []

converted : Int ->{IO} List Sizes
let converted n =
  Host.raw_stdout_line "run"
  sizes n []

ordered : Int ->{IO} Int
let ordered n =
  Host.raw_stdout_line "run"
  compared n 12i64 9223372036854775815u64

matched : Int ->{IO} Int
let matched n =
  Host.raw_stdout_line "run"
  named n 3i64 2u64

kept : Int ->{IO} (Entry, List Entry)
let kept n =
  let entry = Entry (Int64.from_int n) 7u64
  Host.raw_stdout_line "run"
  entries n entry [entry]

shown : Int ->{IO} String
let shown n =
  Host.raw_stdout_line "run"
  texts n 922337203685477580i64 ""

looped : Int ->{IO} Int64
let looped n =
  Host.raw_stdout_line "run"
  total n
"#;

const FUNCTIONS: [&str; 10] = [
    "powers",
    "hashed",
    "unsigned",
    "bits",
    "converted",
    "ordered",
    "matched",
    "kept",
    "shown",
    "looped",
];

#[test]
fn wide_integers_are_computed_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let module = "Regions.Wide";
    let program = lower_source(SRC, &FUNCTIONS.map(|function| Name::new(module, function)));
    for function in FUNCTIONS {
        for n in [6, 1, 0] {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}
