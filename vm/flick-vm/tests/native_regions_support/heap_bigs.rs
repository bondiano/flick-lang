//! Regions over the heap compute with `BigInt`.

use std::slice;

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::{Heap, HostMode, ProgramOutcome, Value};

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Bigs exposing (computed, ordered, matched, kept, shown, dropped, parsed, worked, written, texted, huge)

import Std.Base exposing (into)
import BigInt
import Host
import Int64
import List
import String
import UInt64

type Entry = Entry BigInt Int

products : Int -> BigInt -> List BigInt -> List BigInt
let rec products n x acc =
  if n < (-2) then acc
  else
    let by = into n
    let next = x * (-12n) + by
    products (n - 1) next (acc ++ [next, x - by, x / by, x % by, x / (-7n), x % 7n, -by, 3n ** (by + 2n)])

compared : Int -> BigInt -> Int
let rec compared n x =
  if n <= 0 then 0
  else
    let first = if x < 0n then 1 else if x >= 0x10n then 2 else 3
    let second = if x > 99999999999999999999n then 10 else if x <= -5n then 20 else 30
    let third = match compare x (into n) with
      | LT -> 100
      | EQ -> 200
      | GT -> 300
    let fourth = if x == into n then 1000 else if x != 7n then 2000 else 3000
    first + second + third + fourth + compared (n - 1) (4n - x * 3n)

named : Int -> BigInt -> Int
let rec named n x =
  if n <= 0 then 0
  else
    let first = match x with
      | 0n -> 1
      | -1n | 0x3n -> 2
      | _ -> 3
    let second = match Entry x n with
      | Entry 2n _ -> 10
      | Entry y 1 -> if y == x then 20 else 30
      | _ -> 40
    first + second + named (n - 1) (x - 1n)

entries : Int -> Entry -> List Entry -> (Entry, List Entry)
let rec entries n entry acc =
  if n <= 0 then (entry, acc)
  else match entry with
    | Entry x at -> entries (n - 1) (Entry (x + 1n) at) ([entry, Entry x (at + 1)] ++ acc)

texts : Int -> BigInt -> String -> String
let rec texts n x acc =
  if n <= 0 then acc
  else
    let wide = Int64.to_bigint (Int64.from_int n * (-3000000019i64))
    let unsigned = UInt64.to_bigint (UInt64.wrapping_from_int (n - 3))
    texts (n - 1) (x * wide) (acc ++ show x ++ " " ++ BigInt.to_string unsigned ++ ";")

lost : Int -> BigInt -> Int
let rec lost n x =
  if n <= 0 then 0
  else
    let unused = [x * x, x + 1n]
    List.length unused + lost (n - 1) (x + 2n)

power : Int -> BigInt
let power n = (into n + 10n) ** 4000n % 1000000007n

computed : Int ->{IO} List BigInt
let computed n =
  Host.raw_stdout_line "run"
  products n 123456789012345678901234567890n []

ordered : Int ->{IO} Int
let ordered n =
  Host.raw_stdout_line "run"
  compared n (into n)

matched : Int ->{IO} Int
let matched n =
  Host.raw_stdout_line "run"
  named n 3n

kept : Int ->{IO} (Entry, List Entry)
let kept n =
  let entry = Entry (into n) 7
  Host.raw_stdout_line "run"
  entries n entry [entry]

shown : Int ->{IO} String
let shown n =
  Host.raw_stdout_line "run"
  texts n 5n ""

dropped : Int ->{IO} Int
let dropped n =
  Host.raw_stdout_line "run"
  lost (n * 200) 99999999999n

parsed : Int ->{IO} List (Option BigInt)
let parsed n =
  let text = show n
  Host.raw_stdout_line "run"
  [BigInt.parse ("-9007199254740993" ++ text), BigInt.parse text, BigInt.parse "+x"]

masks : Int -> List BigInt -> List BigInt
let rec masks n acc =
  if n <= 0 then acc
  else masks (n - 1) (acc ++ [if n % 2 == 0 then 0xffn else -0b101n])

mixed : Int -> BigInt -> BigInt -> BigInt
let rec mixed n x by =
  if n <= 0 then x
  else mixed (n - 1) ((x * by) % 99999999999999999999999999999999999999999999999999999989n) by

worked : Int ->{IO} BigInt
let worked n =
  Host.raw_stdout_line "run"
  mixed n 3n 77777777777777777777777777777777777777777777777777777n

written : Int ->{IO} List BigInt
let written n =
  Host.raw_stdout_line "run"
  masks n [0o17n]

lengths : Int -> BigInt -> Int -> Int
let rec lengths n x acc =
  if n <= 0 then acc
  else lengths (n - 1) x (acc + String.length (BigInt.to_string x))

texted : Int ->{IO} Int
let texted n =
  let x = 7n ** 400n
  Host.raw_stdout_line "run"
  lengths n x 0

huge : Int ->{IO} BigInt
let huge n =
  Host.raw_stdout_line "run"
  power n
"#;

const MODULE: &str = "Regions.Bigs";

#[test]
fn big_integers_are_computed_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let functions = [
        "computed", "ordered", "matched", "kept", "shown", "dropped", "parsed", "written",
    ];
    let program = lower_source(SRC, &functions.map(|function| Name::new(MODULE, function)));
    for function in functions {
        for n in [6, 1, 0] {
            let counters = run_program(&program, MODULE, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}

// the interpreter counts the work of it
#[test]
fn long_work_goes_back_to_the_interpreter() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = lower_source(SRC, &[Name::new(MODULE, "huge")]);
    let counters = run_program(&program, MODULE, &mut Heap::new(), "huge", 3);
    assert!(counters.region_bailouts > 0, "{counters:?}");
}

/// Runs `function` with this much fuel and tells how it ended.
fn ends(function: &str, fuel: u64, hook: RegionBailoutHook) -> (bool, u64) {
    let entry = Name::new(MODULE, function);
    let program = lower_source(SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let args = vec![Value::Int(300)];
    let mode = HostMode::Deterministic;
    let mut heap = Heap::new();
    let run =
        native::execute_prepared_with_region_hook(&mut heap, &prepared, args, fuel, mode, hook);
    let returned = matches!(run.report.outcome, ProgramOutcome::Returned(_));
    (returned, run.counters.region_completed)
}

#[test]
fn the_work_of_big_integers_takes_fuel() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let interpreted = RegionBailoutHook::ForceBeforeCall(RegionBailoutKind::Guard);
    for function in ["worked", "texted"] {
        let mut fuel = 1000;
        while !ends(function, fuel, interpreted).0 {
            fuel *= 2;
        }
        assert!(fuel > 100_000, "{function} {fuel}");
        let native = RegionBailoutHook::None;
        assert_eq!(ends(function, fuel, native), (true, 1), "{function}");
        assert!(!ends(function, fuel / 4, native).0, "{function}");
    }
}
