//! Regions make lists with generators: comprehensions and `List.map`.

use std::sync::OnceLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::Heap;

use super::heap_objects::{Case, is_in_place, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Generators";

const SRC: &str = r#"
module Regions.Generators exposing (mapped, picked, crossed, nested, matched, wide, caught, first_bad, counted, empty_ones, long, spread)

import Fail
import Int
import Int64
import List

type error Bad = Bad (List Int)

type alias Row = { name : String; n : Int }

row : Int -> Row
let row n = { name = "row" ++ Int.to_string n; n = n }

mapped : Int -> List Row
let mapped n =
  let rows = List.map row (List.range 0 n)
  List.map (fun r -> { ...r; n = r.n * n }) rows ++ rows

picked : Int -> List (Int, String)
let picked n =
  [for { x <- List.range 0 (n * 3); if x % 3 == 1; let y = x * n } yield (y, Int.to_string x)]

crossed : Int -> List (Row, Row)
let crossed n =
  let rows = List.map row (List.range 0 n)
  [for { a <- rows; b <- rows; if a.n < b.n } yield (b, a)]

// a list is made while another one is
nested : Int -> List (List (List Int))
let nested n =
  [for { a <- List.range 0 n } yield [for { b <- List.range 0 a } yield List.map (a * b +) (List.range 0 b)]]

// the pattern does not fit every item
matched : Int -> List Int
let matched n =
  let halves = List.map (fun x -> if x % 2 == 0 then Some (x / 2) else None) (List.range 0 (n * 2))
  [for { Some half <- halves } yield half + n]

wide : Int -> List Int64
let wide n =
  [for { x <- List.range 0 n } yield Int64.from_int x * 3000000000i64]

checked : Int -> List Int -> Int ->{; Bad} Int
let checked limit seen x =
  if x >= limit then Fail.fail (Bad (seen ++ [x])) else x * 2

// an error drops the lists that are not finished
caught : Int -> List (List Int)
let caught n =
  List.map
    (fun limit ->
      try List.map (checked limit [limit, n]) (List.range 0 n) with
      | Bad items -> items)
    (List.range 0 (n + 2))

first_bad : Int -> List (List Int)
let first_bad n =
  try List.map (fun a -> List.map (checked (n - 2) [a]) (List.range 0 a)) (List.range 0 n) with
  | Bad items -> [items]

counted : Int -> Int
let counted n =
  let mut total = 0
  let squares = [for { x <- List.range 0 n } yield x * x]
  for x <- squares do
    total += List.length (List.map (x +) squares) + x
  total + List.length squares

empty_ones : Int -> (List Int, List String, List (List Int))
let empty_ones n = (
  [for { x <- List.range 0 n; if x < 0 } yield x],
  List.map Int.to_string [],
  List.map (fun _ -> []) (List.range 0 n),
)

long : Int -> Int
let long n =
  let items = [for { x <- List.range 0 70000 } yield x + n]
  List.length items + List.fold_left (fun a x -> (a * 3 + x) % 1009) 0 items

spread : Int -> List Int
let rec spread n =
  if n <= 0 then [] else [for { x <- spread (n - 1) } yield x + n] ++ [n]
"#;

fn program() -> &'static Program {
    static PROGRAM: OnceLock<Program> = OnceLock::new();
    PROGRAM.get_or_init(|| {
        let entries: Vec<_> = (FUNCTIONS.into_iter().chain(["long"]))
            .map(|function| Name::new(MODULE, function))
            .collect();
        lower_source(SRC, &entries)
    })
}

const FUNCTIONS: [&str; 11] = [
    "mapped",
    "picked",
    "crossed",
    "nested",
    "matched",
    "wide",
    "caught",
    "first_bad",
    "counted",
    "empty_ones",
    "spread",
];

#[test]
fn regions_make_lists_with_generators() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in FUNCTIONS {
        for n in [6, 3, 1, 0] {
            let counters = run_program(program(), MODULE, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}

#[test]
fn a_generator_goes_on_with_the_items_it_has() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in ["mapped", "crossed", "nested", "caught", "first_bad"] {
        let case = Case::new(program(), MODULE, function, 5);
        let mut left = 0;
        for fuel in 1..=120 {
            let counters = case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
            left += counters.region_bailouts_of(RegionBailoutKind::Left);
        }
        assert!(left > 0, "{function}");
    }
}

#[test]
fn a_long_list_is_made_in_one_call_or_more() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let case = Case::new(program(), MODULE, "long", 2);
    let whole = case.run(&mut Heap::new(), RegionBailoutHook::None);
    assert!(is_in_place(&whole), "{whole:?}");
    let parts = case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(100_000));
    assert!(parts.region_bailouts_of(RegionBailoutKind::Left) > 0);
}
