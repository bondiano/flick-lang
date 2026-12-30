//! What native code does not do for each item of a list: make a literal, box an item to
//! compare it, or keep room for more items than there are.

use std::sync::LazyLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::Heap;

use super::heap_known_closures::count_versions;
use super::heap_objects::{Case, is_in_place};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Costs";

const SRC: &str = r#"
module Regions.Costs exposing (
  named,
  counted,
  joined,
  chosen,
  set,
  summed,
  taken,
  stopped,
  sorted,
  sorted_by_more,
  sorted_parts,
  same,
  by_total,
  by_whole,
)

import Fail
import Host
import Int
import List
import String

type error Odd = Odd String

type alias Row = { id : Int; name : String; total : Int }

type Color = Red | Green | Blue

type Shape = Dot | Line Int | Box Color String

row : Int -> Row
let row id = { id; name = "row" ++ Int.to_string (id % 3); total = id * 7 % 5 }

rows : Int -> List Row
let rows n = List.map row (List.range 0 n)

// all items have the one string
named : Int -> List String
let named n = List.map (fun _ -> "name") (List.range 0 n)

counted : Int -> List BigInt
let counted n = List.map (fun _ -> 123456789012345678901234567890n) (List.range 0 n)

// what comes after a literal does not become a part of it
joined : Int -> (List String, List String, String, String)
let joined n =
  let first = List.map (fun x -> "one" ++ Int.to_string x) (List.range 0 n)
  let second = List.map (fun x -> if x % 2 == 0 then "one" else "two") (List.range 0 n)
  let rec repeat at text = if at <= 0 then text else repeat (at - 1) (text ++ "one")
  (first, second, repeat n "one", repeat n "")

// the same text as a number and as a string
chosen : Int -> List (String, BigInt)
let chosen n = List.map (fun x -> if x % 2 == 0 then ("7", 7n) else ("", 70n)) (List.range 0 n)

set : Int -> (List Row, List Row, List Row)
let set n =
  let first = rows n
  let rec change at items =
    if at <= 0 then
      items
    else
      change (at - 1) (List.set (at * 3 % n) { id = at; name = "set"; total = 0 } items)
  (change (n * 2) first, first, List.set n (row 0) (List.set (0 - 1) (row 1) (rows n)))

// the pairs stay as they are, and the sums go to a list of their own
summed : Int ->{IO} (Int, Int)
let summed n =
  let pairs = List.map (_, n) (List.range 0 n)
  let sums = List.map (fun (a, b) -> a + b) pairs
  Host.raw_stdout_line "made"
  (List.length pairs, List.fold_left (fun a b -> (a * 3 + b) % 1009) 0 sums)

names : Int -> List String
let names n =
  let rec go at acc = if at >= n then acc else go (at + 1) (acc ++ ["name" ++ Int.to_string at])
  go 0 []

// the first result says that the others go to another list, and its item is gone by then
taken : Int -> (List Row, List (Bool, Int), List (Int, String), List String)
let taken n = (
  List.map (fun name -> { id = 1; name = name ++ "!"; total = n }) (names n),
  List.map (fun name -> (String.contains "1" name, n)) (names n),
  List.map_indexed (fun at name -> (at, "new " ++ name)) (names n),
  names n,
)

stopped : Int -> (List (Int, String), List String)
let stopped n =
  let pair name =
    if String.contains "2" name then Fail.fail (Odd name) else (String.length name, name ++ "!")
  let pairs =
    try List.map pair (names n) with
    | Odd found -> [(0, found)]
  (pairs, names n)

// equal items keep their order, and `first` keeps its own
sorted : Int -> (List Row, List Row, List Row)
let sorted n =
  let first = rows n
  (
    List.sort_by (fun a b -> compare a.total b.total) first,
    first,
    List.sort_by (fun a b -> compare b.total a.total) (rows n),
  )

sorted_by_more : Int -> (List Row, List Row, List (Int, String))
let sorted_by_more n =
  let weight r = r.total * n % 4
  (
    List.sort_by (fun a b -> compare (weight a) (weight b)) (rows n),
    List.sort_by
      (fun a b -> if a.name == b.name then compare b.id a.id else compare a.name b.name)
      (rows n),
    List.sort_by (fun (a, _) (b, _) -> compare b a) (List.map (fun r -> (r.id, r.name)) (rows n)),
  )

sorted_parts : Int -> (List Row, List Row, List (List Row))
let sorted_parts n =
  let by_total = List.sort_by (fun a b -> compare a.total b.total)
  let items = rows (n + 2)
  (
    by_total (List.drop 1 items),
    by_total (List.take n items),
    List.map (fun at -> by_total (List.drop at items)) (List.range 0 n),
  )

color : Int -> Color
let color n = if n % 3 == 0 then Red else if n % 3 == 1 then Green else Blue

shape : Int -> Shape
let shape n = if n % 3 == 0 then Dot else if n % 3 == 1 then Line n else Box (color (n / 2)) "box"

same : Int -> (List Bool, List Bool, List Bool, Int)
let same n = (
  List.map (fun x -> color x == Green) (List.range 0 n),
  List.map (fun x -> color x != color (x * 2)) (List.range 0 n),
  List.map (fun x -> shape x == shape (x * 4)) (List.range 0 n),
  List.length (List.filter (== Red) (List.map color (List.range 0 n))),
)

by_total : Int -> List Row
let by_total n = List.sort_by (fun a b -> if a.id == b.id then EQ else compare a.total b.total) (rows n)

by_whole : Int -> List Row
let by_whole n = List.sort_by (fun a b -> if a == b then EQ else compare a.total b.total) (rows n)
"#;

const FUNCTIONS: [&str; 14] = [
    "named",
    "counted",
    "joined",
    "chosen",
    "set",
    "summed",
    "taken",
    "stopped",
    "sorted",
    "sorted_by_more",
    "sorted_parts",
    "same",
    "by_total",
    "by_whole",
];

static PROGRAM: LazyLock<Program> = LazyLock::new(|| {
    let entries: Vec<_> = FUNCTIONS
        .into_iter()
        .map(|function| Name::new(MODULE, function))
        .collect();
    lower_source(SRC, &entries)
});

#[test]
fn cheaper_lists_give_what_the_reference_gives() {
    let interpreted = RegionBailoutHook::ForceBeforeCall(RegionBailoutKind::Guard);
    for function in FUNCTIONS {
        for n in [1, 2, 3, 7, 40] {
            let case = Case::new(&PROGRAM, MODULE, function, n);
            case.run(&mut Heap::new(), interpreted);
            if native::is_native_regions_enabled() {
                let counters = case.run(&mut Heap::new(), RegionBailoutHook::None);
                let is_printing = function == "summed";
                assert!(
                    is_printing || is_in_place(&counters),
                    "{function} {n}: {counters:?}"
                );
            }
        }
    }
}

// a call that starts again must not find the literals of the one before
#[test]
fn code_leaves_cheaper_lists_anywhere() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in FUNCTIONS {
        let case = Case::new(&PROGRAM, MODULE, function, 5);
        let mut heap = Heap::new();
        for fuel in 1..=80 {
            case.run(&mut heap, RegionBailoutHook::LimitFuel(fuel));
        }
    }
}

#[test]
fn a_call_makes_a_literal_twice_at_most() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in ["named", "counted"] {
        let mut heap = Heap::new();
        let case = Case::new(&PROGRAM, MODULE, function, 1000);
        case.run(&mut heap, RegionBailoutHook::None);
        let made = heap.stats().allocations;
        assert!(made < 10, "{function}: {made} objects");
    }
}

#[test]
fn a_mapped_list_has_room_for_its_own_items() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let mut heap = Heap::new();
    let case = Case::new(&PROGRAM, MODULE, "summed", 1600);
    case.run(&mut heap, RegionBailoutHook::None);
    // a list that doubles its room has 73772 of them
    let bytes = heap.peak_live_bytes();
    assert!(bytes < 60_000, "{bytes} bytes");
}

#[test]
fn constructors_are_compared_without_their_names() {
    let program = lower_source(SRC, &[Name::new(MODULE, "same")]);
    assert!(!format!("{program:?}").contains("\"_tag\""));
}

#[test]
fn a_comparer_reads_items_in_their_list() {
    if !native::is_native_regions_enabled() {
        return;
    }
    // that for both records, and that of the closure that already has the first
    let versions =
        ["by_total", "by_whole"].map(|function| count_versions(&PROGRAM, MODULE, function));
    assert_eq!(versions[0], versions[1] + 2);
}
