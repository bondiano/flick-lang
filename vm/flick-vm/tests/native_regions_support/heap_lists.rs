//! Regions over the heap join lists and apply closures to their items.

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::{Heap, HostMode, Value};

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Lists exposing (
  grown, prepended, shared, viewed, nested, mapped, kept, searched, folded, flattened, dropped, large, compared, extended
)

import Host
import List

type Tree = Leaf Int | Fork Tree Tree

type alias Point = { x : Int; y : Int }

// one item at a time, through every size of a block
grow : Int -> Int -> List Int -> List Int
let rec grow n step items =
  if n <= 0 then items else grow (n - 1) step (items ++ [n * step])

prepend : Int -> List Point -> List Point
let rec prepend n items =
  if n <= 0 then items else prepend (n - 1) ([{ x = n; y = 1 }] ++ items)

leaves : Tree -> List Int
let rec leaves tree =
  match tree with
  | Leaf value -> [value]
  | Fork left right -> leaves left ++ leaves right

tree : Int -> Tree
let rec tree n = if n <= 0 then Leaf n else Fork (tree (n - 1)) (Fork (Leaf n) (tree (n - 2)))

// both results have the list they grew from
twice : Int -> List Int -> (List Int, List Int, List Int)
let rec twice turns items =
  if turns > 0 then twice (turns - 1) (items ++ [turns])
  else (items ++ [1], items ++ items, items)

rest : Int -> List Int -> List Int -> List Int
let rec rest turns items acc =
  match items with
  | [first, ...others] ->
    if turns <= 0 then others ++ acc ++ others else rest (turns - 1) others (acc ++ others ++ [first])
  | [] -> acc ++ items

grown : Int ->{IO} (List Int, List Int, Int)
let grown n =
  Host.raw_stdout_line "run"
  let long = grow (n * 30_000) 1 []
  (grow (n * n * 10) n [], grow 3 1 [n], List.fold_left (fun acc item -> (acc * 3 + item) % 9973) (List.length long) long)

prepended : Int ->{IO} (List Point, List Point)
let prepended n =
  let last = [{ x = n; y = n }]
  Host.raw_stdout_line "run"
  (prepend (n * 7) last, prepend 1 [])

shared : Int ->{IO} ((List Int, List Int, List Int), (List Int, List Int, List Int))
let shared n =
  let items = [n, 2, 3]
  Host.raw_stdout_line "run"
  (twice n items, twice 20 items)

viewed : Int ->{IO} (List Int, List Int, List Int)
let viewed n =
  let items = [n, 2, 3, 4, 5]
  Host.raw_stdout_line "run"
  (rest n items [], rest 1 [n] items, rest 9 [n, 1] [])

nested : Int ->{IO} List Int
let nested n =
  Host.raw_stdout_line "run"
  leaves (tree (n * 2))

numbers : Int -> List Int -> List Int
let rec numbers n items = if n <= 0 then items else numbers (n - 1) (items ++ [n])

map_all : Int -> List Point -> List Point
let rec map_all turns items =
  if turns <= 0 then items
  else map_all (turns - 1) (List.map_indexed (fun index point -> { ...point; x = point.x + index * turns }) items)

keep : Int -> List Point -> List Point -> (List Point, List Point, List Point, List Int)
let rec keep turns items acc =
  if turns > 0 then keep (turns - 1) items (List.filter (fun point -> point.x % turns != 1) (acc ++ items))
  else
    let (low, high) = List.partition (_.x < 4) acc
    (acc, low, high, List.filter_map (fun point -> if point.y == 1 then Some point.x else None) items)

search : Int -> List Point -> List (Option Point, Option Int, Bool, Bool) -> List (Option Point, Option Int, Bool, Bool)
let rec search n points acc =
  if n < 0 then acc
  else
    let found = List.find (_.x == n) points
    let place = List.find_index (_.x == n) points
    let some = List.any (_.x == n) points
    let every = List.all (_.x != n) points
    search (n - 1) points (acc ++ [(found, place, some, every)])

folds : Int -> List Point -> (List Int, List Int, Int)
let rec folds turns items =
  if turns > 0 then folds (turns - 1) (items ++ [{ x = turns; y = turns }])
  else (
    List.fold_left (fun acc point -> acc ++ [point.x]) [] items,
    List.fold_right (fun point acc -> acc ++ [point.y]) [] items,
    List.fold_left (fun sum point -> sum * 3 + point.x) 0 items
  )

flat : Int -> List Point -> List Point
let rec flat turns items =
  if turns <= 0 then items
  else flat (turns - 1) (List.flat_map (fun point -> if point.x % 5 == 0 then [] else [point, { ...point; x = point.x + 1 }]) items)

drops : Int -> List Point -> List (List Point) -> List (List Point)
let rec drops n items acc =
  if n < -1 then acc else drops (n - 1) items (acc ++ [List.drop n items, List.drop 1 (List.drop n items)])

points : Int -> List Point
let points n = List.map (fun x -> { x = x; y = x % 2 }) (numbers n [])

mapped : Int ->{IO} (List Point, List Point, List Point)
let mapped n =
  let items = points (n * 9)
  Host.raw_stdout_line "run"
  (map_all n items, items, map_all n [])

kept : Int ->{IO} ((List Point, List Point, List Point, List Int), (List Point, List Point, List Point, List Int))
let kept n =
  let items = points (n * 4)
  Host.raw_stdout_line "run"
  (keep 3 items [], keep 1 [] [])

searched : Int ->{IO} (List (Option Point, Option Int, Bool, Bool), List (Option Point, Option Int, Bool, Bool))
let searched n =
  let items = points n
  Host.raw_stdout_line "run"
  (search (n + 2) items [], search 0 [] [])

folded : Int ->{IO} ((List Int, List Int, Int), (List Int, List Int, Int))
let folded n =
  let items = points n
  Host.raw_stdout_line "run"
  (folds n items, folds 0 [])

flattened : Int ->{IO} (List Point, List Point)
let flattened n =
  let items = points n
  Host.raw_stdout_line "run"
  (flat 3 items, flat 1 [])

dropped : Int ->{IO} (List (List Point), List (List Point))
let dropped n =
  let items = points n
  Host.raw_stdout_line "run"
  (drops (n + 2) items [], drops 1 [] [])

joined : Int -> List Point -> List Point
let rec joined turns items = if turns <= 0 then items else joined (turns - 1) (items ++ items)

// the first item of the one list is another than that of the other
sums : List Point -> List Point -> (Int, Bool, Bool, Int, List Point)
let sums items others =
  let sum = List.fold_left (fun acc point -> (acc * 3 + point.x) % 9973) 0 items
  let last = List.filter (_.x == 1) items
  (List.length items, items == others, List.drop 1 items == List.drop 1 others, sum, last)

// more items than the first word of an object can count
large : Int ->{IO} ((Int, Bool, Bool, Int, List Point), Int)
let large n =
  let short = points (n * 600)
  let mine = joined 6 short
  Host.raw_stdout_line "run"
  let sum = sums (joined 6 short) ([{ x = 0; y = 0 }] ++ List.drop 1 mine)
  (sum, List.length (joined 1 mine ++ mine))

same : Int -> List Int -> List Int -> Int -> Int
let rec same turns items others acc =
  if turns <= 0 then acc
  else same (turns - 1) items others (if items == others then acc + 1 else acc)

longer : Int -> List Int -> Int -> Int
let rec longer turns items acc =
  if turns <= 0 then acc else longer (turns - 1) items (acc + List.length (items ++ [turns]) % 7)

compared : Int ->{IO} Int
let compared n =
  Host.raw_stdout_line "run"
  same n (List.repeat 80_000 1) (List.repeat 80_000 1) 0

extended : Int ->{IO} Int
let extended n =
  Host.raw_stdout_line "run"
  longer n (List.repeat 80_000 1) 0
"#;

#[test]
fn lists_are_joined_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let module = "Regions.Lists";
    let functions = [
        "grown",
        "prepended",
        "shared",
        "viewed",
        "nested",
        "mapped",
        "kept",
        "searched",
        "folded",
        "flattened",
        "dropped",
        "large",
    ];
    let program = lower_source(SRC, &functions.map(|function| Name::new(module, function)));
    for function in functions {
        for n in 1..=4 {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}

// else a loop over long lists would not look at the time for minutes
#[test]
fn going_through_long_lists_takes_fuel() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let entries = ["compared", "extended"].map(|name| Name::new("Regions.Lists", name));
    let program = lower_source(SRC, &entries);
    for entry in entries {
        let prepared = native::prepare(&program, &entry).expect("prepare");
        for (turns, is_enough) in [(3, true), (100, false)] {
            let run = native::execute_prepared_with_region_hook(
                &mut Heap::new(),
                &prepared,
                vec![Value::Int(turns)],
                500_000,
                HostMode::Deterministic,
                RegionBailoutHook::None,
            );
            assert_eq!(is_in_place(&run.counters), is_enough, "{:?}", run.counters);
        }
    }
}
