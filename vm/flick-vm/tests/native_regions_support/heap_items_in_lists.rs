//! Native code that reads and replaces the fields of an item where its list has them.

use std::sync::LazyLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::Heap;

use super::heap_objects::{Case, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Items";

const SRC: &str = r#"
module Regions.Items exposing (
  same,
  chosen,
  reordered,
  numbered,
  moved,
  inner,
  picked,
  steps,
  starts,
  walked,
  reached,
  shared,
)

import Int
import List
import String

type alias Row = { id : Int; name : String; total : Int }

type Pair = Pair Int String

type alias Group = { key : Int; rows : List Row }

row : Int -> Row
let row id = { id; name = "row" ++ Int.to_string (id % 3); total = id * 2 }

rows : Int -> List Row
let rows n = List.map row (List.range 0 n)

pairs : Int -> List Pair
let pairs n = List.map (fun x -> Pair x (Int.to_string x)) (List.range 0 n)

// the item itself is a result, in an own list and in one that something else has
same : Int -> (List Row, List Row, List Row)
let same n =
  let first = rows n
  let keep r = if r.id % 2 == 0 then r else { ...r; name = r.name ++ "!" }
  (List.map keep first, first, List.map keep (rows n))

// a change in one way only, with a value from the item or from the closure
choose : Int -> Row -> Row
let choose n r = if r.id > n / 2 then { ...r; total = n } else { ...r; name = "low" }

chosen : Int -> (List Row, List Row, List Pair)
let chosen n = (
  List.map (choose n) (rows n),
  List.map (fun r -> { ...r; id = r.total; total = r.id }) (rows n),
  List.map (fun (Pair x name) -> Pair (x + n) (name ++ name)) (pairs n),
)

// the first item has another order of the fields, or a later one has
reordered : Int -> (List Row, List Row, List Row)
let reordered n =
  turn : Int -> Row -> Row
  let turn at r = if r.id == at then { total = 1; name = r.name; id = at } else r
  (List.map (turn 0) (rows n), List.map (turn 1) (rows n), List.map (turn (n - 1)) (rows n))

numbered : Int -> (List Row, List Row, List (Int, String), List Row)
let numbered n =
  let first = rows n
  (
    List.map_indexed (fun at r -> { ...r; total = r.total + at }) first,
    List.map_indexed (fun at r -> if at == 1 then r else { ...r; id = at * n }) (rows n),
    List.map_indexed (fun at r -> (at + r.id, r.name)) (rows n),
    first,
  )

// the parts of a list that has items before them
moved : Int -> (List Row, List Row, Int)
let moved n =
  let part = List.drop 1 (rows n)
  let total = List.fold_left (fun sum r -> sum * 3 + r.total) 1 part
  (List.map (fun r -> { ...r; id = r.id + total }) part, List.filter (_.id > 1) part, total)

// a list function inside the function of another
inner : Int -> (List Group, List Int)
let inner n =
  let groups = List.map (fun key -> { key; rows = rows key }) (List.range 0 n)
  let changed =
    List.map
      (fun g ->
        { ...g; rows = List.map (fun r -> { ...r; total = r.total + g.key }) g.rows }
      )
      groups
  let sums =
    List.map (fun g -> List.fold_left (fun sum r -> sum + r.total * g.key) 0 g.rows) changed
  (changed, sums)

picked : Int -> (List Row, List Row, List Row, Option Row, Bool, Bool, List Row)
let picked n =
  let items = rows n
  let (low, high) = List.partition (_.total < n) items
  (
    List.filter (fun r -> r.name != "row1" && r.id < n) items,
    low,
    high,
    List.find (fun r -> r.id * 2 >= n) items,
    List.any (_.name == "row2") items,
    List.all (_.id < 2) items,
    List.sort_by (fun a b -> compare b.total a.total) items,
  )

// each item has a closure of its own
steps : Int -> (Int, String, Int)
let steps n =
  let items = rows n
  let step = fun sum -> if sum % 2 == 0 then fun r -> sum + r.id + 1 else fun r -> sum * r.total + 1
  (
    List.fold_left step 0 items,
    List.fold_left (fun names r -> names ++ r.name) "" items,
    List.fold_right (fun r sum -> sum * 2 + r.id) 0 items,
  )

starts : Int -> (Int, Int, Int)
let starts n =
  let rec add items acc =
    match items with
    | [] -> acc
    | [(0, Pair m _), ...others] -> add others (acc + m)
    | [(a, Pair m name), (b, Pair _ "2"), ...others] ->
      add ([(b, Pair a name)] ++ others) (acc * 3 + m)
    | [(a, Pair _ name), ...others] -> add others (acc * 2 + a + String.length name)
  let rec sum items acc =
    match items with
    | [] -> acc
    | [{ id = id; total = total }, ...others] -> sum others (acc * 2 + id + total)
  let rec last items =
    match items with
    | [] -> 0
    | [{ id = id }] -> id
    | [_, ...others] -> last others
  (add (List.zip (List.range 0 n) (pairs n)) 1, sum (rows n) 1, last (rows n))

walked : Int -> (Int, List String, Int)
let walked n =
  let items = rows n
  let mut sum = 0
  let mut names = []
  for r <- items do
    sum += r.id * r.total
  for r <- items do
    names = names ++ [r.name ++ Int.to_string r.id]
  let mut count = 0
  for Pair x _ <- pairs n do
    count += x + sum
  (sum, names, count)

reached : Int -> (Int, String, Int)
let reached n =
  let items = rows n
  let total at =
    match List.get at items with
    | Some r -> r.total * 10 + r.id
    | None -> -1
  let name at =
    match List.get at (pairs n) with
    | Some (Pair _ name) -> name
    | None -> "none"
  (total 1 + total n + total (0 - 1), name 2 ++ name n, total (n - 1))

// a field of an item outlives its list
shared : Int -> (List String, List (List Row), List Row)
let shared n =
  let groups = List.map (fun key -> { key; rows = rows key }) (List.range 0 n)
  let names = List.map .name (List.map (fun r -> { ...r; name = r.name ++ "?" }) (rows n))
  let found = List.map .rows groups
  (names, found, List.flat_map (List.take 1 _.rows) groups)
"#;

const FUNCTIONS: [&str; 12] = [
    "same",
    "chosen",
    "reordered",
    "numbered",
    "moved",
    "inner",
    "picked",
    "steps",
    "starts",
    "walked",
    "reached",
    "shared",
];

static PROGRAM: LazyLock<Program> = LazyLock::new(|| {
    let entries: Vec<_> = FUNCTIONS
        .into_iter()
        .map(|function| Name::new(MODULE, function))
        .collect();
    lower_source(SRC, &entries)
});

#[test]
fn items_in_lists_give_what_the_reference_gives() {
    let interpreted = RegionBailoutHook::ForceBeforeCall(RegionBailoutKind::Guard);
    for function in FUNCTIONS {
        for n in [0, 1, 2, 3, 6] {
            let case = Case::new(&PROGRAM, MODULE, function, n);
            case.run(&mut Heap::new(), interpreted);
            if native::is_native_regions_enabled() {
                run_program(&PROGRAM, MODULE, &mut Heap::new(), function, n);
            }
        }
    }
}

#[test]
fn code_leaves_items_in_lists_anywhere() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in FUNCTIONS {
        let case = Case::new(&PROGRAM, MODULE, function, 4);
        for fuel in 1..=60 {
            case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
        }
    }
}
