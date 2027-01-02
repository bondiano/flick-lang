//! Lists that keep the fields of their items side by side, in native code and in the
//! interpreter.

use std::sync::LazyLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::Heap;

use super::heap_objects::{Case, is_in_place, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Flat";

const SRC: &str = r#"
module Regions.Flat exposing (
  mapped,
  kept,
  folded,
  looped,
  built,
  joined,
  edited,
  matched,
  viewed,
  sorted,
  compared,
  zipped,
  turned,
  wide,
  nested,
  caught,
  generated,
  shrunk,
  recomputed,
  grown,
  counted,
)

import Fail
import Host
import Int
import List
import Ref

type error Bad = Bad Row

type alias Row = { id : Int; name : String; total : Int }

type Pair = Pair Int String

type Shape = Dot | Line Int | Box Int String

type alias Eight = { a : Int; b : Int; c : Int; d : Int; e : Int; f : Int; g : Int; h : String }

type alias Nine = {
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
  i : String
}

row : Int -> Row
let row id = { id; name = "row" ++ Int.to_string (id % 3); total = 0 }

rows : Int -> List Row
let rows n = List.map row (List.range 0 n)

pair : Int -> Pair
let pair n = Pair n (Int.to_string n)

shape : Int -> Shape
let shape n = if n % 3 == 0 then Dot else if n % 3 == 1 then Line n else Box n "box"

repeat : Int -> List Row -> List Row
let rec repeat passes items =
  if passes <= 0 then
    items
  else
    repeat (passes - 1) (List.map (fun r -> { ...r; total = r.total * 3 + r.id + passes }) items)

// an own list and one that something else has
mapped : Int -> (List Row, List Row, List Row, List String, List (Int, String))
let mapped n =
  let first = rows n
  let named =
    List.map_indexed (fun at r -> { ...r; name = r.name ++ Int.to_string at }) (repeat 2 (rows n))
  (repeat 3 first, first, named, List.map .name named, List.map (fun r -> (r.total, r.name)) named)

kept : Int -> (List Row, List Row, List Row, List Pair, List Row)
let kept n =
  let items = repeat 1 (rows n)
  let (low, high) = List.partition (fun r -> r.id < n / 2) items
  let pairs =
    List.filter_map (fun r -> if r.id % 2 == 0 then Some (Pair r.id r.name) else None) items
  (
    List.filter (_.name != "row1") items,
    low,
    high,
    pairs,
    List.flat_map (fun r -> [r, { ...r; id = 0 - r.id }]) items,
  )

folded : Int -> (Int, List String, Option Row, Option Int, Bool, Bool)
let folded n =
  let items = repeat 2 (rows n)
  (
    List.fold_left (fun sum r -> (sum * 7 + r.total) % 10007) 1 items,
    List.fold_right (fun r names -> names ++ [r.name]) [] items,
    List.find (fun r -> r.id * 2 > n) items,
    List.find_index (_.name == "row2") items,
    List.any (_.total > 1000) items,
    List.all (_.id < n) items,
  )

looped : Int -> (Int, List Int)
let looped n =
  let mut sum = 0
  let mut seen = []
  for r <- repeat 1 (rows n) do
    sum += r.id * r.total
    seen = seen ++ [sum]
  (sum, seen)

grow : Int -> List (Int, Row) -> List (Int, Row)
let rec grow n items = if n <= 0 then items else grow (n - 1) (items ++ [(n, row n)])

// one item after another, through every size of a block
built : Int -> (List (Int, Row), List Row, List Pair)
let built n = (grow (n * 5) [], [row 1, row n], [Pair n "one", pair 2, pair n])

// the items of the one list are not like those of the other
joined : Int -> (List Shape, List Shape, List Shape, List Row)
let joined n =
  let boxes = List.map (Box _ "own") (List.range 0 n)
  let shapes = List.map shape (List.range 0 n)
  (boxes ++ shapes, shapes ++ boxes, shapes ++ [Dot, Line n], rows n ++ List.drop 1 (rows n) ++ [])

put : Int -> List Row -> List Row
let rec put at items =
  if at < 0 then items else put (at - 1) (List.set at { id = at; name = "put"; total = at } items)

edited : Int -> (List Row, List Row, List Shape, List Pair)
let edited n =
  let items = rows n
  (
    put (n + 1) items,
    put (n / 2) (rows n),
    List.set 1 (Box 1 "set") (List.map shape (List.range 0 n)),
    List.set 0 (pair 9) [pair n, pair 1],
  )

ends : List Row -> (Int, String)
let ends items =
  match items with
  | [] -> (0, "none")
  | [{ id = id; name = name }] -> (id, name)
  | [{ id = 0; name = name }, second, ..._] -> (second.id, name ++ second.name)
  | [first, ...others] -> (first.id + List.length others, first.name)

firsts : List (Int, Pair) -> Int -> Int
let rec firsts items acc =
  match items with
  | [] -> acc
  | [(n, Pair m _), ...others] -> firsts others (acc * 3 + n + m)

matched : Int -> ((Int, String), (Int, String), Int, Option Row, Option Pair)
let matched n =
  let items = rows n
  (
    ends items,
    ends (List.drop 1 items),
    firsts (List.map (fun x -> (x, pair x)) (List.range 0 n)) 1,
    List.at (n / 2) items,
    List.last (List.map pair (List.range 0 n)),
  )

viewed : Int -> (List Row, List Row, List Row, List Row, Int)
let viewed n =
  let items = repeat 1 (rows n)
  let part = List.drop 2 items
  (
    List.take 2 part,
    part ++ items,
    List.map (fun r -> { ...r; id = 1 }) part,
    List.slice 1 3 items,
    List.length part,
  )

sorted : Int -> (List Row, List (Int, String), List Pair)
let sorted n = (
  List.sort_by (fun a b -> compare (b.id % 3) (a.id % 3)) (rows n),
  List.sort (List.map (fun x -> (x * 7 % 5, "s")) (List.range 0 n)),
  List.reverse (List.map pair (List.range 0 n)),
)

compared : Int -> (Bool, Bool, Bool, Bool)
let compared n =
  let items = rows n
  (
    items == rows n,
    items == repeat 1 (rows n),
    List.map shape (List.range 0 n) == List.map shape (List.range 0 n),
    items == List.drop 0 items,
  )

zipped : Int -> (List (Row, Pair), List Row, List Pair)
let zipped n =
  let both = List.zip (rows n) (List.map pair (List.range 0 (n + 1)))
  let (left, right) = List.unzip both
  (both, left, right)

// the layout changes with the first item, or with a later one
turned : Int -> (List Shape, List Pair, List (Option Int), List Shape)
let turned n =
  let boxes = List.map (Box _ "turned") (List.range 0 n)
  (
    List.map
      (fun s ->
        match s with
        | Box x _ -> shape x
        | _ -> s
      )
      boxes,
    List.map (fun r -> Pair r.id r.name) (rows n),
    List.map (fun r -> if r.id == 1 then None else Some r.id) (rows n),
    List.map
      (fun s ->
        match s with
        | Box x name -> Box (x + 1) name
        | _ -> s
      )
      boxes,
  )

wide : Int -> (List Eight, List Nine)
let wide n =
  let eight x = { a = x; b = 2; c = 3; d = 4; e = 5; f = 6; g = 7; h = Int.to_string x }
  let nine x = { a = x; b = 2; c = 3; d = 4; e = 5; f = 6; g = 7; h = 8; i = Int.to_string x }
  let items = List.range 0 n
  (
    List.map (fun r -> { ...r; b = r.a }) (List.map eight items),
    List.map (fun r -> { ...r; b = r.a }) (List.map nine items),
  )

nested : Int -> (List (Int, List Row), List Row, Int)
let nested n =
  let groups = List.map (fun x -> (x, rows x)) (List.range 0 n)
  let changed = List.map (fun (x, items) -> (x + 1, repeat 1 items)) groups
  (
    changed,
    List.flat_map (fun (_, items) -> items) groups,
    List.fold_left (fun sum (x, items) -> sum + x * List.length items) 0 changed,
  )

checked : Int -> Row ->{; Bad} Row
let checked limit r = if r.id >= limit then Fail.fail (Bad r) else { ...r; total = limit }

// an error in the middle of a list that changes in place
caught : Int -> List (List Row)
let caught n =
  List.map
    (fun limit ->
      try List.map (checked limit) (rows n) with
      | Bad found -> [found]
    )
    [0, n / 2, n]

generated : Int -> (List (Row, Pair), List Int)
let generated n =
  let items = rows n
  (
    [
      for {
        r <- items
        if r.id % 2 == 0
        let p = pair r.total
      } yield (r, p),
    ],
    [
      for {
        a <- items
        b <- items
        if a.id < b.id
      } yield a.id * b.id,
    ],
  )

type alias Six = { a : Int; b : Int; c : Int; d : Int; e : Int; f : Int }

type alias Four = { p : Int; q : Int; r : Int; s : Int }

type alias Three = { x : Int; y : Int; z : Int }

// each record in a new list gets the block of a larger one, which is not in use any more
four_of_six : List Six -> List Four
let four_of_six items = match items with
  | [] -> []
  | [six, ..._] ->
    let six = { ...six; f = six.f + 1 }
    [{ p = six.a; q = six.f; r = six.c; s = six.d }]

three_of_four : List Four -> List Three
let three_of_four items = match items with
  | [] -> []
  | [four, ..._] ->
    let four = { ...four; s = four.s + 1 }
    [{ x = four.p; y = four.s; z = four.r }]

// the objects of the items must end where the next object starts
shrunk : Int -> (Option Four, Option Three, List Int)
let shrunk n =
  let items = List.map (fun a -> { a; b = 1; c = 2; d = 3; e = 4; f = 5 }) (List.range 0 n)
  let fours = four_of_six items
  let threes = three_of_four fours
  (List.at 0 fours, List.at 0 threes, [n, n + 1])

type alias Line = { price : Int; count : Int; total : Int }

lines : Int -> List Line
let lines n =
  List.map (fun id -> { price = id * 7 % 100; count = id % 13; total = 0 }) (List.range 0 n)

recompute : Int -> List Line -> List Line
let rec recompute passes items =
  if passes <= 0 then
    items
  else
    recompute
      (passes - 1)
      (List.map (fun r -> { ...r; total = (r.total + r.price * r.count + passes) % 10007 }) items)

// the output keeps the list from being a matter of native code alone
recomputed : Int ->{IO} Int
let recomputed passes =
  let items = recompute passes (lines 10000)
  Host.raw_stdout_line "run"
  List.fold_left (fun sum r -> (sum + r.total) % 10007) 0 items

grown : Int ->{IO} Int
let grown n =
  let rec add at items = if at >= n * 1000 then items else add (at + 1) (items ++ [(at, at * 2)])
  let items = add 0 []
  Host.raw_stdout_line "run"
  List.fold_left (fun sum (a, b) -> (sum * 3 + a + b) % 10007) 0 items

type alias Counter = { id : Int; count : Ref Int }

counted : Int ->{State, IO} Int
let counted n =
  let counts = List.map_effect Ref.make (List.range 0 1000)
  let counters = List.map ({ id = n; count = _ }) counts
  let mut sum = 0
  for counter <- counters do
    Ref.set counter.count (Ref.get counter.count + counter.id)
    sum = (sum * 3 + Ref.get counter.count) % 10007
  Host.raw_stdout_line "run"
  sum
"#;

const FUNCTIONS: [&str; 18] = [
    "mapped",
    "kept",
    "folded",
    "looped",
    "built",
    "joined",
    "edited",
    "matched",
    "viewed",
    "sorted",
    "compared",
    "zipped",
    "turned",
    "wide",
    "nested",
    "caught",
    "generated",
    "shrunk",
];

static PROGRAM: LazyLock<Program> = LazyLock::new(|| {
    let entries: Vec<_> = (FUNCTIONS
        .into_iter()
        .chain(["recomputed", "grown", "counted"]))
    .map(|function| Name::new(MODULE, function))
    .collect();
    lower_source(SRC, &entries)
});
/// What leaves every call of native code to the interpreter.
const INTERPRETED: RegionBailoutHook = RegionBailoutHook::ForceBeforeCall(RegionBailoutKind::Guard);

#[test]
fn flat_lists_give_what_the_reference_gives() {
    for function in FUNCTIONS {
        for n in [0, 1, 2, 3, 7] {
            let case = Case::new(&PROGRAM, MODULE, function, n);
            case.run(&mut Heap::new(), INTERPRETED);
            if native::is_native_regions_enabled() {
                run_program(&PROGRAM, MODULE, &mut Heap::new(), function, n);
            }
        }
    }
}

// a leak or a wrong item after leaving in the middle of a list shows at some of them
#[test]
fn code_leaves_flat_lists_anywhere() {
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

/// The most objects that a list of any length takes, with the item at hand and
/// closures.
const FEW: usize = 40;

/// The objects that a run of `function` makes in all, and the most it has at once.
fn count_objects(function: &str, n: i32, hook: RegionBailoutHook) -> (usize, usize) {
    let mut heap = Heap::new();
    let counters = Case::new(&PROGRAM, MODULE, function, n).run(&mut heap, hook);
    assert!(hook == INTERPRETED || is_in_place(&counters), "{function}");
    let stats = heap.stats();
    (stats.allocations, stats.peak_live_objects)
}

#[test]
fn a_change_of_every_record_of_an_own_list_takes_a_few_objects() {
    let mut hooks = vec![INTERPRETED];
    if native::is_native_regions_enabled() {
        hooks.push(RegionBailoutHook::None);
    }
    for hook in hooks {
        let (one, peak) = count_objects("recomputed", 1, hook);
        let (many, peak_of_many) = count_objects("recomputed", 11, hook);
        assert!(many - one <= 10 * 2, "{hook:?}: {one} and {many} objects");
        assert!(
            peak <= FEW && peak_of_many <= FEW,
            "{hook:?}: 10,000 records are {peak} and {peak_of_many} objects"
        );
        let (_, peak) = count_objects("grown", 10, hook);
        assert!(peak <= FEW, "{hook:?}: 10,000 pairs are {peak} objects");
    }
}

#[test]
fn records_with_a_ref_stay_objects() {
    let mut hooks = vec![INTERPRETED];
    if native::is_native_regions_enabled() {
        hooks.push(RegionBailoutHook::None);
    }
    for hook in hooks {
        let mut heap = Heap::new();
        Case::new(&PROGRAM, MODULE, "counted", 3).run(&mut heap, hook);
        let peak = heap.stats().peak_live_objects;
        assert!(
            peak >= 2000,
            "{hook:?}: 1,000 records with a Ref are {peak} objects"
        );
    }
}
