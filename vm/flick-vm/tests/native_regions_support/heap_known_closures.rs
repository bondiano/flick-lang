//! List functions with a closure that the code around them makes, or a known
//! function: native code runs those without a search for each item.

use std::sync::LazyLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::Heap;
use wasmparser::{Parser, Payload};

use super::heap_objects::{Case, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Known";

const SRC: &str = r#"
module Regions.Known exposing (
  folded,
  folded_back,
  numbered,
  mapped,
  named,
  reused,
  either,
  nested,
  left,
  longs,
  found,
  chosen,
  of_records,
  of_objects,
)

import BigInt
import Int
import Int64
import List
import String

type alias Row = { id : Int; name : String; total : Int }

row : Int -> Row
let row id = { id; name = "row" ++ Int.to_string (id % 3); total = id * 2 }

rows : Int -> List Row
let rows n = List.map row (List.range 0 n)

// nothing, a number, objects and a function of its own
folded : Int -> (Int, Int, String, List String, Int)
let folded n =
  let mark = "-" ++ Int.to_string n
  let first = row n
  let grow x = x * 3 + first.total
  let items = rows n
  (
    List.fold_left (fun sum x -> sum * 2 + x) 1 (List.range 0 n),
    List.fold_left (fun sum r -> (sum + r.total * n) % 1009) 1 items,
    List.fold_left (fun names r -> names ++ r.name ++ mark ++ first.name) "" items,
    List.fold_left (fun names r -> [mark ++ r.name] ++ names) [] items,
    List.fold_left (fun sum r -> (grow sum + r.id) % 1009) 1 items,
  )

folded_back : Int -> (Int, String, List Row)
let folded_back n =
  let mark = "-" ++ Int.to_string n
  let items = rows n
  (
    List.fold_right (fun r sum -> sum * 2 + r.id + n) 1 items,
    List.fold_right (fun r names -> names ++ mark ++ r.name) "" items,
    List.fold_right (fun r others -> [{ ...r; total = n }] ++ others) [] items,
  )

numbered : Int -> (List Int, List Row, List String)
let numbered n =
  let mark = "-" ++ Int.to_string n
  let items = rows n
  (
    List.map_indexed (fun at x -> at * n + x) (List.range 0 n),
    List.map_indexed (fun at r -> { ...r; total = at + n }) items,
    List.map_indexed (fun at r -> r.name ++ mark ++ Int.to_string at) items,
  )

// the caller keeps the closure, whose values the function reads more than once
mapped : Int -> (List Int, List String, List Row, List Row, Int)
let mapped n =
  let mark = "-" ++ Int.to_string n
  let pick = if n > 2 then String.length else fun _ -> n
  let items = rows n
  (
    List.map (fun x -> x * n + n) (List.range 0 n),
    List.map (fun r -> mark ++ r.name ++ mark) items,
    List.map (fun r -> if pick r.name > 3 then { ...r; name = mark } else r) items,
    List.filter (fun r -> r.id != n / 2 && pick mark > 0) items,
    pick mark,
  )

plus : Int -> Row -> Int
let plus sum r = (sum * 3 + r.id) % 1009

is_low : Row -> Bool
let is_low r = r.id < 2

named : Int -> (Int, Int, List Row, List Row)
let named n =
  let items = rows n
  (
    List.fold_left plus 1 items,
    List.fold_left (+) 1 (List.range 0 n),
    List.filter is_low items,
    List.map row (List.range 0 n),
  )

// one closure for several lists, which is still there after them
reused : Int -> (List Int, List Int, Int, Int)
let reused n =
  let mark = "-" ++ Int.to_string n
  let size r = String.length (r.name ++ mark) + r.id
  let add sum r = sum + size r
  let items = rows n
  (List.map size items, List.map size (rows 2), List.fold_left add 0 items, add 1 (row n))

either : Int -> (Int, List Int)
let either n =
  let step = if n % 2 == 0 then fun sum r -> sum + r.id * n else plus
  let change = if n > 2 then (+ n) else (* 2)
  (List.fold_left step 1 (rows n), List.map change (List.range 0 n))

nested : Int -> (Int, List (List Int))
let nested n = (
  List.fold_left
    (fun sum r ->
      List.fold_left (fun inner x -> (inner * 2 + x + r.id * n) % 1009) sum (List.range 0 r.id)
    )
    1
    (rows n),
  List.map (fun x -> List.map (x * n +) (List.range 0 x)) (List.range 0 n),
)

// native code does not cover its first branch
same : Int -> Int
let same x =
  if x == 2 then
    match BigInt.from_number 1.5 with
    | None -> x
    | Some _ -> 1
  else
    x

left : Int -> (Int, List Int, List String)
let left n =
  let mark = "-" ++ Int.to_string n
  (
    List.fold_left (fun sum x -> sum * 3 + same x + n) 1 (List.range 0 n),
    List.map (fun x -> same x * n) (List.range 0 n),
    List.map (fun r -> mark ++ Int.to_string (same r.id)) (rows n),
  )

longs : Int -> (String, List String)
let longs n =
  let start = Int64.from_int n
  let items = List.range 0 n
  let sum = List.fold_left (fun sum x -> sum * start + Int64.from_int x) start items
  (Int64.to_string sum, List.map (fun x -> Int64.to_string (Int64.from_int x + start)) items)

// the fields of an item that is found, with other work between the reads
found : Int -> (Int, String, Int)
let found n =
  let items = rows n
  let rec walk at sum =
    match List.at at items with
    | None -> sum
    | Some r -> walk (at + 1) ((sum * 31 + r.total + n * at + r.id) % 100003)
  let rec names at text =
    match List.at at items with
    | None -> text
    | Some r -> names (at + 2) (text ++ r.name ++ Int.to_string (at * n + r.id))
  let mut count = n
  for r <- items do count = (count * 5 + r.total) % 1009 + r.id
  (walk 0 1, names 0 "", count)

// some branches read an item that is found, others leave it or need it as a whole
chosen : Int -> (Int, String, Int, List Row)
let chosen n =
  let items = rows n
  let rec walk at sum =
    match List.at at items with
    | None -> sum
    | Some r ->
      let part = if r.id % 2 == 0 then r.total * n else if at % 3 == 1 then n else r.id + sum
      walk (at + 1) ((sum * 31 + part) % 100003)
  let rec names at text =
    match List.at at items with
    | None -> text
    | Some r -> if r.total > n then names (at + 1) (text ++ r.name) else names (at + 2) text
  let mut kept = []
  let mut count = n
  for r <- items do
    if r.total > n then kept = [r] ++ kept else if r.id != 1 then count = count * 3 + r.id
  (walk 0 1, names 0 "", count, kept)

// what `change` is depends on `n`, but it is none of the closures before it
of_records : Int -> (List Int, List Int)
let of_records n =
  let change = if n > 2 then (+ n) else (* 2)
  (List.map (fun r -> r.total * n + r.id) (rows n), List.map change (List.range 0 n))

of_objects : Int -> (List (Row, Int), List Int)
let of_objects n =
  let change = if n > 2 then (+ n) else (* 2)
  (List.map (_, n) (rows n), List.map change (List.range 0 n))
"#;

const FUNCTIONS: [&str; 14] = [
    "folded",
    "folded_back",
    "numbered",
    "mapped",
    "named",
    "reused",
    "either",
    "nested",
    "left",
    "longs",
    "found",
    "chosen",
    "of_records",
    "of_objects",
];

static PROGRAM: LazyLock<Program> = LazyLock::new(|| {
    let entries: Vec<_> = FUNCTIONS
        .into_iter()
        .map(|function| Name::new(MODULE, function))
        .collect();
    lower_source(SRC, &entries)
});

#[test]
fn known_closures_give_what_the_reference_gives() {
    let interpreted = RegionBailoutHook::ForceBeforeCall(RegionBailoutKind::Guard);
    for function in FUNCTIONS {
        for n in [0, 1, 2, 3, 6] {
            let case = Case::new(&PROGRAM, MODULE, function, n);
            case.run(&mut Heap::new(), interpreted);
            if native::is_native_regions_enabled() {
                // it leaves the native code by itself
                if function == "left" {
                    case.run(&mut Heap::new(), RegionBailoutHook::None);
                } else {
                    run_program(&PROGRAM, MODULE, &mut Heap::new(), function, n);
                }
            }
        }
    }
}

#[test]
fn code_leaves_known_closures_anywhere() {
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

/// The functions in the native code of `function`, less those that each program has for
/// its own.
pub fn count_versions(program: &Program, module: &str, function: &str) -> usize {
    let prepared = native::prepare(program, &Name::new(module, function)).expect("prepare");
    let codes = 0..prepared.bytecode.functions.len();
    let compiled = codes.filter(|&code| prepared.regions.has_entry(code));
    let bodies = Parser::new(0)
        .parse_all(prepared.region_wasm_bytes())
        .filter(|payload| matches!(payload, Ok(Payload::CodeSectionEntry(_))));
    // the interpreter calls each function through another one
    bodies.count() - 2 * compiled.count()
}

#[test]
fn a_known_closure_has_one_more_version() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let versions =
        ["of_records", "of_objects"].map(|function| count_versions(&PROGRAM, MODULE, function));
    // the tuple takes the place of the other closure, so the caller cannot keep that
    assert_eq!(versions[0], versions[1] + 1);
}
