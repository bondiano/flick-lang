//! Patterns of every form in regions over the heap: they match what they match
//! in the Reference and bind the same values.

use flick_core::ir::memory::Name;
use flick_vm::engine::native;
use flick_vm::reference::Heap;

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Patterns exposing (pairs, nested, lists, records, choices, numbers, kept, bare, certain)

import Host

type Shape = Dot | Box Int Int | Group Shape Shape

type alias Point = { x : Int; y : Int }

// the values of these are the field and the literals

unboxed type Minutes = Minutes Int

untagged type Method = Get = "GET" | Post = "POST" | Delete = "DELETE"

untagged type Level = Low = 1 | High = 20

pair_of : Int -> Shape -> Shape -> Int
let rec pair_of turns a b =
  if turns <= 0 then
    match (a, b) with
    | (Dot, Dot) -> 1
    | (Box w _, Dot) -> w
    | (Dot, Box _ h) -> h * 10
    | (Box w _, Box _ h) -> w * h
    | (Group left _, other) -> pair_of 0 left other
    | (other, Group _ right) -> pair_of 0 other right + 1
  else
    pair_of (turns - 1) b a

inner : Int -> Shape -> Int
let rec inner turns shape =
  if turns <= 0 then
    match shape with
    | Group (Box w 1) (Group Dot last) -> w + inner 0 last
    | Group (Group a b) _ -> inner 0 a * 3 + inner 0 b
    | Group first _ -> inner 0 first + 7
    | Box 0 h -> h
    | Box w _ -> w * 100
    | Dot -> -1
  else
    inner (turns - 1) shape

shape : Int -> Shape
let rec shape n =
  if n <= 0 then Dot
  else if n % 3 == 0 then Group (Box n 1) (Group Dot (shape (n - 4)))
  else if n % 3 == 1 then Group (Group (shape (n - 2)) Dot) (shape (n - 1))
  else Box (n % 2) n

total : List Int -> Int -> Int
let rec total items acc =
  match items with
  | [] -> acc
  | [last] -> acc * 2 + last
  | [a, b] -> acc * 3 + a - b
  | [a, b, ...rest] -> total rest (acc + a * b)

split : Int -> List a -> (List a, List a)
let rec split turns items =
  if turns > 0 then split (turns - 1) items
  else
    match items with
    | [_, _, ...rest] -> (rest, items)
    | [_, ...rest] -> (rest, rest)
    | [] -> (items, items)

corner : Int -> (Point, Shape) -> Int
let rec corner turns at =
  match at with
  | ({ x = 0; y }, _) -> y
  | ({ x; y = 0 }, Box w _) -> x * w
  | ({ x; y }, other) ->
    if turns <= 0 then x * 1000 + y else corner (turns - 1) ({ x = x - 1; y = y - 1 }, other)

chosen : Int -> Shape -> Int
let rec chosen turns shape =
  if turns > 0 then chosen (turns - 1) shape
  else
    match shape with
    | Dot | Box 1 _ -> 5
    | Group (Box n _ | Group (Box n _) _) _ -> n
    | (Group Dot _ as whole) -> chosen 1 (Group (Box 77 0) whole)
    | _ -> 9

sized : Float -> UInt8 -> Int -> Int
let rec sized f b turns =
  if turns > 0 then sized f b (turns - 1)
  else
    match (f, b, turns) with
    | (0.0, 7u8, _) -> 1
    | (0.0, _, 0) -> 2
    | (1.5, 200u8, 0) -> 3
    | _ -> 4

whole : Int -> Shape -> (Shape, Shape)
let rec whole turns shape =
  if turns > 0 then whole (turns - 1) shape
  else
    match (shape, turns) with
    | ((Group left _ as all), 0) -> (all, left)
    | (all, _) -> (all, all)

spent : Int -> List Minutes -> Method -> Level -> Int
let rec spent acc times method level =
  match (times, method, level) with
  | ([], Get, _) -> acc
  | ([], Post, Low) -> acc + 1
  | ([], _, _) -> acc + 2
  | ([Minutes 0, ...rest], Delete, High) -> spent (acc + 5) rest Get level
  | ([Minutes n, ...rest], _, High) -> spent (acc + n) rest Delete level
  | ([Minutes n, ...rest], _, Low) -> spent (acc * 2 + n) rest method High

widths : Int -> List Shape -> Int
let rec widths acc shapes =
  match shapes with
  | [Box w _] -> acc + w
  | [Box w _, ...rest] -> widths (acc * 2 + w) rest
  | _ -> todo "other shapes"

pairs : Int ->{IO} (Int, Int, Int, Int)
let pairs n =
  Host.raw_stdout_line "run"
  (pair_of n Dot (Box 3 n), pair_of 2 (Box n 1) (Box 4 5), pair_of 1 (shape n) (shape (n + 1)), pair_of 3 Dot Dot)

nested : Int ->{IO} (Int, Int, Int, Int)
let nested n =
  let made = shape (n + 5)
  Host.raw_stdout_line "run"
  (inner 2 made, inner 1 (shape n), inner 0 (Box 0 n), inner 0 (shape (n + 6)))

lists : Int ->{IO} (Int, Int, (List Int, List Int), (List (List Int), List (List Int)), (List Int, List Int))
let lists n =
  let items = [n, 2, 3, n * 5, 4, 1, 9, n]
  Host.raw_stdout_line "run"
  (total items 0 + total [n, 2, 3, 4, 5] n, total [n, 2, 3] 1, split 2 items, split 1 [items, [n]], split 1 [n])

records : Int ->{IO} (Int, Int, Int)
let records n =
  let at = { x = n; y = n + 1 }
  Host.raw_stdout_line "run"
  (corner 3 (at, Dot), corner 9 ({ x = n + 2; y = 2 }, Box n 1), corner 0 (at, Box 1 1))

choices : Int ->{IO} (Int, Int, Int, Int, Int)
let choices n =
  Host.raw_stdout_line "run"
  (chosen n Dot, chosen 1 (Box 1 n), chosen 1 (Group (Group (Box n 2) Dot) Dot), chosen 0 (Group Dot Dot), chosen 1 (Box 3 3))

numbers : Int ->{IO} (Int, Int, Int, Int, Int)
let numbers n =
  let zero = 0.0
  Host.raw_stdout_line "run"
  (sized (-zero) 7u8 n, sized zero 8u8 1, sized 1.5 200u8 2, sized 1.5 201u8 0, sized (zero / zero) 7u8 1)

kept : Int ->{IO} ((Shape, Shape), (Shape, Shape))
let kept n =
  let made = shape (n + 3)
  Host.raw_stdout_line "run"
  (whole 2 made, whole 1 (Group (Box n n) made))

bare : Int ->{IO} (Int, Int, Int)
let bare n =
  let times = [Minutes n, Minutes 0, Minutes 7]
  Host.raw_stdout_line "run"
  (spent 0 times Get Low, spent n [Minutes 0] Delete High, spent n [] Post Low)

certain : Int ->{IO} Int
let certain n =
  let boxes = [Box n 1, Box 2 n, Box 3 3]
  Host.raw_stdout_line "run"
  widths n boxes
"#;

#[test]
fn every_form_of_pattern_matches_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let functions = [
        "pairs", "nested", "lists", "records", "choices", "numbers", "kept", "bare", "certain",
    ];
    let module = "Regions.Patterns";
    let entries = functions.map(|function| Name::new(module, function));
    let program = lower_source(SRC, &entries);
    for function in functions {
        for n in 1..=4 {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}
