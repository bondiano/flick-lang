//! Regions over the heap run loops with mutable variables.

use flick_core::ir::memory::Name;
use flick_vm::engine::native;
use flick_vm::reference::Heap;

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Loops exposing (chosen, counted, visited, left, nested, answered, written, drained, mixed)

import Host
import Int
import Int64
import List

type alias Point = { x : Int; y : Int }

points : Int -> List Point -> List Point
let rec points n acc = if n <= 0 then acc else points (n - 1) (acc ++ [{ x = n; y = n % 4 }])

count : Int -> List Point -> (Int, List Int, String)
let rec count turns acc =
  let mut total = 0
  let mut items = []
  let mut text = ""
  let mut at = 0
  while at < turns * 20 do
    items ++= [at * turns]
    if at % 7 == 0 then text ++= Int.to_string at
    at += 1
    total += at
    total += total
  if turns > 3 then count (turns - 1) acc else (total, items, text)

visit : Int -> List Point -> List Point
let rec visit limit items =
  let mut seen = []
  let mut last = { x = 0; y = 0 }
  for point <- items do
    let next = { ...point; y = point.x + last.y }
    if next.x > limit then break
    if point.y == 3 then continue
    last = next
    seen ++= [next]
  if limit > 6 then visit (limit - 1) (seen ++ [last]) else seen ++ [last] ++ items

applied : Bool -> (Int -> Int)^{} -> List Int -> Int -> Int
let rec applied doubles other items turns =
  let mut sum = turns
  for item <- items do
    let apply = if doubles then (fun x -> x * 2 + 1) else other
    sum += apply item + apply (item + 1)
  if turns > 0 then applied doubles other items (turns - 1) else sum

pairs : Int -> List Point -> List (Point, Point) -> List (Point, Point)
let rec pairs turns items acc =
  let mut found = acc
  'outer: for left <- items do
    let kept = [left, left]
    for right <- items do
      let pair = (left, right)
      if right.x > left.x + turns then continue 'outer
      if left.x + right.x > 9 then break 'outer
      found ++= [pair]
    found ++= List.map (_, left) kept
  if turns > 0 then pairs (turns - 1) items found else found

answer : Int -> List Point -> Option Point
let rec answer n items =
  let mut at = 0
  let found = loop {
    let here = List.get at items
    if here == None then break here
    let next = match here with
      | Some point -> [{ ...point; y = n }]
      | None -> []
    at += 1
    if at == n then break (List.get 0 next)
  }
  if n > 5 then answer (n - 1) items else found

write : Int -> List Point -> (Point, Point, Bool)
let rec write n items =
  let mut best = { x = 0; y = 0 }
  let mut other = best
  let mut same = true
  for point <- items do
    if point.x > best.x && point.x <= n then
      other = best
      best = point
    same = same && best == other
  if n > 4 then write (n - 1) items else (best, other, same)

rest : Int -> List Point -> List Point
let rec rest n items =
  let mut left = items
  let mut taken = []
  while List.length left > n do
    match left with
    | [first, ...others] ->
      left = others
      taken = [first] ++ taken
    | [] -> left = []
  if n > 2 then rest (n - 1) (taken ++ left) else taken

mix : Int -> Int -> (Int, Int, Int64)
let rec mix turns seed =
  let mut hash = seed
  let mut flags = 0
  let mut wide = 7i64
  for item <- List.range 0 40 do
    hash = Int.bit_xor hash (item * turns)
    hash = Int.shift_left hash 3
    hash = Int.bit_xor (item + turns) hash
    flags = Int.bit_or flags hash
    flags = Int.bit_and flags flags
    flags = Int.bit_not flags
    wide = Int64.bit_xor wide (Int64.from_int hash)
    wide = Int64.shift_right wide 1
  if turns > 3 then mix (turns - 1) hash else (hash, flags, wide)

chosen : Int ->{IO} (Int, Int)
let chosen n =
  Host.raw_stdout_line "run"
  let items = [n, n + 1]
  (applied true (100 -) items n, applied false (100 -) items n)

counted : Int ->{IO} ((Int, List Int, String), Int)
let counted n =
  Host.raw_stdout_line "run"
  let (_, items, _) = count 30 []
  (count (n + 1) [], List.length items)

visited : Int ->{IO} (List Point, List Point)
let visited n =
  let items = points (n * 4) []
  Host.raw_stdout_line "run"
  (visit (n * 3) items, visit 9 [])

left : Int ->{IO} (List Point, List Point)
let left n =
  let items = points (n * 4) []
  Host.raw_stdout_line "run"
  (visit 0 items, visit 100 items)

nested : Int ->{IO} (List (Point, Point), List (Point, Point))
let nested n =
  let items = points (n * 2) []
  Host.raw_stdout_line "run"
  (pairs n items [], pairs 1 [] [])

answered : Int ->{IO} (Option Point, Option Point)
let answered n =
  let items = points (n * 3) []
  Host.raw_stdout_line "run"
  (answer (n + 3) items, answer 1 [])

written : Int ->{IO} ((Point, Point, Bool), (Point, Point, Bool))
let written n =
  let items = points (n * 4) []
  Host.raw_stdout_line "run"
  (write (n * 3) items, write 1 [])

drained : Int ->{IO} (List Point, List Point)
let drained n =
  let items = points (n * 4) []
  Host.raw_stdout_line "run"
  (rest (n + 2) items, rest 1 [])

mixed : Int ->{IO} ((Int, Int, Int64), Int)
let mixed n =
  Host.raw_stdout_line "run"
  let (hash, _, _) = mix 30 n
  (mix (n + 1) hash, hash)
"#;

#[test]
fn loops_run_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let module = "Regions.Loops";
    let functions = [
        "chosen", "counted", "visited", "left", "nested", "answered", "written", "drained", "mixed",
    ];
    let program = lower_source(SRC, &functions.map(|function| Name::new(module, function)));
    for function in functions {
        for n in 1..=4 {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}
