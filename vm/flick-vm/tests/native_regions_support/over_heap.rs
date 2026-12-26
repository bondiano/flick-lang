//! Regions that read the VM heap in place give what the Reference gives, copy
//! nothing, and leave every object as they found it.
//!
//! The functions under test print a line, which keeps them interpreted, so the
//! regions they call get objects of the VM heap.

use std::sync::LazyLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook};
use flick_vm::reference::Value;

use super::native_regions_support::{
    lower_source, run_native_prepared_rendered, run_reference_rendered,
};

const SRC: &str = r#"
module Regions.OverHeap exposing (
  fields, returns_field, shapes, variants, lists, closures, enums, loops, floats, wide, equal, elsewhere, equal_text, allocates, grown, often
)

import Host
import Int
import List
import Option
import String

type Shape = Circle Int | Rect Int Int | Empty
type Color = Red | Green | Blue

type alias Point = { x : Int; y : Int; name : String }

// the readers go round `turns` times, which keeps their calls and arguments

area : Int -> Shape -> Int
let rec area turns shape =
  match shape with
  | Circle r -> if turns > 0 then area (turns - 1) shape else r * r * 3
  | Rect w h -> if turns > 0 then area (turns - 1) shape else w * h
  | Empty -> 0 - turns

sum_point : Int -> Point -> Int
let rec sum_point turns p =
  if turns > 0 then sum_point (turns - 1) p else p.x * 1000 + p.y

name_of : Int -> Point -> String
let rec name_of turns p =
  if turns > 0 && p.x < 1000 then name_of (turns - 1) p else p.name

open_sum : Int -> { x : Int; y : Int | r } -> Int
let rec open_sum turns r =
  if turns > 0 then open_sum (turns - 1) r else r.x + r.y * 2

next : Int -> Color -> Color
let rec next turns color =
  if turns > 0 then
    next (turns - 1) color
  else
    match color with
    | Red -> Green
    | Green -> Blue
    | Blue -> Red

code : Int -> Color -> Int
let rec code turns color =
  match color with
  | Red -> if turns > 0 then code (turns - 1) color else 1
  | Green -> 2
  | Blue -> 3

total : List Int -> Int -> Int -> Int
let rec total items at acc =
  if at < 0 then
    acc
  else
    total items (at - 1) (acc * 3 + Option.with_default 1 (List.get at items))

count_from : Int -> List Int -> Int
let rec count_from turns items =
  if turns > 0 then count_from (turns - 1) items else List.length items * 10

call_times : Int -> (Int -> Int) -> Int -> Int
let rec call_times turns f n =
  if turns > 0 then call_times (turns - 1) f (f n) else n

dist : Int -> { u : Float; v : Float } -> Float
let rec dist turns p =
  if turns > 0 then
    dist (turns - 1) p
  else if p.u > p.v then
    p.u - p.v
  else
    p.v - p.u

depth : Shape -> Int -> Int
let rec depth tree n =
  match tree with
  | Circle r -> if n > 0 then depth tree (n - 1) + 1 else r
  | _ -> n

doubled : Int -> Point -> Point
let rec doubled turns p =
  if turns > 0 then doubled (turns - 1) p else { ...p; x = p.x * 2 }

same_point : Int -> Point -> Point -> Bool
let rec same_point turns p q =
  if turns == 0 then p.x == q.x && p.y != q.y else same_point (turns - 1) p q

same_float : Int -> { u : Float; v : Float } -> Bool
let rec same_float turns p =
  if turns == 0 then p.u == p.v else same_float (turns - 1) p

same_color : Int -> Color -> Color -> Bool
let rec same_color turns a b =
  if turns == 0 then a == b else same_color (turns - 1) a b

same_name : Int -> Point -> Point -> Bool
let rec same_name turns p q =
  if turns == 0 then p.name == q.name else same_name (turns - 1) p q

fields : Int ->{IO} (Int, Int)
let fields n =
  let p = { x = n; y = n + 5; name = "p" }
  Host.raw_stdout_line "run"
  (sum_point 3 p, sum_point 3 { ...p; x = 7 })

returns_field : Int ->{IO} (String, String, String)
let returns_field n =
  let p = { x = n; y = 4; name = "kept" }
  let first = name_of 3 p
  let second = name_of 3 p
  Host.raw_stdout_line "run"
  (first, second, p.name)

shapes : Int ->{IO} (Int, Int, Int, Int)
let shapes n =
  let a = { x = n; y = 2 }
  let b = { w = 0; x = n; y = 3 }
  let c = { a = 9; b = 8; x = n; y = 4 }
  Host.raw_stdout_line "run"
  (open_sum 3 a, open_sum 3 b, open_sum 3 c, open_sum 3 a)

variants : Int ->{IO} (Int, Int, Int)
let variants n =
  Host.raw_stdout_line "run"
  (area 3 (Circle n), area 3 (Rect n 4), area 3 Empty)

lists : Int ->{IO} (Int, Int, Int, Int, Int, Int)
let lists n =
  let items = [n, 2, 3, 4, 5]
  let rest = List.drop 2 items
  Host.raw_stdout_line "run"
  (total items 6 0, total rest 6 0, total [] 6 0, count_from 3 items, count_from 3 rest, count_from 3 [])

closures : Int ->{IO} (Int, Int, Int)
let closures n =
  let add = fun m -> m * 3 + n
  let twice = fun m -> m * 2 + 1
  Host.raw_stdout_line "run"
  (call_times 4 add 1, call_times 4 twice 5, call_times 4 add 2)

enums : Int ->{IO} (Int, Int, Int)
let enums n =
  let c = next n Red
  Host.raw_stdout_line "run"
  (code 3 c, code 3 (next 3 c), code 3 (next 3 (next 3 c)))

loops : Int ->{IO} (Int, Int)
let loops n =
  Host.raw_stdout_line "run"
  (depth (Circle n) 100, depth Empty 3)

floats : Int ->{IO} (Float, Float)
let floats n =
  let v = Int.to_float n
  Host.raw_stdout_line "run"
  (dist 3 { u = v; v = 0.5 }, dist 3 { u = 0.25; v = v })

wide : Int ->{IO} Int
let wide n =
  let r = { a1 = 1; a2 = 2; a3 = 3; a4 = 4; a5 = 5; a6 = 6; a7 = 7; a8 = 8; a9 = 9; b1 = 1; b2 = 2; b3 = 3; b4 = 4; x = n; y = 6 }
  Host.raw_stdout_line "run"
  (open_sum 3 r)

equal : Int ->{IO} (Bool, Bool, Bool, Bool)
let equal n =
  let p = { x = n; y = 1; name = "p" }
  let q = { ...p; y = 2 }
  let nan = 0.0 / 0.0
  Host.raw_stdout_line "run"
  (
    same_point 3 p q,
    same_float 3 { u = nan; v = nan },
    same_float 3 { u = 0.0; v = -0.0 },
    same_float 3 { u = Int.to_float n; v = 3.0 }
  )

equal_text : Int ->{IO} (Bool, Bool, Bool, Bool)
let equal_text n =
  let p = { x = n; y = 1; name = show n }
  let c = next n Red
  Host.raw_stdout_line "run"
  (same_name 3 p { ...p; name = "3" }, same_name 3 p p, same_color 3 c Green, same_color 3 c Red)

elsewhere : Int ->{IO} (Int, Int, Int)
let elsewhere n =
  let add = fun m -> m * 3 + n
  let digits = fun m -> String.length (show m) + m
  Host.raw_stdout_line "run"
  (call_times 4 add 1, call_times 4 digits n, call_times 4 add 2)

often : Int ->{IO} Int
let often n =
  let p = { x = n; y = 1; name = "p" }
  repeat 13000 p 0

repeat : Int -> Point -> Int ->{IO} Int
let rec repeat times p acc =
  if times == 0 then
    acc
  else
    if times == 5 then Host.raw_stdout_line "run"
    repeat (times - 1) p (acc % 1000 + sum_point 8 p)

// the Engine makes the list, because a region has no output
grow : Int -> List Int ->{IO} List Int
let rec grow n items =
  Host.raw_stdout_line "run"
  if n <= 0 then items else grow (n - 1) (items ++ [n])

last_of : List Int -> Int -> Int
let rec last_of items last =
  match items with
  | [] -> last
  | [item, ...rest] -> last_of rest (item + last % 10)

grown : Int ->{IO} (Int, Int)
let grown n =
  Host.raw_stdout_line "run"
  (last_of (grow 40 [n]) 0, last_of (grow 3 []) n)

allocates : Int ->{IO} (Int, Int)
let allocates n =
  let p = { x = n; y = 1; name = "q" }
  Host.raw_stdout_line "run"
  ((doubled 3 p).x, sum_point 3 (doubled 3 p))
"#;

const IN_PLACE: [&str; 13] = [
    "fields",
    "returns_field",
    "shapes",
    "variants",
    "lists",
    "closures",
    "enums",
    "loops",
    "floats",
    "wide",
    "equal",
    "allocates",
    "grown",
];

const FUEL: u64 = 20_000_000;

/// Runs `function` on `n` with native regions and checks it against the
/// Reference.
fn run(function: &str, n: i32) -> ExecutionCounters {
    run_with(function, n, FUEL)
}

fn run_with(function: &str, n: i32, fuel: u64) -> ExecutionCounters {
    static PROGRAM: LazyLock<Program> = LazyLock::new(|| {
        let entries = [&IN_PLACE[..], &["elsewhere", "equal_text", "often"]].concat();
        let entries: Vec<_> = (entries.into_iter())
            .map(|entry| Name::new("Regions.OverHeap", entry))
            .collect();
        lower_source(SRC, &entries)
    });
    let (entry, program) = (Name::new("Regions.OverHeap", function), &*PROGRAM);
    let prepared = native::prepare(program, &entry).expect("prepare");
    let args = || vec![Value::Int(n)];
    let expected = run_reference_rendered(program, &entry, args(), FUEL);
    let (value, stdout, counters) =
        run_native_prepared_rendered(&prepared, args(), fuel, RegionBailoutHook::None);
    assert_eq!((value, stdout), expected, "{function} {n}");
    counters
}

#[test]
fn regions_over_the_heap_copy_nothing() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in IN_PLACE {
        for n in [3, 0, -8] {
            let counters = run(function, n);
            assert!(counters.region_heap_calls > 0, "{function}: {counters:?}");
            assert_eq!(
                (counters.region_copies, counters.region_bailouts),
                (0, 0),
                "{function}: {counters:?}"
            );
        }
    }
}

#[test]
fn a_closure_without_code_over_the_heap_runs_with_an_arena() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let counters = run("elsewhere", 3);
    assert_eq!(counters.region_bailouts, 0, "{counters:?}");
    assert_eq!(
        (counters.region_calls, counters.region_heap_calls),
        (3, 2),
        "{counters:?}"
    );
}

// constructors without fields are compared by name
#[test]
fn text_is_compared_with_an_arena() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let counters = run("equal_text", 3);
    assert_eq!(counters.region_bailouts, 0, "{counters:?}");
    assert!(counters.region_copies > 0, "{counters:?}");
}

#[test]
fn short_reads_stay_native() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for fuel in [FUEL, u64::MAX] {
        let counters = run_with("often", 3, fuel);
        assert!(counters.region_heap_calls >= 13_000, "{counters:?}");
    }
}
