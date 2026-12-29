//! `List.sort_by` in native code: the order, and the comparisons that lead to it,
//! are those of the interpreter for lists of any length and functions of any kind.

use std::sync::OnceLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::Heap;

use super::heap_objects::{Case, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Sorts";

const SRC: &str = r#"
module Regions.Sorts exposing (numbers, rows, captured, shared, parts, disordered, chosen, twice, in_order, scalars, unknown, uncovered, long)

import BigInt
import Host
import Int
import List

type alias Row = { id : Int; key : Int; name : String }

mixed : Int -> List Int
let mixed n = List.map (fun i -> (i * 7919 + 13) % 101) (List.range 0 n)

row : Int -> Row
let row i = { id = i; key = (i * 31 + 7) % 5; name = "n" ++ Int.to_string (i * 17 % 11) }

numbers : Int ->{IO} List Int
let numbers n =
  Host.raw_stdout_line "run"
  List.sort_by (fun a b -> compare a b) (mixed n)

// rows with the same key stay in the order of their ids
rows : Int ->{IO} (List Row, List Row)
let rows n =
  Host.raw_stdout_line "run"
  let by_key = List.sort_by (fun a b -> compare a.key b.key) (List.map row (List.range 0 n))
  (by_key, List.sort_by (fun a b -> compare a.name b.name) by_key)

captured : Int ->{IO} (List Int, List String)
let captured n =
  Host.raw_stdout_line "run"
  let last = "n" ++ Int.to_string (n % 11)
  let far = List.sort_by (fun a b -> compare (a * n % 97) (b * n % 97)) (mixed n)
  let names = List.map (fun i -> (row i).name) (List.range 0 n)
  (far, List.sort_by (fun a b -> if a == last then LT else if b == last then GT else compare a b) names)

shared : Int ->{IO} (List Row, List Row, List Row)
let shared n =
  Host.raw_stdout_line "run"
  let items = List.map row (List.range 0 n)
  let there = List.sort_by (fun a b -> compare a.name b.name) items
  let back = List.sort_by (fun a b -> compare b.name a.name) items
  (items, there, back)

parts : Int ->{IO} (List Int, List Int, List Int)
let parts n =
  Host.raw_stdout_line "run"
  let items = mixed (n + 5)
  let up = fun a b -> compare a b
  (List.sort_by up (List.drop 3 items), List.sort_by up (List.take n items), items)

// functions that order nothing: what they are called with shows in the result
disordered : Int ->{IO} (List Int, List Int, List Int, List Int)
let disordered n =
  Host.raw_stdout_line "run"
  let items = List.range 0 n
  let less = List.sort_by (fun _ _ -> LT) items
  let more = List.sort_by (fun _ _ -> GT) items
  let same = List.sort_by (fun _ _ -> EQ) items
  (less, more, same, List.sort_by (fun a b -> if (a * 7 + b * 3 + a * b) % 5 < 2 then LT else GT) items)

chosen : Int ->{IO} (List Int, List Int)
let chosen n =
  Host.raw_stdout_line "run"
  let order = fun again ->
    if (n + again) % 2 == 0 then fun a b -> compare a b
    else fun a b -> compare (b + again) (a + again)
  (List.sort_by (order 0) (mixed n), List.sort_by (order 1) (mixed n))

twice : Int ->{IO} List (List Int)
let twice n =
  Host.raw_stdout_line "run"
  let first = fun items -> match items with | [] -> -1 | [x, ..._] -> x
  let lists = List.map (fun i -> List.sort_by (fun a b -> compare b a) (mixed (i % 20))) (List.range 0 n)
  List.sort_by (fun a b -> compare (first a) (first b)) lists

in_order : Int ->{IO} (List Int, List Int)
let in_order n =
  Host.raw_stdout_line "run"
  let up = List.range 0 n
  (List.sort_by (fun a b -> compare a b) up, List.sort_by (fun a b -> compare b a) up)

// native code cannot tell which function this is
// numbers that are not equal to themselves come last
scalars : Int ->{IO} (List (Float, Int), List (Bool, Int), List Float)
let scalars n =
  Host.raw_stdout_line "run"
  let nan = 0.0 / 0.0
  let float = fun i ->
    match i % 7 with
    | 0 -> nan
    | 1 -> 0.0
    | 2 -> -0.0
    | 3 -> -1.0 / 0.0
    | _ -> Int.to_float (i * 7919 % 101 - 50) / 3.0
  let floats = List.map (fun i -> (float i, i)) (List.range 0 n)
  let flags = List.map (fun i -> (i * 7 % 3 == 0, i)) (List.range 0 n)
  let by_float = fun (a, i) (b, k) ->
    match compare a b with
    | EQ -> compare k i
    | order -> order
  (List.sort_by by_float floats, List.sort_by (fun (a, _) (b, _) -> compare a b) flags, List.sort_by (fun a b -> compare a b) (List.map (fun (x, _) -> x) floats))

by : Int -> Int -> Int -> Ordering
let by k =
  let m = k * 2 + 1
  fun a ->
    let x = a * m % 89
    fun b -> compare x (b * m % 89)

unknown : Int ->{IO} List Int
let unknown n =
  Host.raw_stdout_line "run"
  List.sort_by (by n) (mixed n)

// native code does not cover the first branch
heavy : Int -> Int
let heavy x =
  if x == 13 then
    match BigInt.from_number 1.5 with
    | None -> x
    | Some _ -> 1
  else
    x

uncovered : Int ->{IO} List Int
let uncovered n =
  Host.raw_stdout_line "run"
  List.sort_by (fun a b -> compare (heavy a) (heavy b)) (mixed n)

long : Int ->{IO} Int
let long n =
  Host.raw_stdout_line "run"
  let sorted = List.sort_by (fun a b -> compare a.name b.name) (List.map row (List.range 0 (n * 1000)))
  List.fold_left (fun a r -> (a * 31 + r.id) % 1000003) 0 sorted
"#;

/// The functions whose sorts native code does from the first item to the last.
const COVERED: [&str; 10] = [
    "numbers",
    "rows",
    "captured",
    "shared",
    "parts",
    "disordered",
    "chosen",
    "twice",
    "in_order",
    "scalars",
];

const OTHERS: [&str; 2] = ["unknown", "uncovered"];

/// Around the lengths where a run is full and where a merge has one run left over.
const LENGTHS: [i32; 10] = [0, 1, 2, 15, 16, 17, 32, 33, 49, 100];

fn program() -> &'static Program {
    static PROGRAM: OnceLock<Program> = OnceLock::new();
    PROGRAM.get_or_init(|| {
        let entries: Vec<_> = (COVERED.into_iter().chain(OTHERS).chain(["long"]))
            .map(|function| Name::new(MODULE, function))
            .collect();
        lower_source(SRC, &entries)
    })
}

#[test]
fn a_sort_gives_the_same_list_in_native_code() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in COVERED {
        for n in LENGTHS {
            let counters = run_program(program(), MODULE, &mut Heap::new(), function, n);
            let left = counters.region_bailouts_of(RegionBailoutKind::Left);
            assert_eq!(left, 0, "{function} {n}: {counters:?}");
        }
    }
}

#[test]
fn a_sort_that_native_code_cannot_do_is_left_to_the_interpreter() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in OTHERS {
        for n in LENGTHS {
            run_program(program(), MODULE, &mut Heap::new(), function, n);
        }
    }
}

#[test]
fn a_sort_can_end_at_any_comparison() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in COVERED.into_iter().chain(OTHERS) {
        let case = Case::new(program(), MODULE, function, 35);
        for hook in [
            RegionBailoutHook::ForceBeforeCall(RegionBailoutKind::Guard),
            RegionBailoutHook::ForceWasmGuard,
            RegionBailoutHook::ForceWasmTrap,
        ] {
            case.run(&mut Heap::new(), hook);
        }
        for fuel in (1..=60).chain((70..600).step_by(37)) {
            case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
        }
    }
}

#[test]
fn a_long_list_is_sorted_without_the_interpreter() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let case = Case::new(program(), MODULE, "long", 5);
    let counters = case.run(&mut Heap::new(), RegionBailoutHook::None);
    assert_eq!(counters.region_bailouts, 0, "{counters:?}");
    assert!(counters.instructions_dispatched < 200, "{counters:?}");
}
