//! Functions given to `List` functions of an interpreted function: sorts, which are
//! native as a whole, and what the interpreter repeats because native code does not
//! cover one of the calls.

use std::sync::OnceLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::Heap;

use super::heap_objects::{Case, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Callbacks";

const SRC: &str = r#"
module Regions.Callbacks exposing (folded, sorted, looked_for, joined, raised, within, mapped, long, passes)

import BigInt
import Fail
import Host
import Int
import List
import String

type error Bad = Bad (List Int)

type alias Row = { id : Int; name : String }

// native code does not cover its first branch
same : Int -> Int
let same x =
  if x == 2 then
    match BigInt.from_number 1.5 with
    | None -> x
    | Some _ -> 1
  else
    x

row : Int -> Row
let row id = { id = id; name = "n" ++ Int.to_string (id * 7 % 5) }

folded : Int ->{IO} (Int, List Int, Int)
let folded n =
  Host.raw_stdout_line "run"
  let items = List.range 0 n
  let (sum, seen) = List.fold_left (fun (sum, seen) x -> (sum * 3 + same x + n, seen ++ [sum])) (1, []) items
  (sum, seen, List.fold_right (fun x a -> (a * 5 + same x) % 1009) 7 items)

sorted : Int ->{IO} (List String, List Int)
let sorted n =
  Host.raw_stdout_line "run"
  let rows = List.map row (List.range 0 n)
  let by_name = List.sort_by (fun a b -> if a.name == b.name then compare b.id a.id else compare a.name b.name) rows
  let far = List.sort_by (fun a b -> compare ((a.id - n) * (a.id - 3)) ((b.id - n) * (b.id - 3))) by_name
  (List.map .name by_name, List.map .id far)

looked_for : Int ->{IO} (Option Row, Bool, Bool)
let looked_for n =
  Host.raw_stdout_line "run"
  let rows = List.map row (List.range 0 n)
  let found = List.find (fun r -> same r.id * r.id > n && r.name != "n1") rows
  (found, List.any (fun r -> same r.id > n * 2) rows, List.all (fun r -> same r.id < n + 1) rows)

joined : Int ->{IO} (List Int, List Int)
let joined n =
  Host.raw_stdout_line "run"
  let items = List.range 0 n
  (List.flat_map (fun x -> [same x, n, x * n]) items, List.filter (fun x -> (same x + n) % 3 != 1) items)

checked : List Int -> Int -> Int ->{; Bad} Int
let checked seen sum x = if x > 3 then Fail.fail (Bad (seen ++ [sum])) else sum + same x

raised : Int ->{IO} (Int, List Int)
let raised n =
  Host.raw_stdout_line "run"
  try (List.fold_left (checked [n]) 0 (List.range 0 n), []) with
  | Bad items -> (0, items)

within : Int ->{IO} Int
let within n =
  Host.raw_stdout_line "run"
  let items = List.range 0 n
  List.fold_left (fun a x -> List.fold_left (fun b y -> (b * 7 + same y * x) % 1009) a items) n items

renamed : Int -> List Row -> List Row
let renamed n rows = List.map (fun r -> { ...r; id = same r.id * 3 + n }) rows

// lists that nothing else has, that something else has too, and parts of one
remapped : Int -> (List Row, List Row, List Row, List (List Int), List Int)
let remapped n =
  let rows = List.map row (List.range 0 n)
  let own = renamed 1 (renamed n rows)
  let both = List.append own (renamed 2 (List.drop 1 own))
  let part = renamed 3 (List.take 2 (renamed 4 own))
  let nested = List.map (fun x -> List.map (fun y -> same y + x) (List.range 0 x)) (List.range 0 n)
  (rows, both, part, nested, List.map_indexed (fun i r -> i * r.id) (renamed 5 both))

mapped : Int ->{IO} (List Row, List Row, List Row, List (List Int), List Int)
let mapped n =
  Host.raw_stdout_line "run"
  remapped n

type alias Wide = { a : Int; b : Int; c : Int; d : Int; e : Int; f : Int; g : Int; h : Int }

// native code goes from the first list to the last without a way out
passed : Int -> Int -> List Wide
let rec passed again count =
  let wide i = { a = i; b = count; c = i; d = count; e = i; f = count; g = i; h = count }
  if again > 0 then passed (again - 1) count
  else gone count (List.map wide (List.range 0 1000))

gone : Int -> List Wide -> List Wide
let rec gone k rows = if k == 0 then rows else gone (k - 1) (List.map (fun r -> { ...r; a = r.a + 1 }) rows)

passes : Int ->{IO} Int
let passes n =
  Host.raw_stdout_line "run"
  List.fold_left (fun a r -> (a * 7 + r.a) % 1009) 0 (passed 3 n)

long : Int ->{IO} Int
let long n =
  Host.raw_stdout_line "run"
  List.fold_left (fun a x -> (a * 31 + same x * n + a / 7) % 1000003) 0 (List.range 0 20000)
"#;

const FUNCTIONS: [&str; 7] = [
    "folded",
    "sorted",
    "looked_for",
    "joined",
    "raised",
    "within",
    "mapped",
];

fn program() -> &'static Program {
    static PROGRAM: OnceLock<Program> = OnceLock::new();
    PROGRAM.get_or_init(|| {
        let entries: Vec<_> = (FUNCTIONS.into_iter().chain(["long", "passes"]))
            .map(|function| Name::new(MODULE, function))
            .collect();
        lower_source(SRC, &entries)
    })
}

#[test]
fn callbacks_of_an_interpreted_function_are_native() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in FUNCTIONS {
        for n in [9, 3, 1, 0] {
            let counters = run_program(program(), MODULE, &mut Heap::new(), function, n);
            let left = counters.region_bailouts_of(RegionBailoutKind::Left);
            // only the calls with a 2 in them are left
            let is_left = n > 2 && function != "sorted";
            assert_eq!(left > 0, is_left, "{function} {n}: {counters:?}");
            // a sort is one call, the others are one for each item
            let calls = if function == "sorted" { 2 } else { 10 };
            assert!(
                n < 9 || counters.region_completed >= calls,
                "{function} {n}: {counters:?}"
            );
        }
    }
}

#[test]
fn a_callback_goes_on_in_the_interpreter() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in FUNCTIONS {
        let case = Case::new(program(), MODULE, function, 9);
        for hook in [
            RegionBailoutHook::ForceBeforeCall(RegionBailoutKind::Guard),
            RegionBailoutHook::ForceWasmGuard,
            RegionBailoutHook::ForceWasmTrap,
        ] {
            case.run(&mut Heap::new(), hook);
        }
        for fuel in 1..=60 {
            case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
        }
    }
}

#[test]
fn a_long_list_is_gone_through_without_frames() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let counters = run_program(program(), MODULE, &mut Heap::new(), "long", 2);
    assert!(counters.region_completed >= 10_000, "{counters:?}");
    assert!(counters.instructions_dispatched < 100_000, "{counters:?}");
}

#[test]
fn a_map_changes_a_list_that_nothing_else_has() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let words =
        |passes| run_program(program(), MODULE, &mut Heap::new(), "passes", passes).heap_words;
    // copies would take turns in two places, and the last of an odd number of
    // passes is in the second one
    assert_eq!(words(21), words(0));
}
