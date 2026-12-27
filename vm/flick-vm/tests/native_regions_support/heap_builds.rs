//! Regions over the heap take parts of lists and make lists without a closure.

use std::slice;

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, RegionBailoutHook, RegionBailoutKind};
use flick_vm::reference::{Error, Heap, HostMode, ProgramOutcome, Value};

use super::heap_objects::{Case, is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Builds exposing (parted, reversed, replaced, shared, filled, joined, paired, counted, searched, starved)

import Host
import List
import String

type alias Item = { at : Int; name : String }

items : Int -> List Item -> List Item
let rec items n acc =
  if n <= 0 then acc else items (n - 1) (acc ++ [{ at = n; name = "item \{n}" }])

// every bound from before the start to after the end
parts : Int -> List Item -> List (List Item) -> List (List Item)
let rec parts n xs acc =
  if n > 6 then acc
  else
    parts (n + 1) xs
      (acc
        ++ [List.take n xs, List.drop n xs, List.take_right n xs, List.drop_right n xs]
        ++ [List.slice n 3 xs, List.slice 1 n xs, List.slice n (n + 2) xs])

// parts of parts
shrink : List Item -> Int -> Int
let rec shrink xs acc =
  match xs with
  | [] -> acc
  | [first, ..._] ->
    let inner = List.drop_right 1 (List.drop 1 xs)
    shrink (List.take 40 inner) (acc * 3 % 1009 + first.at + List.length inner)

turn : Int -> List Item -> List Item
let rec turn n xs =
  if n <= 0 then xs else turn (n - 1) (List.reverse (List.drop 1 xs ++ List.take 1 xs))

change : Int -> List Item -> List Item
let rec change n xs =
  if n < -2 then xs else change (n - 1) (List.set n { at = n * 100; name = "new" } xs)

// some other value, or a part of the list, still has the items
share : Int -> List Item -> List (List Item) -> List (List Item)
let rec share n xs acc =
  if n < -2 then acc
  else
    let new = { at = n * 10; name = "new \{n}" }
    let part = List.set n new (List.drop 1 xs)
    let next = List.set (n + 1) new xs
    let again = List.set n { ...new; at = n } next
    share (n - 1) again (acc ++ [part, List.set 0 new next, xs])

fill : Int -> List Int -> List Int
let rec fill at xs =
  if at < 0 then xs else fill (at - 1) (List.set at (at * 7 % 1000) xs)

join : Int -> List (List Item) -> List Item
let rec join n xss =
  if n <= 0 then List.concat xss else join (n - 1) (xss ++ [List.concat xss, List.take n (List.concat xss)])

pair : Int -> List Item -> List (Item, Int)
let rec pair n xs =
  if n <= 0 then List.zip xs (List.range 0 100)
  else
    let (left, right) = List.unzip (List.zip xs (List.range n 5))
    pair (n - 1) (left ++ List.take (List.length right) xs)

count : Int -> List Int -> List Int
let rec count n acc =
  if n < -3 then acc else count (n - 1) (acc ++ List.range (-2) n ++ List.repeat n n)

search : List String -> List String -> List (Bool, Bool)
let rec search parts acc =
  match parts with
  | [] -> List.map (fun text -> (String.contains "1" text, String.starts_with "é" text)) acc
  | [part, ...rest] ->
    let word = "écran " ++ part
    let found = String.contains part word && String.starts_with "écr" word
    search rest (if found && not (String.starts_with part word) then acc ++ [word, part] else acc)

parted : Int ->{IO} (List (List Item), Int)
let parted n =
  Host.raw_stdout_line "run"
  (parts (-6) (items 5 []) [], shrink (items (n * n) []) 1)

reversed : Int ->{IO} (List Item, List Item)
let reversed n =
  Host.raw_stdout_line "run"
  (turn n (items 7 []), turn 3 [])

replaced : Int ->{IO} (List Item, List Item)
let replaced n =
  let xs = items 5 []
  Host.raw_stdout_line "run"
  (change n xs, xs)

shared : Int ->{IO} List (List Item)
let shared n =
  Host.raw_stdout_line "run"
  share n (items 5 []) []

filled : Int ->{IO} Int
let filled n =
  Host.raw_stdout_line "run"
  let size = n * 750
  List.fold_left (fun a x -> (a * 3 + x) % 1009) 0 (fill size (List.range 0 size))

joined : Int ->{IO} (List Item, List Item)
let joined n =
  Host.raw_stdout_line "run"
  (join 3 [items n [], [], items 2 []], join 2 [])

paired : Int ->{IO} List (Item, Int)
let paired n =
  Host.raw_stdout_line "run"
  pair n (items 4 [])

counted : Int ->{IO} List Int
let counted n =
  Host.raw_stdout_line "run"
  count n []

searched : Int ->{IO} List (Bool, Bool)
let searched n =
  Host.raw_stdout_line "run"
  search ["", "é", "\{n}", "ran", "écran", "🙂"] []

// more items than the fuel pays for
starved : Int ->{IO} Int
let starved n =
  Host.raw_stdout_line "run"
  List.length (count 3 []) + List.length (List.repeat (n * 1000000000) 1)
"#;

const FUNCTIONS: [&str; 9] = [
    "parted", "reversed", "replaced", "shared", "filled", "joined", "paired", "counted", "searched",
];

#[test]
fn lists_are_made_and_cut_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let module = "Regions.Builds";
    let program = lower_source(SRC, &FUNCTIONS.map(|function| Name::new(module, function)));
    for function in FUNCTIONS {
        for n in [4, 0, -9] {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}

#[test]
fn a_long_list_takes_the_fuel_of_its_items() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let entry = Name::new("Regions.Builds", "starved");
    let program = lower_source(SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let mut heap = Heap::new();
    let run = native::execute_prepared_with_region_hook(
        &mut heap,
        &prepared,
        vec![Value::Int(1)],
        1_000_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    assert!(
        matches!(run.report.outcome, ProgramOutcome::Fault(Error::OutOfFuel)),
        "{:?}",
        run.report.outcome
    );
    heap.finish().expect("no leaks");
}

#[test]
fn a_list_that_nothing_else_has_is_not_copied() {
    let entry = Name::new("Regions.Builds", "filled");
    let program = lower_source(SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let interpreted = RegionBailoutHook::ForceBeforeCall(RegionBailoutKind::Guard);
    for hook in [RegionBailoutHook::None, interpreted] {
        let mut heap = Heap::new();
        // a copy of 3,000 items for each of them would take 9,000,000
        let run = native::execute_prepared_with_region_hook(
            &mut heap,
            &prepared,
            vec![Value::Int(4)],
            500_000,
            HostMode::Deterministic,
            hook,
        );
        assert!(
            matches!(run.report.outcome, ProgramOutcome::Returned(_)),
            "{hook:?}: {:?}",
            run.report.outcome
        );
        heap.finish().expect("no leaks");
    }
}

/// A copy that runs out of fuel has changed nothing, although setting an item in
/// place would have.
#[test]
fn a_copied_list_does_not_start_the_call_again() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let src = r#"
module Regions.Copied exposing (copied)
import Host
import List
go : Int -> List Int -> Int -> Int
let rec go n xs acc =
  if n <= 0 then acc
  else go (n - 1) xs (acc + List.length (List.set (n % 100) n xs) + List.length xs)
copied : Int ->{IO} Int
let copied n =
  Host.raw_stdout_line "run"
  go n (List.range 0 100) 0
"#;
    let program = lower_source(src, &[Name::new("Regions.Copied", "copied")]);
    let case = Case::new(&program, "Regions.Copied", "copied", 200);
    for fuel in 1_000..1_110 {
        let parts = case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
        assert!(parts.region_bailouts_of(RegionBailoutKind::Left) >= 1);
        assert_eq!(
            parts.region_bailouts_of(RegionBailoutKind::Guard),
            0,
            "{fuel}: {parts:?}"
        );
    }
}
