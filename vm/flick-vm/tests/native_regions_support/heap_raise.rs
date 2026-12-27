//! Regions over the heap raise typed errors and catch them.

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::{self, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::session::render_value;

use super::heap_objects::{is_in_place, is_in_place_and_leaves, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Raise";

const SRC: &str = r#"
module Regions.Raise exposing (caught, passed, given, stopped, turned, applied, thrown, mapped, failed)

import Fail
import Host
import Int
import List

type error Low = Low (List Int)
type error High = High String Int
type error Odd = Odd

type alias Row = { name : String; items : List Int }

check : Int -> Row ->{; Low, High} Row
let check limit row =
  let total = List.fold_left (+) 0 row.items
  if total < 0 then
    Fail.fail (Low (row.items ++ [total]))
  else if total > limit then
    Fail.fail (High (row.name ++ "!") total)
  else
    { ...row; items = row.items ++ [total] }

row : Int -> Row
let row n = { name = "row" ++ Int.to_string n; items = [n, n * 3 - 20, 1] }

// what `kept` holds is dropped when an error leaves
wrap : Int -> Int ->{; Low, High} (List Row, Row)
let wrap limit n =
  let kept = [row (n + 1), row (n + 2)]
  let checked = check limit (row n)
  (kept, checked)

recover : Int -> Int -> List String -> List String
let rec recover limit n acc =
  if n <= 0 then
    acc
  else
    let text = try
        let (kept, checked) = wrap limit n
        checked.name ++ Int.to_string (List.length kept)
      with
      | Low items -> "low" ++ Int.to_string (List.length items)
      | High name total -> name ++ Int.to_string total
    recover limit (n - 1) (acc ++ [text])

inner : Int -> Int ->{; Low} (Int, String)
let inner limit n =
  let kept = "kept" ++ Int.to_string n
  let found = try List.length (check limit (row n)).items with
    | High _ total -> 0 - total
  (found, kept)

outer : Int -> Int -> List (Int, String) -> List (Int, String)
let rec outer limit n acc =
  if n <= 0 then
    acc
  else
    let found = try inner limit n with
      | Low items -> (List.length items, "low")
    outer limit (n - 1) (acc ++ [found])

type error Bad = Bad String

parse : Int -> Result Bad Int
let parse n = if n % 3 == 0 then Err (Bad ("bad" ++ Int.to_string n)) else Ok (n * 2)

read : Int ->{; Bad} Int
let read n =
  let value = from_result (parse n)
  value + 1

sum : Int -> Int -> String -> (Int, String)
let rec sum n total texts =
  if n <= 0 then
    (total, texts)
  else
    let (more, text) = try (read n, "") with
      | Bad text -> (1, text)
    sum (n - 1) (total + more) (texts ++ text)

find : Int -> List Row -> (Int, List String)
let find limit rows =
  let mut names = []
  let mut at = 0
  for item <- rows do
    let name = try
        let checked = check limit item
        if at == 5 then break
        checked.name
      with
      | Low _ -> continue
      | High name _ -> name
    names ++= [name]
    at += 1
  (at, names)

search : Int -> List Row ->{; Odd} List Int
let search n rows =
  let mut seen = [n]
  let mut at = 0
  while at < 100 do
    for item <- rows do
      let kept = item.items
      at += 1
      seen = seen ++ [at]
      if List.length seen > n + 3 then Fail.fail Odd
      seen = seen ++ [List.length kept]
  seen

turns : Int -> List Row -> Int -> Int
let rec turns n rows acc =
  if n <= 0 then
    acc
  else
    let found = try List.length (search n rows) with
      | Odd -> 100
    turns (n - 1) rows (acc + found)

use_it : (Int ->{; e} Int) -> Int ->{; e} List Int
let use_it f n =
  let kept = [n, n + 1]
  let given = f n
  kept ++ [given]

odd : Int ->{; Odd} Int
let odd n = if n % 2 == 1 then Fail.fail Odd else n / 2

apply_all : Int -> List Int -> List Int
let rec apply_all n acc =
  if n <= 0 then
    acc
  else
    let some = try use_it odd n with
      | Odd -> use_it (* 2) n
    apply_all (n - 1) (acc ++ some)

rows : Int -> List Row
let rows n = List.map row (List.range 1 n)

caught : Int ->{IO} List String
let caught n =
  Host.raw_stdout_line "run"
  recover (n * 8) (n * 3) []

passed : Int ->{IO} List (Int, String)
let passed n =
  Host.raw_stdout_line "run"
  outer (n * 5) (n * 3) []

given : Int ->{IO} (Int, String)
let given n =
  Host.raw_stdout_line "run"
  sum (n * 4) 0 ""

stopped : Int ->{IO} (Int, List String)
let stopped n =
  let items = rows (n * 4)
  Host.raw_stdout_line "run"
  find (n * 8) items

turned : Int ->{IO} Int
let turned n =
  let items = rows (n * 2)
  Host.raw_stdout_line "run"
  turns n items 0

applied : Int ->{IO} List Int
let applied n =
  Host.raw_stdout_line "run"
  apply_all n []

// the error leaves the region, and the interpreter catches it
thrown : Int ->{IO} (String, String)
let thrown n =
  let name = "n" ++ Int.to_string n
  let once = fun limit ->
    try
      Host.raw_stdout_line name
      let (kept, checked) = wrap limit n
      Host.raw_stdout_line checked.name
      Int.to_string (List.length kept)
    with
    | Low items -> "low" ++ Int.to_string (List.length items)
    | High text total -> text ++ Int.to_string total
  (once 4, once 1000)

mapped : Int ->{IO} List Int
let mapped n =
  Host.raw_stdout_line "run"
  try List.map odd (List.range 1 n) with
  | Odd -> [n]

failed : Int ->{IO; High, Low} (List Row, Row)
let failed n =
  Host.raw_stdout_line "run"
  wrap 4 n
"#;

fn program(functions: &[&str]) -> Program {
    let entries: Vec<_> = functions.iter().map(|it| Name::new(MODULE, it)).collect();
    lower_source(SRC, &entries)
}

#[test]
fn errors_are_raised_and_caught_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let functions = [
        "caught", "passed", "given", "stopped", "turned", "applied", "thrown", "mapped",
    ];
    let program = program(&functions);
    for function in functions {
        for n in [3, 8, 15] {
            let counters = run_program(&program, MODULE, &mut Heap::new(), function, n);
            // to print the name of the checked row
            let leaves = u64::from(function == "thrown");
            assert!(
                is_in_place_and_leaves(&counters, leaves),
                "{function} {n}: {counters:?}"
            );
        }
    }
}

#[test]
fn an_error_nothing_catches_ends_the_program() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = program(&["failed"]);
    let entry = Name::new(MODULE, "failed");
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let raised = |heap: &mut Heap, outcome| {
        let ProgramOutcome::Raised(error) = outcome else {
            panic!("{outcome:?}");
        };
        let rendered = render_value(heap, &error).expect("render");
        heap.drop_value(error).expect("drop");
        heap.finish().expect("no leaks");
        rendered
    };
    let mut heap = Heap::new();
    let args = vec![Value::Int(9)];
    let report = reference::execute_program_outcome(&mut heap, &program, &entry, args, 100_000);
    let expected = (raised(&mut heap, report.outcome), report.stdout);
    let mut heap = Heap::new();
    let run = native::execute_prepared_with_region_hook(
        &mut heap,
        &prepared,
        vec![Value::Int(9)],
        100_000,
        HostMode::Deterministic,
        RegionBailoutHook::None,
    );
    assert!(is_in_place(&run.counters), "{:?}", run.counters);
    let error = raised(&mut heap, run.report.outcome);
    assert_eq!((error, run.report.stdout), expected);
}
