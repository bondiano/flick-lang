//! Regions over the heap compare values of any type.

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::{Heap, Value};

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::{
    lower_source, run_engine_rendered, run_native_prepared_rendered,
};

const SRC: &str = r#"
module Regions.Equality exposing (values, long_chains)

import Float
import Host
import Int
import List

type Shape = Dot | Line Int | Box { w : Int; label : String } | Many (List Shape)

type Chain = End | Link Int Chain

shape : Int -> Shape
let rec shape n =
  match n % 6 with
  | 0 -> Dot
  | 1 -> Line (n / 6)
  | 2 -> Box { w = n / 6; label = "b" ++ Int.to_string (n % 4) }
  | 3 -> Many []
  | 4 -> Many [shape (n / 2), Dot]
  | _ -> Many (List.drop 1 [Dot, shape (n / 2), Dot])

float : Int -> Float
let float n = match n % 4 with
  | 0 -> 0.0
  | 1 -> -0.0
  | 2 -> Float.nan
  | _ -> 1.5

answers : Int -> Int -> List Bool -> List Bool
let rec answers a b acc =
  if a <= 0 then acc
  else if b <= 0 then answers (a - 1) 13 acc
  else
    let same = shape a == shape b
    let wrapped = (Some (shape a), [a % 3], "x") != (Some (shape b), [b % 3], "x")
    let floats = [float a, 1.0] == [float b, 1.0]
    let records = { x = a % 2; y = [shape b] } == { x = b % 2; y = [shape a] }
    answers a (b - 1) (acc ++ [same, wrapped, floats, records])

chain : Int -> Chain -> Chain
let rec chain n rest = if n <= 0 then rest else chain (n - 1) (Link n rest)

values : Int ->{IO} (List Bool, Bool)
let values n =
  let given = [Line n, Dot, Box { w = n; label = "b" }]
  Host.raw_stdout_line "run"
  (answers (n * 4) 13 [], given == [Line n, Dot, Box { w = n; label = "b" }])

// longer than any stack of calls
compare : Int -> List Bool -> List Bool
let rec compare n acc =
  if n <= 0 then acc
  else
    let one = chain 50000 (Link n End)
    let other = chain 50000 (Link (n % 2) End)
    compare (n - 1) (acc ++ [one == other])

long_chains : Int ->{IO} List Bool
let long_chains n =
  Host.raw_stdout_line "run"
  compare n []
"#;

#[test]
fn values_are_compared_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let module = "Regions.Equality";
    let functions = ["values", "long_chains"];
    let program = lower_source(SRC, &functions.map(|function| Name::new(module, function)));
    for function in functions {
        for n in 1..=3 {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}

const DEEP: &str = r#"
module Regions.Deep exposing (chains, trees, ordered, moved, answered)

import Host
import List

type Chain = End | Link Int Chain
  deriving Eq, Ord, Hash

type Tree = Tree { left : Option Tree; right : List Tree }

chain : Int -> Chain -> Chain
let rec chain n rest = if n <= 0 then rest else chain (n - 1) (Link n rest)

tree : Int -> Tree -> Tree
let rec tree n rest =
  if n <= 0 then rest
  else if n % 2 == 0 then tree (n - 1) (Tree { left = Some rest; right = [] })
  else tree (n - 1) (Tree { left = None; right = [rest, rest] })

leaf : Int -> Tree
let leaf n = Tree { left = None; right = List.repeat n (Tree { left = None; right = [] }) }

// the interpreter runs what calls the host
chains : Int ->{IO} List Bool
let chains n =
  Host.raw_stdout_line "run"
  let one = chain n End
  let other = chain n (Link 1 End)
  [one == chain n End, one == other, one != other, (one, "a") == (chain n End, "a")]

trees : Int ->{IO} List Bool
let trees n =
  Host.raw_stdout_line "run"
  [tree n (leaf 1) == tree n (leaf 1), tree n (leaf 1) == tree n (leaf 2)]

ordered : Int ->{IO} List Bool
let ordered n =
  Host.raw_stdout_line "run"
  let one = chain n End
  let other = chain n (Link 1 End)
  [one < other, other < one, compare one one == EQ, hash one == hash (chain n End)]

moved : Int ->{IO} List Bool
let moved n =
  Host.raw_stdout_line "run"
  let one = chain n End
  let turned = List.rotate 1 [one, Link 0 one]
  [turned == [Link 0 one, one], turned == [one, one]]

answered : Int ->{IO} (Chain, Tree)
let answered n =
  Host.raw_stdout_line "run"
  (chain n End, tree n (leaf 1))
"#;

#[test]
fn values_nested_deeper_than_the_stack_are_compared_and_copied() {
    const LINKS: i32 = 20_000;
    const FUEL: u64 = 200_000_000;
    let expected = [
        ("chains", "[true, false, true, true]"),
        ("trees", "[true, false]"),
        ("ordered", "[true, false, true, true]"),
        ("moved", "[true, false]"),
        ("answered", "(\n  Link\n    1\n    (Link\n      2\n"),
    ];
    let names = expected.map(|(function, _)| Name::new("Regions.Deep", function));
    let program = lower_source(DEEP, &names);
    for (entry, (function, expected)) in names.iter().zip(expected) {
        let args = || vec![Value::Int(LINKS)];
        let (value, out) = run_engine_rendered(&program, entry, args(), FUEL);
        assert!(value.starts_with(expected), "{function}: {value}");
        assert_eq!(out, "run\n", "{function}");
        let prepared = native::prepare(&program, entry).expect("prepare");
        let (native, out, _) =
            run_native_prepared_rendered(&prepared, args(), FUEL, RegionBailoutHook::None);
        assert_eq!((native, out.as_str()), (value, "run\n"), "{function}");
    }
}
