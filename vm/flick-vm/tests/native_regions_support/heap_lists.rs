//! Regions over the heap join lists.

use flick_core::ir::memory::Name;
use flick_vm::engine::native;
use flick_vm::reference::Heap;

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Lists exposing (grown, prepended, shared, viewed, nested)

import Host
import List

type Tree = Leaf Int | Fork Tree Tree

type alias Point = { x : Int; y : Int }

// one item at a time, through every size of a block
grow : Int -> Int -> List Int -> List Int
let rec grow n step items =
  if n <= 0 then items else grow (n - 1) step (items ++ [n * step])

prepend : Int -> List Point -> List Point
let rec prepend n items =
  if n <= 0 then items else prepend (n - 1) ([{ x = n; y = 1 }] ++ items)

leaves : Tree -> List Int
let rec leaves tree =
  match tree with
  | Leaf value -> [value]
  | Fork left right -> leaves left ++ leaves right

tree : Int -> Tree
let rec tree n = if n <= 0 then Leaf n else Fork (tree (n - 1)) (Fork (Leaf n) (tree (n - 2)))

// both results have the list they grew from
twice : Int -> List Int -> (List Int, List Int, List Int)
let rec twice turns items =
  if turns > 0 then twice (turns - 1) (items ++ [turns])
  else (items ++ [1], items ++ items, items)

rest : Int -> List Int -> List Int -> List Int
let rec rest turns items acc =
  match items with
  | [first, ...others] ->
    if turns <= 0 then others ++ acc ++ others else rest (turns - 1) others (acc ++ others ++ [first])
  | [] -> acc ++ items

grown : Int ->{IO} (List Int, List Int, Int)
let grown n =
  Host.raw_stdout_line "run"
  (grow (n * n * 10) n [], grow 3 1 [n], List.length (grow 2000 1 []))

prepended : Int ->{IO} (List Point, List Point)
let prepended n =
  let last = [{ x = n; y = n }]
  Host.raw_stdout_line "run"
  (prepend (n * 7) last, prepend 1 [])

shared : Int ->{IO} ((List Int, List Int, List Int), (List Int, List Int, List Int))
let shared n =
  let items = [n, 2, 3]
  Host.raw_stdout_line "run"
  (twice n items, twice 20 items)

viewed : Int ->{IO} (List Int, List Int, List Int)
let viewed n =
  let items = [n, 2, 3, 4, 5]
  Host.raw_stdout_line "run"
  (rest n items [], rest 1 [n] items, rest 9 [n, 1] [])

nested : Int ->{IO} List Int
let nested n =
  Host.raw_stdout_line "run"
  leaves (tree (n * 2))
"#;

#[test]
fn lists_are_joined_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let module = "Regions.Lists";
    let functions = ["grown", "prepended", "shared", "viewed", "nested"];
    let program = lower_source(SRC, &functions.map(|function| Name::new(module, function)));
    for function in functions {
        for n in 1..=4 {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}
