//! Regions over the heap read and write cells, also those older than the call.

use flick_core::ir::memory::Name;
use flick_vm::engine::native;
use flick_vm::reference::Heap;

use super::heap_objects::{is_in_place, is_in_place_and_leaves, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Refs";

const SRC: &str = r#"
module Regions.Refs exposing (counted, pushed, aliased, made, tied, modified, raised, outside, taken, undone, knotted, passing)

import Std.Base exposing (into)
import BigInt
import Fail
import Host
import Int
import List
import Ref
import String

type error Odd = Odd Int

// an older cell with a number, written many times in a call
count : Ref Int -> Int ->{State} Int
let rec count total n =
  if n <= 0 then
    Ref.get total
  else
    Ref.set total (Ref.get total + n)
    count total (n - 1)

counted : Int ->{IO, State} (Int, Int)
let counted n =
  let total = Ref.make 7
  Host.raw_stdout_line "run"
  let one = count total (n * 3)
  Host.raw_stdout_line "again"
  (one, count total n)

// the older cell keeps objects of the call, and drops most of them again
push : Ref (List String) -> Int ->{State} Unit
let rec push texts n =
  if n > 0 then
    let text = "text" ++ Int.to_string n
    Ref.set texts (Ref.get texts ++ [text])
    if n % 5 == 0 then Ref.set texts [text]
    push texts (n - 1)

pushed : Int ->{IO, State} (List String, List String)
let pushed n =
  let first = "first" ++ Int.to_string n
  let texts = Ref.make [first]
  Host.raw_stdout_line "run"
  push texts n
  let some = Ref.get texts
  Host.raw_stdout_line "again"
  push texts (n + 1)
  (some, Ref.get texts)

swap : Ref (List Int) -> Ref (List Int) -> Int ->{State} Bool
let rec swap one other n =
  if n <= 0 then
    Ref.same one other
  else
    let kept = Ref.get one
    Ref.set one (Ref.get other ++ [n])
    Ref.set other kept
    swap one other (n - 1)

aliased : Int ->{IO, State} (Bool, Bool, List Int, List Int)
let aliased n =
  let (one, other) = (Ref.make [n], Ref.make [n, n])
  Host.raw_stdout_line "run"
  let apart = swap one other (n * 2)
  let same = swap one one n
  (apart, same, Ref.get one, Ref.get other)

// cells made in the call, some of which stay
make : Int -> List (Ref Int) ->{Alloc, State} List (Ref Int)
let rec make n cells =
  if n <= 0 then
    cells
  else
    let cell = Ref.make n
    let lost = Ref.make cell
    Ref.set (Ref.get lost) (n * 2)
    make (n - 1) (if n % 3 == 0 then cells ++ [cell] else cells)

made : Int ->{IO, State} (Int, List Int)
let made n =
  Host.raw_stdout_line "run"
  let cells = make (n * 3) []
  Host.raw_stdout_line "again"
  let more = make n cells
  for cell <- cells do
    Ref.set cell (Ref.get cell + 1)
  (List.length more, List.map Ref.get more)

type Node = Node Int (Ref (Option Node))

// each node is in a cycle of its own, which only the machine can free
tie : Int -> Int ->{Alloc, State} Int
let rec tie n acc =
  if n <= 0 then
    acc
  else
    let next = Ref.make None
    let node = Node n next
    Ref.set next (Some node)
    let found = match Ref.get next with
      | Some (Node more _) -> more
      | None -> 0
    tie (n - 1) (acc + found)

tied : Int ->{IO, State} Int
let tied n =
  Host.raw_stdout_line "run"
  tie (n * 20) 0

modify : Ref (Int, List Int) -> Int -> Int ->{State} Int
let rec modify state n acc =
  if n <= 0 then
    acc
  else
    let got = Ref.modify state (fun (at, items) -> (at + n, (at + 1, items ++ [n])))
    Ref.update state (fun (at, items) -> (at, List.drop 1 items ++ [acc]))
    modify state (n - 1) (acc + got)

modified : Int ->{IO, State} (Int, (Int, List Int))
let modified n =
  let state = Ref.make (n, [n])
  Host.raw_stdout_line "run"
  let sum = modify state (n * 2) 0
  (sum, Ref.get state)

fail_at : Ref (List Int) -> Int ->{State; Odd} Unit
let rec fail_at seen n =
  Ref.set seen (Ref.get seen ++ [n])
  if n % 7 == 0 then Fail.fail (Odd n)
  fail_at seen (n - 1)

// what was written before the error stays
raised : Int ->{IO, State} (Int, List Int)
let raised n =
  let seen = Ref.make [0]
  let caught = try
      Host.raw_stdout_line "run"
      fail_at seen (n + 1)
      0
    with
    | Odd at -> at
  Host.raw_stdout_line "again"
  let more = try
      fail_at seen (n + 9)
      0
    with
    | Odd at -> at
  (caught + more, Ref.get seen)

// the interpreter has the variables, and the loop inside is native
outside : Int ->{IO} (List Int, Int)
let outside n =
  let mut items = [n]
  let mut total = 0
  for round <- [1, 2, 3] do
    Host.raw_stdout_line "round"
    for item <- List.range 1 n do
      items ++= [item * round]
      total += List.length items
  (items, total)

grow : List Int -> Int ->{; Odd} List Int
let grow items n = if n % 11 == 0 then Fail.fail (Odd n) else items ++ [n]

fill : Int -> Int ->{; Odd} (List Int, Int)
let fill start upto =
  let mut items = [start]
  let mut tries = 0
  while tries < upto do
    tries += 1
    items = grow items (start + tries)
  (items, tries)

// an error leaves while the variable has given its value away
taken : Int ->{IO} (List Int, Int)
let taken n =
  Host.raw_stdout_line "run"
  try fill 1 n with
  | Odd at -> ([at], n)

// the native code gives up after it wrote: `after` has no native code
undo : (Int -> Int) -> Ref (List Int) -> Ref Int -> Int ->{State} Int
let undo after items total n =
  Ref.set total (Ref.get total + 1)
  Ref.set items (Ref.get items ++ [n])
  Ref.set items (Ref.get items ++ [Ref.get total])
  after (Ref.get total) + Ref.get total

digits : Int -> Int
let digits n = String.length (BigInt.to_string (BigInt.gcd 0n (into n * 1000003n)))

undone : Int ->{IO, State} (Int, Int, List Int)
let undone n =
  let (items, total) = (Ref.make [n], Ref.make n)
  Host.raw_stdout_line "run"
  let one = undo digits items total n
  Host.raw_stdout_line "again"
  let two = undo digits items total (n + 1)
  (one, two, Ref.get items)

type Knot = Knot String (Ref (Option Knot))

// cells that hold themselves, which only the machine can free
knot : String -> Int -> Int ->{State} Int
let rec knot text n acc =
  if n <= 0 then
    acc
  else
    let next = Ref.make None
    let own = text ++ "."
    Ref.set next (Some (Knot own next))
    knot text (n - 1) (acc + String.length own)

knotted : Int ->{IO, State} Int
let knotted n =
  let text = String.repeat 10000 "a"
  Host.raw_stdout_line "run"
  knot text (n * 1000) 0

// cells that are gone at the end of a turn
pass : String -> Int -> Int ->{State} Int
let rec pass text n acc =
  if n <= 0 then
    acc
  else
    let own = Ref.make (text ++ ".")
    pass text (n - 1) (acc + String.length (Ref.get own))

passing : Int ->{IO, State} Int
let passing n =
  let text = String.repeat 10000 "a"
  Host.raw_stdout_line "run"
  pass text (n * 1000) 0
"#;

#[test]
fn cells_are_read_and_written_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let functions = [
        "counted", "pushed", "aliased", "made", "tied", "modified", "raised", "outside", "taken",
    ];
    let entries: Vec<_> = functions.iter().map(|it| Name::new(MODULE, it)).collect();
    let program = lower_source(SRC, &entries);
    for function in functions {
        for n in [3, 8, 15] {
            let counters = run_program(&program, MODULE, &mut Heap::new(), function, n);
            // once in each round, to print
            let leaves = if function == "outside" { 3 } else { 0 };
            assert!(
                is_in_place_and_leaves(&counters, leaves),
                "{function} {n}: {counters:?}"
            );
        }
    }
}

#[test]
fn writes_to_older_cells_are_undone() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = lower_source(SRC, &[Name::new(MODULE, "undone")]);
    for n in [3, 8, 15] {
        let counters = run_program(&program, MODULE, &mut Heap::new(), "undone", n);
        assert!(counters.region_bailouts > 0, "{n}: {counters:?}");
    }
}

#[test]
fn cells_in_cycles_do_not_fill_the_memory() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let entries = ["knotted", "passing"].map(|it| Name::new(MODULE, it));
    let program = lower_source(SRC, &entries);
    let counters = run_program(&program, MODULE, &mut Heap::new(), "knotted", 10);
    assert!(counters.region_bailouts > 0, "{counters:?}");
    let counters = run_program(&program, MODULE, &mut Heap::new(), "passing", 10);
    assert!(is_in_place(&counters), "{counters:?}");
}
