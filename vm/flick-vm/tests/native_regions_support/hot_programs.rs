//! Programs that are compiled while they run, and left where native code ends.

use std::slice;
use std::sync::Arc;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine;
use flick_vm::engine::native::backend::{
    LoopInstance, RegionBackend, RegionImage, RegionModule, active_region_backend,
};
use flick_vm::engine::native::{self, Prepared, RegionBailoutHook};
use flick_vm::reference::Value;

use super::native_regions_support::{
    lower_source, lower_source_with_std, run_native_prepared_rendered, run_reference_rendered,
};

pub const MODULE: &str = "Regions.Hot";
pub const FUEL: u64 = 200_000_000;

const SRC: &str = r#"
module Regions.Hot exposing (told, seldom, scoped, chosen, caught, yielded, walked, stored, late, sorted)

import Fail
import Host
import Int
import List
import Scope

type error Bad = Bad Int

step : Int -> Int -> Int
let step a x = (a * 31 + x) % 10007

// every tenth turn tells something, which only the interpreter can do
told : Int ->{IO} Int
let told n =
  let mut sum = 0
  for x <- List.range 0 n do
    if x % 10 == 0 then Host.raw_stdout_line (Int.to_string x)
    sum = step sum x
  sum

// only the last turn needs the interpreter
seldom : Int ->{IO} Int
let seldom n =
  let mut sum = 0
  for x <- List.range 1 n do
    if x == n then Host.raw_stdout_line (Int.to_string sum)
    sum = step sum x
  sum

close : Int -> Int ->{IO} Unit
let close x sum = Host.raw_stdout_line "\{show x} closes with \{show sum}"

// a scope closes in the middle of the loop, before the turn goes on
scoped : Int ->{IO} Int
let scoped n =
  let mut sum = 0
  for x <- List.range 0 n do
    if x % 50 == 0 then
      let before = sum
      scope {
        Scope.add_finalizer (task { close x before })
        Scope.add_finalizer (task { close x (step before x) })
        Host.raw_stdout_line "\{show x} opens"
      }
    sum = step sum x
  sum

apply_all : List (Int -> Int) -> Int -> Int
let apply_all fs x = List.fold_left (fun a f -> step a (f x)) 0 fs

chosen : Int -> Int
let chosen n =
  let fs = [fun x -> x + 1, fun x -> if x < 3000 then x * 2 else step x n, fun x -> step n x]
  List.fold_left (fun a x -> step a (apply_all fs x)) 0 (List.range 0 n)

checked : Int ->{; Bad} Int
let checked x = if x % 7 == 3 then Fail.fail (Bad x) else x * 2

caught : Int -> Int
let caught n =
  let one a x = try step a (checked x) with
    | Bad y -> step a (0 - y)
  List.fold_left one 0 (List.range 0 n)

// most of the items come after the loop is native
yielded : Int -> (Int, Int)
let yielded n =
  let items = [for { x <- List.range 0 n; if x % 3 != 0; y <- [x, x + 1] } yield step x y]
  let checked_items =
    try List.map (fun x -> if x == 9999 then Fail.fail (Bad x) else x + 1) items with
    | Bad x -> [x]
  (List.length items + List.length checked_items, List.fold_left step 0 (items ++ checked_items))

type Tree = Leaf | Node Tree Int Tree

let insert x tree = match tree with
  | Leaf -> Node Leaf x Leaf
  | Node l y r -> if x < y then Node (insert x l) y r else Node l y (insert x r)

let total tree = match tree with
  | Leaf -> 0
  | Node l y r -> step (step (total l) y) (total r)

walked : Int -> Int
let walked n =
  total (List.fold_left (fun tree x -> insert (step x n) tree) Leaf (List.range 0 n))

table : List Int
let table = List.map (step 5) (List.range 0 50)

// a value of the module and one that is only reached late
stored : Int -> Int
let stored n =
  List.fold_left (fun a x -> step a (x * List.length table)) 0 (List.range 0 n)

rare : List Int
let rare = List.map (step 9) (List.range 0 9)

late : Int -> Int
let late n =
  let one a x = if x < n - 5 then step a x else List.fold_left step a rare
  List.fold_left one 0 (List.range 0 n)

let summed = List.fold_left step 0 _

// the comparisons alone make it hot
sorted : Int -> Int
let sorted n =
  summed (List.sort_by (fun a b -> compare (step a n) (step b n)) (List.range 0 n))
"#;

const FUNCTIONS: [&str; 10] = [
    "told", "seldom", "scoped", "chosen", "caught", "yielded", "walked", "stored", "late", "sorted",
];

/// The native backend for a host that waits for the code. The program is then always
/// compiled at the same call.
#[derive(Debug)]
struct Waiting(Arc<dyn RegionBackend>);

impl RegionBackend for Waiting {
    fn instantiate_loop(&self, wasm: &[u8]) -> Result<Box<dyn LoopInstance>, String> {
        self.0.instantiate_loop(wasm)
    }

    fn compile_regions(&self, image: RegionImage) -> Result<Box<dyn RegionModule>, String> {
        self.0.compile_regions(image)
    }

    fn prefers_lazy_instantiation(&self) -> bool {
        true
    }
}

fn program() -> Program {
    let entries = FUNCTIONS.map(|function| Name::new(MODULE, function));
    lower_source(SRC, &entries)
}

pub fn compiled_when_hot(program: &Program, function: &str) -> Prepared {
    let bytecode = engine::prepare(program, &Name::new(MODULE, function)).expect("prepare");
    let backend = active_region_backend().expect("a backend");
    native::compile_prepared_with_backend(bytecode, Arc::new(Waiting(backend))).expect("compile")
}

#[test]
fn a_program_that_gets_hot_is_compiled_while_it_runs() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = program();
    for function in FUNCTIONS {
        let prepared = compiled_when_hot(&program, function);
        assert_eq!(prepared.regions.compiled_count(), 0, "{function}");
        for (run, n) in [5000, 5000, 7].into_iter().enumerate() {
            let args = || vec![Value::Int(n)];
            let entry = Name::new(MODULE, function);
            let expected = run_reference_rendered(&program, &entry, args(), FUEL);
            let (value, stdout, counters) =
                run_native_prepared_rendered(&prepared, args(), FUEL, RegionBailoutHook::None);
            assert_eq!((value, stdout), expected, "{function} {n}: {counters:?}");
            assert!(prepared.regions.compiled_count() > 0, "{function}");
            // a function that is called once can only be entered the next time
            assert!(
                run == 0 || counters.region_completed > 0,
                "{function} {n}: {counters:?}"
            );
        }
    }
}

#[test]
fn a_hot_program_can_be_left_anywhere() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = program();
    for function in FUNCTIONS {
        let entry = Name::new(MODULE, function);
        let args = || vec![Value::Int(900)];
        let expected = run_reference_rendered(&program, &entry, args(), FUEL);
        let prepared = compiled_when_hot(&program, function);
        for fuel in [1, 2, 3, 7, 20, 111, 1000] {
            let (value, stdout, counters) = run_native_prepared_rendered(
                &prepared,
                args(),
                FUEL,
                RegionBailoutHook::LimitFuel(fuel),
            );
            assert_eq!((value, stdout), expected, "{function} {fuel}: {counters:?}");
        }
    }
}

#[test]
fn a_function_is_native_up_to_what_native_code_does_not_cover() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = program();
    let entry = Name::new(MODULE, "seldom");
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let (_, _, counters) = run_native_prepared_rendered(
        &prepared,
        vec![Value::Int(5000)],
        FUEL,
        RegionBailoutHook::None,
    );
    // of 5000 turns
    assert!(counters.instructions_dispatched < 200, "{counters:?}");
}

const STATE_SRC: &str = r#"
module Regions.Hot exposing (updated)

import AtomicRef exposing (AtomicRef)
import Chunk exposing (Chunk)
import List

type alias One = { id : Int; a : Int; b : Int; c : Int; d : Int; lines : Int }

type alias Kept = { at : Int; id : Int; line : Int; it : String }

type alias Memory = { last : Int; lines : Chunk Kept; ones : List One }

// the record for `lines` takes the block of the larger `one`
kept : Int -> Int -> String -> (Memory -> Memory)^{}
let kept limit id it now =
  match List.find (_.id == id) now.ones with
  | None -> now
  | Some one ->
    let one = { ...one; lines = one.lines + 1 }
    let at = now.last + 1
    let ones = List.map (fun other -> if other.id == id then one else other) now.ones
    let lines = Chunk.append { at; id; line = one.lines; it } now.lines
    let lines = if Chunk.size lines > limit then Chunk.drop 1 lines else lines
    { ...now; ones; last = at; lines }

fill : Int -> AtomicRef Memory ->{State} Unit
let rec fill n memory =
  if n == 0 then
    ()
  else
    ignore (AtomicRef.update_retry (kept 10 1 "V") memory)
    fill (n - 1) memory

updated : Int ->{Alloc, State} (Int, List Kept)
let updated n =
  let ones = [{ id = 1; a = 0; b = 0; c = 0; d = 0; lines = 0 }]
  let memory = AtomicRef.make { last = 0; lines = Chunk.empty; ones }
  fill n memory
  let now = AtomicRef.get memory
  (now.last, Chunk.to_list now.lines)
"#;

// lists that the interpreter made and lists of native code meet in the first run
#[test]
fn state_in_a_ref_survives_the_change_to_native_code() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let entry = Name::new(MODULE, "updated");
    let program = lower_source_with_std(STATE_SRC, slice::from_ref(&entry));
    let prepared = compiled_when_hot(&program, "updated");
    let args = || vec![Value::Int(3000)];
    let expected = run_reference_rendered(&program, &entry, args(), FUEL);
    for run in 0..2 {
        let (value, stdout, counters) =
            run_native_prepared_rendered(&prepared, args(), FUEL, RegionBailoutHook::None);
        assert_eq!((value, stdout), expected, "{run}: {counters:?}");
        assert!(counters.region_completed > 0, "{run}: {counters:?}");
    }
}
