//! Native code runs the arms of plain operations itself.

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::Heap;

use super::heap_objects::{Case, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Operations";

const SRC: &str = r#"
module Regions.Operations exposing (scaled, kept, modified, joined, mapped, switched, nested, resumed, raised, asked, wrapped)

import BigInt
import Fail
import Host
import Int
import List
import Ref
import String

import Std.Base exposing (into)

type error Odd = Odd Int

effect Scale =
  scale : Int -> Int

effect Count =
  add : Int -> Int
  total : Unit -> Int

effect Join =
  join : String -> List Int -> List String

effect Ask =
  control ask : Int -> Int

scale_all : Int -> Int ->{Scale} Int
let rec scale_all n acc =
  if n <= 0 then acc else scale_all (n - 1) ((acc + Scale.scale n) % 10007)

scaled : Int ->{IO} (Int, Int)
let scaled n =
  Host.raw_stdout_line "run"
  let one = try scale_all (n * 3) 0 with
    | Scale.scale x -> x * n + 1
  let two = try scale_all (n * 3) one with
    | Scale.scale x -> x * 2
  (one, two)

count_all : Int ->{Count} Int
let count_all n =
  let mut most = 0
  for x <- List.range 0 n do
    if Count.add x % 3 == 0 then most = most + Count.total ()
  most

// the arms write to a cell that is older than the call. The interpreter repeats the
// first call that asks for the total: `most` has given its value away by then
kept : Int ->{IO, State} (Int, Int)
let kept n =
  let seen = Ref.make n
  Host.raw_stdout_line "run"
  let most = try count_all (n * 2) with
    | Count.add x ->
      Ref.set seen (Ref.get seen + x)
      Ref.get seen
    | Count.total () -> Ref.get seen
  (most, Ref.get seen)

// `Ref.modify` gets a closure that the arm makes
modified : Int ->{IO, State} (Int, Int)
let modified n =
  let seen = Ref.make n
  Host.raw_stdout_line "run"
  let most = try count_all (n * 2) with
    | Count.add x -> Ref.modify seen (fun old -> (old * 2 % 101, (old + x) % 1009))
    | Count.total () -> Ref.get seen
  (most, Ref.get seen)

join_all : Int -> List String ->{Join} List String
let rec join_all n acc =
  if n <= 0 then
    acc
  else
    let own = Int.to_string n
    join_all (n - 1) (Join.join own [n, n + 1] ++ (if n % 4 == 0 then [] else acc))

// two arguments, and objects on both sides
joined : Int ->{IO} List String
let joined n =
  let first = "first" ++ Int.to_string n
  Host.raw_stdout_line "run"
  try join_all (n * 2) [first] with
  | Join.join text items ->
    [text ++ first, Int.to_string (List.length items), text]

// closures perform the operation for a list function
mapped : Int ->{IO} List Int
let mapped n =
  Host.raw_stdout_line "run"
  try List.map (fun x -> Scale.scale (x + 1) + n) (List.range 0 n) with
  | Scale.scale x -> x * x

// the handler inside answers for a time, and its own arm asks the one outside
switched : Int ->{IO} (Int, Int, Int)
let switched n =
  Host.raw_stdout_line "run"
  try
    let one = scale_all n 0
    let two = try scale_all n one with
      | Scale.scale x -> Scale.scale (x + 1) + 1
    (one, two, scale_all n two)
  with
  | Scale.scale x -> x * 3

both : Int -> Int ->{Scale, Count} Int
let rec both n acc =
  if n <= 0 then acc else both (n - 1) (acc + Scale.scale n + Count.add n)

// an arm can only see the handlers outside of its own
nested : Int ->{IO} Int
let nested n =
  Host.raw_stdout_line "run"
  try
    try
      try both n 0 with
      | Scale.scale x -> Count.add (x * 100)
    with
    | Count.add x -> x + 1
    | Count.total () -> 0
  with
  | Scale.scale x -> 0 - x

ask_all : Int -> Int ->{Scale, Ask} Int
let rec ask_all n acc =
  if n <= 0 then
    acc
  else
    let own = Scale.scale n
    ask_all (n - 1) (if n % 5 == 0 then Ask.ask own else acc + own)

// a handler that is gone and back while the function waits
resumed : Int ->{IO} (Int, Int)
let resumed n =
  Host.raw_stdout_line "run"
  let all =
    try
      try ask_all (n * 5) 0 with
      | Scale.scale x -> x + n
    with
    | Ask.ask x ->
      let after = resume (x * 2)
      after + 1
  (all, n)

guarded : Int -> Int ->{Scale} Int
let rec guarded n acc =
  if n <= 0 then
    acc
  else
    let own = try Scale.scale n + (if n > 1000 then Fail.fail (Odd n) else 0) with
      | Odd at -> 0 - at
    guarded (n - 1) (acc + own)

// the error of an arm passes by the `try` around the operation
raised : Int ->{IO} Int
let raised n =
  Host.raw_stdout_line "run"
  try
    try guarded n 0 with
    | Scale.scale x -> if x == 2 then Fail.fail (Odd (x * 7)) else x
  with
  | Odd at -> at + 100000

// the arm has no native code
asked : Int ->{IO} Int
let asked n =
  Host.raw_stdout_line "run"
  try scale_all n 0 with
  | Scale.scale x -> String.length (BigInt.to_string (BigInt.gcd 0n (into x * 1000003n)))

// a closure that the arm gets performs an operation, which the handler outside answers
wrapped : Int ->{IO} Int
let wrapped n =
  Host.raw_stdout_line "run"
  try
    let ask x = Scale.scale (x + 1)
    try scale_all n 0 with
    | Scale.scale x -> twice ask x
  with
  | Scale.scale x -> x * 5

twice : (Int ->{Scale} Int) -> Int ->{Scale} Int
let twice ask x = ask (ask x)
"#;

#[test]
fn arms_run_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let functions = ["scaled", "kept", "modified", "joined", "mapped"];
    let entries: Vec<_> = functions.iter().map(|it| Name::new(MODULE, it)).collect();
    let program = lower_source(SRC, &entries);
    for function in functions {
        for n in [3, 8, 15, 90] {
            let counters = run_program(&program, MODULE, &mut Heap::new(), function, n);
            // whatever `n` is, the interpreter only performs each operation once
            assert!(
                counters.instructions_dispatched < 200 && counters.region_bailouts <= 2,
                "{function} {n}: {counters:?}"
            );
        }
    }
}

#[test]
fn the_nearest_handler_answers() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let functions = [
        "switched", "nested", "resumed", "raised", "asked", "wrapped",
    ];
    let entries: Vec<_> = functions.iter().map(|it| Name::new(MODULE, it)).collect();
    let program = lower_source(SRC, &entries);
    for function in functions {
        for n in [0, 1, 3, 8, 15] {
            let case = Case::new(&program, MODULE, function, n);
            // around the fuel that native code keeps for an arm
            for fuel in (490..620).step_by(3) {
                case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
            }
            run_program(&program, MODULE, &mut Heap::new(), function, n);
        }
    }
}
