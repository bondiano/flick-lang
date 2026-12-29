//! Native code installs handlers and goes on with continuations.

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook};
use flick_vm::reference::Heap;

use super::heap_objects::{Case, is_in_place, run_program};
use super::native_regions_support::lower_source;

const MODULE: &str = "Regions.Control";

const SRC: &str = r#"
module Regions.Control exposing (after, twice, dropped, gave_up, paired, nested, outer, looped, left_loop, streamed, turned, varied, printed, gathered, caught, returned, deep, long, long_dropped, long_failed, within, over, listed)

import Fail
import Host
import Int
import List
import Ref

type error Odd = Odd Int

effect Ask =
  control ask : Int -> Int

effect Pair =
  control pair : Int -> String -> String

effect Tell =
  control tell : Int -> Unit

effect Stop =
  abort stop : Int -> a

ask_all : Int -> Int ->{Ask} Int
let rec ask_all n acc =
  if n <= 0 then acc else ask_all (n - 1) ((acc + Ask.ask n) % 10007)

ask_sum : Int ->{Ask} Int
let rec ask_sum n =
  if n <= 0 then 0 else (Ask.ask n + ask_sum (n - 1)) % 10007

// the arm has something to do after the body
after : Int -> Int
let after n =
  try ask_all n 1 with
  | Ask.ask x -> (resume (x * 3) + x) % 1009

// each turn has a handler of its own, and one continuation goes on inside of another
twice : Int -> (Int, Int)
let twice n =
  let one = try ask_sum n with
    | Ask.ask x -> resume (x + 1)
  let two = try ask_sum n + one with
    | Ask.ask x -> resume (x + one) * 2 % 1009
  (one, two)

// the arm does not always go on
dropped : Int -> (Int, List Int)
let dropped n =
  let kept = [n, n + 1]
  try (ask_sum (n * 2) + List.length kept, kept) with
  | Ask.ask x -> if x == n then (x, [x]) else resume (x + 1)

stop_at : Int -> Int -> List Int ->{Stop} List Int
let rec stop_at n least acc =
  if n < least then Stop.stop n else stop_at (n - 1) least ([n] ++ acc)

gave_up : Int -> (Int, Int)
let gave_up n =
  let kept = [n]
  let got = try List.length (stop_at (n * 2) n kept) with
    | Stop.stop x -> x + List.length kept
  (got, n)

pair_all : Int -> List String ->{Pair} List String
let rec pair_all n acc =
  if n <= 0 then
    acc
  else
    let own = Int.to_string n
    pair_all (n - 1) ([Pair.pair n own] ++ (if n % 4 == 0 then [] else acc))

// two arguments, and objects on both sides
paired : Int -> List String
let paired n =
  let first = "first" ++ Int.to_string n
  try pair_all (n * 2) [first] with
  | Pair.pair x text -> resume (text ++ first ++ Int.to_string x) ++ [text]

both : Int -> Int ->{Ask, Tell} Int
let rec both n acc =
  if n <= 0 then
    acc
  else
    Tell.tell n
    both (n - 1) ((acc + Ask.ask n) % 10007)

// a handler is a part of the continuation that the one around it gets
nested : Int -> (Int, Int)
let nested n =
  let (all, sum) =
    try
      let got = try both n 0 with
        | Ask.ask x -> resume (x + 2) + 1
      (got, 0)
    with
    | Tell.tell x ->
      let (got, sum) = resume ()
      (got, sum + x)
  (all, sum)

// the arm asks the handler around its own before it goes on and after that
outer : Int -> Int
let outer n =
  try
    try ask_all n 0 with
    | Ask.ask x ->
      let before = Ask.ask (x + 1)
      let got = resume (before + x)
      (got + Ask.ask x) % 10007
  with
  | Ask.ask x -> resume (x * 2) + 1

// loops wait for the operation
looped : Int -> (Int, Int)
let looped n =
  let mut seen = 0
  let got =
    try
      let mut all = 0
      for x <- List.range 0 n do
        for y <- List.range x n do
          all = (all + Ask.ask (x + y)) % 10007
      all
    with
    | Ask.ask x -> resume (x + 1) + 1
  seen = seen + got
  (got, seen)

// and end early
left_loop : Int -> (Int, Int)
let left_loop n =
  try
    let mut all = 0
    let mut turns = 0
    for x <- List.range 0 (n * 2) do
      turns = turns + 1
      for y <- List.range 0 4 do
        if Ask.ask (x + y) % 3 == 0 then continue
        if Ask.ask y > x then break
        all = all + x * y
      if Ask.ask x > n then break
    (all, turns)
  with
  | Ask.ask x -> resume (x + 1)

effect Source =
  piece : Int -> Int

answer : Int -> Int ->{Source, Ask} Int
let answer id length =
  let mut state = id
  let mut at = 0
  while at < length do
    let piece = Source.piece (state + at)
    state = (state * 31 + piece + Ask.ask piece) % 10007
    at = at + 1
  state

received : Int -> Int ->{Ask} Int
let received id length =
  try answer id length with
  | Source.piece at -> (at * 173 + 13849) % 65521

// an arm that comes back answers inside of the one that does not, which calls a list
// function with another closure
streamed : Int -> Int
let streamed n =
  try received n (n * 2) with
  | Ask.ask piece ->
    let line = [piece % 7, piece % 11, piece % 13]
    let rest = resume (List.fold_left (+) 0 line)
    (rest * 3 + piece) % 1009

// objects are held across the turns
turned : Int -> List (Int, String)
let turned n =
  let first = "first" ++ Int.to_string n
  try
    let mut all = []
    for x <- List.range 0 n do
      let text = first ++ Int.to_string x
      let got = Ask.ask x
      if got % 5 != 4 then
        all = [(got, text)] ++ all
    all
  with
  | Ask.ask x -> resume (x + 1) ++ [(x, first)]

// a variable of the body lives as long as the continuation
varied : Int -> (Int, Int)
let varied n =
  try
    let mut most = 0
    let mut last = 0
    let mut left = n
    while left > 0 do
      let got = Ask.ask left
      if got > most then most = got
      last = got
      left = left - 1
    (most, last)
  with
  | Ask.ask x ->
    let (most, last) = resume (x * 7 % 11)
    (most + 1, last)

// what comes before the handler has no native code, so that the interpreter installs it
printed : Int ->{IO} Int
let printed n =
  Host.raw_stdout_line "run"
  try ask_all n 1 with
  | Ask.ask x -> (resume (x * 3) + x) % 1009

gathered : Int ->{State} (Int, List Int)
let gathered n =
  let seen = Ref.make []
  let got = try ask_sum n with
    | Ask.ask x ->
      Ref.set seen ([x] ++ Ref.get seen)
      let got = resume x
      Ref.set seen ([got] ++ Ref.get seen)
      got
  (got, Ref.get seen)

odd_at : Int -> Int ->{Ask, Fail {Odd}} Int
let rec odd_at n acc =
  if n <= 0 then
    acc
  else
    let got = Ask.ask n
    if got == 12 then Fail.fail (Odd got) else odd_at (n - 1) (acc + got)

// an error leaves the parts of the continuation and the arms that wait for it
caught : Int -> Int
let caught n =
  let kept = [n]
  try
    try odd_at n 0 with
    | Ask.ask x -> resume (x + List.length kept) + 1
  with
  | Odd at -> at + 100000

// the result of the body goes through a function
returned : Int -> (List Int, Int)
let returned n =
  let kept = n + 7
  try ask_sum n with
  | Ask.ask x ->
    let (all, count) = resume (x + 1)
    ([x] ++ all, count + 1)
  | return x -> ([x, kept], 0)

// more turns than native code may nest
deep : Int -> Int
let deep n =
  try ask_all (n * 300) 1 with
  | Ask.ask x -> (resume (x * 3) + x) % 1009

// a continuation with a part for each call of `ask_sum`
long : Int -> Int
let long n =
  try ask_sum (n * 100) with
  | Ask.ask x -> resume (x + 1)

long_dropped : Int -> (Int, Int)
let long_dropped n =
  let got = try ask_sum (n * 100) with
    | Ask.ask x -> if x == 1 then n else resume x
  (got, n)

long_failed : Int -> Int
let long_failed n =
  try
    try ask_sum (n * 100) with
    | Ask.ask x -> if x == 1 then Fail.fail (Odd n) else resume x
  with
  | Odd at -> at + 7

ask_within : Int ->{Ask} Int
let rec ask_within n =
  if n <= 0 then
    Ask.ask 1
  else
    try ask_within (n - 1) with
    | Ask.ask x ->
      let got = Ask.ask (x + 1)
      resume got

// each arm waits for the next one and holds its own continuation
within : Int -> Int
let within n =
  try ask_within (n * 20) with
  | Ask.ask x -> resume (x * 2)

ask_other : Int -> Int ->{Ask, Tell} Int
let rec ask_other n acc =
  if n <= 0 then
    acc
  else
    let got = try Ask.ask n + 1 with
      | Tell.tell _ -> 0
    Tell.tell got
    ask_other (n - 1) (acc + got)

// handlers come and go inside of the body
over : Int -> (Int, Int)
let over n =
  try
    let got = try ask_other n 0 with
      | Ask.ask x -> resume (x + n)
    (got, n)
  with
  | Tell.tell x ->
    let (got, more) = resume ()
    (got + x, more)

// a list function is between the operation and its handler
listed : Int -> List Int
let listed n =
  try List.map (fun x -> Ask.ask x + n) (List.range 0 n) with
  | Ask.ask x -> resume (x * 2)
"#;

/// Runs the `functions` of one program and leaves native code at each point.
fn check(functions: &[&str], is_expected: impl Fn(&ExecutionCounters) -> bool) {
    if !native::is_native_regions_enabled() {
        return;
    }
    let entries: Vec<_> = functions.iter().map(|it| Name::new(MODULE, it)).collect();
    let program = lower_source(SRC, &entries);
    for function in functions {
        for n in [0, 1, 2, 5, 11] {
            let case = Case::new(&program, MODULE, function, n);
            for fuel in (0..600).step_by(7) {
                case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
            }
            let counters = run_program(&program, MODULE, &mut Heap::new(), function, n);
            assert!(is_expected(&counters), "{function} {n}: {counters:?}");
        }
    }
}

#[test]
fn continuations_go_on_in_place() {
    let functions = [
        "after", "twice", "dropped", "gave_up", "paired", "nested", "outer", "varied", "gathered",
        "caught", "returned", "over",
    ];
    check(&functions, |counters| {
        counters.instructions_dispatched <= 2 && is_in_place(counters)
    });
}

#[test]
fn loops_wait_for_an_operation() {
    check(&["looped", "left_loop", "streamed", "turned"], |counters| {
        counters.instructions_dispatched <= 2 && is_in_place(counters)
    });
}

#[test]
fn the_interpreter_does_the_others() {
    check(&["printed", "listed"], |_| true);
}

#[test]
fn arms_hold_continuations() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = lower_source(SRC, &[Name::new(MODULE, "within")]);
    for n in [0, 1, 3, 40] {
        let case = Case::new(&program, MODULE, "within", n);
        for fuel in (0..8000).step_by(if n < 40 { 11 } else { 397 }) {
            case.run(&mut Heap::new(), RegionBailoutHook::LimitFuel(fuel));
        }
        let counters = run_program(&program, MODULE, &mut Heap::new(), "within", n);
        assert!(is_in_place(&counters), "{n}: {counters:?}");
    }
}

#[test]
fn continuations_get_long() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let functions = ["deep", "long", "long_dropped", "long_failed"];
    let entries: Vec<_> = functions.iter().map(|it| Name::new(MODULE, it)).collect();
    let program = lower_source(SRC, &entries);
    for function in functions {
        for n in [1, 7, 40] {
            let counters = run_program(&program, MODULE, &mut Heap::new(), function, n);
            // the arms of `deep` nest, and what the stack of native code has no room for
            // is done again by the interpreter
            let is_too_deep = function == "deep" && n == 40;
            assert!(
                is_in_place(&counters) || is_too_deep,
                "{function} {n}: {counters:?}"
            );
        }
    }
}
