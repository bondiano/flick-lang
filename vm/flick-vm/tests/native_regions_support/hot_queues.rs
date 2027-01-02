//! Queues and finalizers among code that gets hot: what they do stays the same
//! once native code runs around them, and wherever it is left.

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native::{self, RegionBailoutHook};
use flick_vm::reference::{HostMode, Value};

use super::hot_programs::{FUEL, MODULE, compiled_when_hot};
use super::native_regions_support::{
    lower_source_with_std, run_native_prepared_rendered_in, run_reference_rendered,
};

const SRC: &str = r"
module Regions.Hot exposing (
  ready,
  handed,
  crowded,
  lossy,
  ended,
  finished,
  nested,
  stopped,
  raced,
)

import Effect
import Fail
import Int
import List
import Queue exposing (Queue)
import Ref

type error Bad = Bad Int

unexpected : Failure e -> Unit
let unexpected _ = ()

step : Int -> Int -> Int
let step a x = (a * 31 + x) % 10007

send : Int -> Int -> Queue none Int ->{State, Async} Unit
let send at stop queue =
  if at == stop then
    ()
  else
    ignore (Queue.offer (step at 7) queue)
    send (at + 1) stop queue

receive : Int -> Int -> Queue none Int ->{Async} Int
let receive left sum queue =
  if left == 0 then
    sum
  else
    match Queue.take queue with
    | Some x -> receive (left - 1) (step sum x) queue
    | None -> 0 - sum

// no side ever waits
ready : Int ->{State, Alloc, Async} Int
let ready n =
  let queue = Queue.bounded 16
  let mut sum = 0
  for at <- List.range 0 (n / 16) do
    send at (at + 16) queue
    sum = receive 16 sum queue
  sum

handing : Int -> Int ->{State, Alloc, Async} Int
let handing room n =
  let queue = Queue.bounded room
  scope s {
    ignore (Fiber.spawn s unexpected (task { send 0 n queue }))
    receive n 0 queue
  }

// both sides wait, now and then or for each number
handed : Int ->{State, Alloc, Async} (Int, Int)
let handed n = (handing 16 n, handing 1 n)

received : Int -> List Int -> Queue none Int ->{Async} List Int
let received left items queue =
  if left == 0 then
    items
  else
    match Queue.take queue with
    | Some x -> received (left - 1) (items ++ [x]) queue
    | None -> items

// Which task gets a number depends on when the others are preempted, and that is
// not the same in every tier. Each number comes out once all the same.
crowded : Int ->{State, Alloc, Async} Int
let crowded n =
  let queue = Queue.bounded 2
  let each = n / 3
  scope s {
    let first = Fiber.spawn s unexpected (task { received each [] queue })
    let second = Fiber.spawn s unexpected (task { received each [] queue })
    ignore (Fiber.spawn s unexpected (task { send 0 (each * 2) queue }))
    ignore (Fiber.spawn s unexpected (task { send 0 each queue }))
    let third = received each [] queue
    List.fold_left step 0 (List.sort (Fiber.join first ++ Fiber.join second ++ third))
  }

// a full queue turns numbers away or forgets the oldest
lossy : Int ->{State, Alloc, Async} (Int, Int)
let lossy n =
  let dropping : Queue none Int = Queue.dropping 3
  let sliding : Queue none Int = Queue.sliding 3
  let mut kept = 0
  let mut sum = 0
  for at <- List.range 0 n do
    if Queue.offer at dropping then kept = step kept at
    ignore (Queue.offer at sliding)
    if at % 5 == 4 then
      sum = receive 3 sum dropping
      sum = receive 3 sum sliding
  (kept, sum)

// what is left is still taken from a queue that has ended
ended : Int ->{State, Alloc, Async} Int
let ended n =
  let mut sum = 0
  for at <- List.range 0 (n / 10) do
    let queue = Queue.bounded 4
    send at (at + 3) queue
    ignore (Queue.end queue)
    sum = receive 4 (step sum (if Queue.offer at queue then 1 else 2)) queue
  sum

checked : Int ->{; Bad} Int
let checked x = if x % 7 == 3 then Fail.fail (Bad x) else x * 2

// a finalizer runs once, whether its body returns or fails
finished : Int ->{State, Alloc, Async} (Int, Int)
let finished n =
  let closed = Ref.make 0
  let mut sum = 0
  for x <- List.range 0 n do
    let one =
      try Effect.ensuring (task { Ref.update closed (step x) }) (task { checked x }) with
      | Bad y -> 0 - y
    sum = step sum one
  (sum, Ref.get closed)

// finalizers run from the inside out, after the body
nested : Int ->{State, Alloc, Async} (Int, Int)
let nested n =
  let order = Ref.make 0
  let mut sum = 0
  for x <- List.range 0 n do
    let one =
      Effect.ensuring
        (task { Ref.update order (step 3) })
        (task {
          Effect.ensuring
            (task { Ref.update order (step 2) })
            (task {
              Ref.update order (step 1)
              step x n
            })
        })
    sum = step sum one
  (sum, Ref.get order)

// a task that waits for a number is interrupted, and its finalizer sends one
stopped : Int ->{State, Alloc, Async} Int
let stopped n =
  let mut sum = 0
  for x <- List.range 0 (n / 10) do
    let never : Queue none Int = Queue.bounded 1
    let last : Queue none Int = Queue.bounded 1
    scope s {
      let waiting =
        Fiber.spawn
          s
          unexpected
          (task { Effect.ensuring (task { Queue.offer x last }) (task { Queue.take never }) })
      Effect.yield_now ()
      Fiber.interrupt waiting
    }
    sum = receive 1 sum last
  sum

// the loser of a race gives its place in the queue up
raced : Int ->{State, Alloc, Async} Int
let raced n =
  let quiet : Queue none Int = Queue.bounded 1
  let busy : Queue none Int = Queue.bounded 1
  let mut sum = 0
  for x <- List.range 0 (n / 10) do
    ignore (Queue.offer x busy)
    let won = Effect.race_all_first [task { Queue.take quiet }, task { Queue.take busy }]
    ignore (Queue.offer 1 quiet)
    sum = receive 1 (step sum (Option.with_default 0 won)) quiet
  sum
";

const FUNCTIONS: [&str; 9] = [
    "ready", "handed", "crowded", "lossy", "ended", "finished", "nested", "stopped", "raced",
];

fn program() -> Program {
    lower_source_with_std(SRC, &FUNCTIONS.map(|function| Name::new(MODULE, function)))
}

/// With a virtual clock native code waits until no other task is ready. With the
/// clock of the system it runs among them.
const MODES: [HostMode; 2] = [HostMode::Deterministic, HostMode::LiveOs];

#[test]
fn queues_and_finalizers_do_the_same_around_native_code() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = program();
    for function in FUNCTIONS {
        let entry = Name::new(MODULE, function);
        for mode in MODES {
            let prepared = compiled_when_hot(&program, function);
            for n in [3000, 3000, 48] {
                let args = || vec![Value::Int(n)];
                let expected = run_reference_rendered(&program, &entry, args(), FUEL);
                let hook = RegionBailoutHook::None;
                let (value, stdout, counters) =
                    run_native_prepared_rendered_in(mode, &prepared, args(), FUEL, hook);
                let run = format!("{function} {n} {mode:?}: {counters:?}");
                assert_eq!((value, stdout), expected, "{run}");
            }
            assert!(prepared.regions.compiled_count() > 0, "{function}");
        }
    }
}

#[test]
fn native_code_around_queues_and_finalizers_can_be_left_anywhere() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let program = program();
    for function in FUNCTIONS {
        let entry = Name::new(MODULE, function);
        let args = || vec![Value::Int(480)];
        let expected = run_reference_rendered(&program, &entry, args(), FUEL);
        let prepared = native::prepare(&program, &entry).expect("prepare");
        for mode in MODES {
            for fuel in [1, 2, 3, 7, 20, 111, 1000] {
                let hook = RegionBailoutHook::LimitFuel(fuel);
                let (value, stdout, counters) =
                    run_native_prepared_rendered_in(mode, &prepared, args(), FUEL, hook);
                let run = format!("{function} {fuel} {mode:?}: {counters:?}");
                assert_eq!((value, stdout), expected, "{run}");
            }
        }
    }
}
