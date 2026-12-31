//! A program that runs out of fuel or memory releases every object it holds,
//! wherever that happens. The sweeps visit each fuel budget and heap limits all
//! the way to the peak: a sample of them misses single faulty steps.

#[path = "hamt_collections_support/mod.rs"]
#[allow(dead_code)]
mod support;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::{self, Prepared, execute_prepared_outcome_measured};
use flick_vm::reference::{self, Error, Heap, HostMode, LimitKind, ProgramOutcome, Value};
use support::{lower_src, measure_reference_fuel};

const PLENTY: u64 = 10_000_000;

const WORKLOADS: &str = r#"
module App.Exhaustion exposing (
  map_session, trie_session, ring_session, primitives, finalizers, record_update,
  byte_readers
)

import Bytes exposing (Bytes)
import Check
import Deferred
import Effect
import HashMap
import HashRing
import List
import Option
import RegExp
import Scope
import String
import Trie

map_session : Int -> Int
let map_session n =
  let full =
    List.fold_left (fun acc i -> HashMap.insert (show i) [i] acc) HashMap.empty (List.range 0 n)
  HashMap.size (List.fold_left (fun acc i -> HashMap.remove (show i) acc) full (List.range 0 2))

trie_session : Int -> Int
let trie_session n =
  let full =
    List.fold_left
      (fun acc i -> Trie.insert (show (i * 7 % 10) ++ "/" ++ show i) [i] acc)
      (Trie.insert "" [0] Trie.empty)
      (List.range 0 n)
  Trie.size
    (List.fold_left (fun acc i -> Trie.insert (show i ++ "/new") [i] acc) full (List.range 0 3))

ring_session : Int -> Bool
let ring_session n =
  let full =
    List.fold_left
      (fun acc i -> HashRing.add { weight = Some 1.0 } ("node-" ++ show i) acc)
      (HashRing.make { baseWeight = Some 2 } ("ring/" ++))
      (List.range 0 n)
  HashRing.has "node-0"
    (List.fold_left (fun acc i -> HashRing.remove ("node-" ++ show i) acc) full (List.range 0 2))

primitives : Int -> Int
let primitives n =
  let (texts, numbers) = List.unzip (List.map (fun i -> (show i, i)) (List.range 0 n))
  let _ = Check.length_between 1 n
  let _ = Check.uuid None
  match RegExp.make "[0-9]" "" with
  | Ok digit -> List.length numbers + List.length (RegExp.match_all digit (String.join "," texts))
  | Err _ -> List.length numbers

finalizers : Int ->{State} Int
let finalizers n = scope {
  Scope.add_finalizer
    (task {
      Scope.add_finalizer_exit (fun cause -> ignore (Option.is_some cause))
    })
  n
}

record_update : Int -> (Int, Int)
let record_update n =
  let base = { count = n; name = show n; tags = [n] }
  let next = { ...base; tags = [n, n] }
  (List.length base.tags, List.length next.tags)

halved : Bytes -> Int
let halved bytes =
  let size = Bytes.length bytes
  let half = Option.with_default Bytes.empty (Bytes.slice (size / 2) size bytes)
  let one = Option.with_default Bytes.empty (Bytes.slice 1 2 half)
  Bytes.length half + List.sum (Bytes.to_list one)

quiet : Failure e -> Unit
let quiet _ = ()

// two fibers read parts of the same bytes, and one is stopped while it waits
byte_readers : Int ->{State, Async} Int
let byte_readers n =
  let whole = Bytes.encode_utf8 (String.repeat n "0123")
  let rest = Option.with_default Bytes.empty (Bytes.slice 1 (Bytes.length whole) whole)
  let never : Deferred.Deferred none Unit = Deferred.make ()
  let ends = scope owner {
    let waits = Fiber.spawn owner quiet (task {
      Deferred.await_ never
      halved rest
    })
    let reads = Fiber.spawn owner quiet (task {
      Effect.yield_now ()
      let first = halved rest
      Effect.yield_now ()
      first + halved whole
    })
    Effect.yield_now ()
    Fiber.interrupt waits
    Fiber.await_all [waits, reads]
  }
  List.sum (List.map (fun ex -> Option.with_default 0 (Exit.value ex)) ends)
"#;

const N: i32 = 4;

/// Runs one tier and returns what it leaves in the heap, or panics on a fault
/// other than the two the sweeps provoke.
fn leak(mut heap: Heap, run: impl FnOnce(&mut Heap) -> ProgramOutcome) -> Option<String> {
    match run(&mut heap) {
        ProgramOutcome::Returned(value) => heap.drop_value(value).expect("drop the result"),
        ProgramOutcome::Fault(Error::OutOfFuel | Error::LimitExceeded(LimitKind::HeapMemory)) => {}
        other => panic!("unexpected outcome: {other:?}"),
    }
    heap.finish().err().map(|error| format!("{error:?}"))
}

fn on_reference(heap: &mut Heap, program: &Program, entry: &Name, fuel: u64) -> ProgramOutcome {
    reference::execute_program_outcome(heap, program, entry, vec![Value::Int(N)], fuel).outcome
}

fn on_engine(heap: &mut Heap, prepared: &Prepared, fuel: u64) -> ProgramOutcome {
    let args = vec![Value::Int(N)];
    execute_prepared_outcome_measured(heap, prepared, args, fuel, HostMode::Deterministic)
        .0
        .outcome
}

fn limited(cap: usize) -> Heap {
    let mut heap = Heap::new();
    heap.set_byte_limit(Some(cap));
    heap
}

fn sweep(entry: &str) {
    let entry = Name::new("App.Exhaustion", entry);
    let program = lower_src(WORKLOADS, &[&entry]);
    let prepared = engine::prepare(&program, &entry).expect("prepare");

    let mut heap = Heap::new();
    let ProgramOutcome::Returned(value) = on_reference(&mut heap, &program, &entry, PLENTY) else {
        panic!("{entry:?} does not finish");
    };
    heap.drop_value(value).expect("drop the result");
    let peak = heap.peak_live_bytes();

    let mut leaks = Vec::new();
    for fuel in 1..measure_reference_fuel(&program, &entry, N, PLENTY) {
        let reference = leak(Heap::new(), |h| on_reference(h, &program, &entry, fuel));
        let engine = leak(Heap::new(), |h| on_engine(h, &prepared, fuel));
        leaks.extend(reference.map(|e| format!("Reference, fuel {fuel}: {e}")));
        leaks.extend(engine.map(|e| format!("Engine, fuel {fuel}: {e}")));
    }
    for cap in (0..=peak).step_by(8) {
        let reference = leak(limited(cap), |h| on_reference(h, &program, &entry, PLENTY));
        let engine = leak(limited(cap), |h| on_engine(h, &prepared, PLENTY));
        leaks.extend(reference.map(|e| format!("Reference, {cap} bytes: {e}")));
        leaks.extend(engine.map(|e| format!("Engine, {cap} bytes: {e}")));
    }
    assert!(leaks.is_empty(), "{entry:?} leaks:\n{}", leaks.join("\n"));
}

#[test]
fn a_map_session_leaves_nothing() {
    sweep("map_session");
}

#[test]
fn a_trie_session_leaves_nothing() {
    sweep("trie_session");
}

#[test]
fn a_ring_session_leaves_nothing() {
    sweep("ring_session");
}

#[test]
fn primitives_leave_nothing() {
    sweep("primitives");
}

#[test]
fn finalizers_leave_nothing() {
    sweep("finalizers");
}

#[test]
fn a_record_update_leaves_nothing() {
    sweep("record_update");
}

#[test]
fn readers_of_shared_bytes_leave_nothing() {
    sweep("byte_readers");
}
