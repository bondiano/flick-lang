//! What a turn of a loop over a buffer pool takes once the pool exists. Taking
//! and returning a slot reuses the storage of the pool and copies no element.
//! What is left are the wrappers around the result and the interpreter's own
//! requests, which these numbers pin.

// The counting allocator forwards every call to `System` unchanged.
#![allow(unsafe_code)]

mod support;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use flick_core::ir::memory::Name;
use flick_vm_engine::{execute_prepared_outcome, prepare};
use flick_vm_reference::{Heap, HostMode, ProgramOutcome, Value, execute_program_outcome};

const FUEL: u64 = 200_000_000;

/// The bytes of a slot. Nothing else a turn asks for is as large, so a request
/// of this size is a new backing block or a copy of a slot.
const SLOT: usize = 4096;

struct Counting;

thread_local! {
    static REQUESTS: Cell<usize> = const { Cell::new(0) };
    static SLOT_SIZED: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: every call is forwarded to `System` with the same arguments.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = REQUESTS.try_with(|count| count.set(count.get() + 1));
        if layout.size() >= SLOT {
            let _ = SLOT_SIZED.try_with(|count| count.set(count.get() + 1));
        }
        // SAFETY: the caller's contract for `alloc` is passed on unchanged.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` came from `System.alloc` with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

const POOLS: &str = r"module Pools exposing (..)

import Arena
import Buffer
import BufferPool exposing (BufferPool, Lease)
import Result

type alias Pool s = BufferPool s Buffer.Managed 4096 UInt8

size : Buffer.Size 4096
let size =
  let eight = Buffer.double (Buffer.double (Buffer.double Buffer.one))
  let half = Buffer.double (Buffer.double (Buffer.double eight))
  let most = Buffer.double (Buffer.double (Buffer.double half))
  Buffer.double (Buffer.double (Buffer.double most))

// a record for the pool, and one for each slot of 4096 bytes
two : Unit ->{State, Scope s} Option (Pool s)
let two () =
  match (Arena.allocator Arena.managed_memory, Arena.budget 8240) with
  | (Ok source, Some limit) ->
    match Arena.make_in source limit with
    | Ok arena ->
      let layout = { element = Arena.u8; align = 1; capacity = size }
      Result.to_option (BufferPool.make_in arena layout 2 0)
    | Err _ -> None
  | _ -> None

write_last : Lease t Buffer.Managed 4096 UInt8 ->{State} Lease t Buffer.Managed 4096 UInt8
let write_last lease =
  BufferPool.borrow lease (fun slot ->
    match Buffer.fin size 4095 with
    | Some last -> BufferPool.write last 7 slot
    | None -> ()
  )
  lease

type Turn = Idle | Take | Write

// how many turns found what they expect of a free slot
turns : Pool s -> Turn -> Int ->{State, Scope s} Int
let turns pool turn n =
  let mut taken = 0
  let mut left = n
  while left > 0 do
    match turn with
    | Idle -> ()
    | Take ->
      match BufferPool.acquire pool with
      | Ok lease ->
        BufferPool.release lease
        taken = taken + 1
      | Err BufferPool.Exhausted -> ()
    | Write ->
      match BufferPool.acquire pool with
      | Ok lease ->
        BufferPool.release (write_last lease)
        taken = taken + 1
      | Err BufferPool.Exhausted -> ()
    left = left - 1
  taken

with_free : Turn -> Int ->{State} Int
let with_free turn n = scope {
  match two () with
  | None -> -1
  | Some pool -> turns pool turn n
}

idle : Int ->{State} Int
let idle n = with_free Idle n

taken : Int ->{State} Int
let taken n = with_free Take n

written : Int ->{State} Int
let written n = with_free Write n

exhausted : Int ->{State} Int
let exhausted n = scope {
  match two () with
  | None -> -1
  | Some pool ->
    match (BufferPool.acquire pool, BufferPool.acquire pool) with
    | (Ok a, Ok b) ->
      let found = turns pool Take n
      BufferPool.release a
      BufferPool.release b
      found
    | (Ok a, Err _) ->
      BufferPool.release a
      -2
    | (Err _, Ok b) ->
      BufferPool.release b
      -3
    | (Err _, Err _) -> -4
}
";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Cost {
    /// Requests to the system for memory.
    requests: usize,
    /// Those of them that a slot would fit in.
    slot_sized: usize,
    /// Objects on the heap of the VM.
    objects: usize,
}

const fn cost(requests: usize, objects: usize) -> Cost {
    Cost {
        requests,
        slot_sized: 0,
        objects,
    }
}

/// Each entry, whether its turns find a free slot, and the cost of one turn on
/// Reference and on the Engine without native code. `idle` is the loop alone.
/// The numbers are exact, not limits: a change of a tier may move them.
const TURNS: [(&str, bool, Cost, Cost); 4] = [
    ("idle", false, cost(29, 1), cost(2, 0)),
    ("taken", true, cost(90, 7), cost(10, 3)),
    ("written", true, cost(175, 18), cost(20, 7)),
    ("exhausted", false, cost(89, 9), cost(8, 2)),
];

#[test]
fn a_turn_over_a_pool_takes_no_block_and_copies_no_slot() {
    let compilation = support::compiled("Pools", POOLS);
    let entries: Vec<Name> = (TURNS.iter())
        .map(|(entry, ..)| Name::new("Pools", entry))
        .collect();
    for release in [false, true] {
        let program = support::lowered(&compilation, &entries, release).expect("lowered");
        for (entry, (name, finds, reference, engine)) in entries.iter().zip(TURNS) {
            let bytecode = prepare(&program, entry).expect("prepared");
            let on_reference = one_turn(finds, |heap, arguments| {
                execute_program_outcome(heap, &program, entry, arguments, FUEL).outcome
            });
            let on_engine = one_turn(finds, |heap, arguments| {
                let mode = HostMode::Deterministic;
                execute_prepared_outcome(heap, &bytecode, arguments, FUEL, mode).outcome
            });
            let measured = (on_reference, on_engine);
            assert_eq!(measured, (reference, engine), "{name}, release {release}");
        }
    }
}

/// What one more turn takes, when every turn after the first takes the same.
fn one_turn(finds: bool, run: impl Fn(&mut Heap, Vec<Value>) -> ProgramOutcome) -> Cost {
    let total = |turns: i32| {
        let mut heap = Heap::new();
        let arguments = vec![Value::Int(turns)];
        let before = (REQUESTS.with(Cell::get), SLOT_SIZED.with(Cell::get));
        let outcome = run(&mut heap, arguments);
        let after = (REQUESTS.with(Cell::get), SLOT_SIZED.with(Cell::get));
        let ProgramOutcome::Returned(found) = outcome else {
            panic!("{outcome:?}");
        };
        assert_eq!(found, Value::Int(if finds { turns } else { 0 }));
        (
            after.0 - before.0,
            after.1 - before.1,
            heap.stats().allocations,
        )
    };
    let [start, one, many] = [10, 11, 1010].map(total);
    let cost = |turns, from: (usize, usize, usize), to: (usize, usize, usize)| {
        assert_eq!((to.0 - from.0) % turns, 0, "each turn asks for the same");
        Cost {
            requests: (to.0 - from.0) / turns,
            slot_sized: to.1 - from.1,
            objects: (to.2 - from.2) / turns,
        }
    };
    let turn = cost(1, start, one);
    assert_eq!(turn, cost(1000, start, many), "each turn takes the same");
    turn
}
