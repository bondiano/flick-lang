//! What each part of a VM's storage took, as its embedder reads it after a run.

mod support;

use flick_core::ir::memory::{Name, Program};
use flick_vm_core::{ArenaBlock, StorageBytes, Value};
use flick_vm_engine::{execute_prepared_outcome, prepare};
use flick_vm_reference::{Heap, HostMode, ProgramOutcome};

const FUEL: u64 = 2_000_000_000;

const STORED: &str = r#"module Stored exposing (..)

import Arena
import Buffer
import Deferred
import Effect
import Fiber
import List
import Scope
import String

made : Unit ->{State, Scope s} Option (Arena.Placed s Buffer.Managed)
let made () =
  match (Arena.allocator Arena.managed_memory, Arena.budget 1024) with
  | (Ok source, Some limit) -> Result.to_option (Arena.make_in source limit)
  | _ -> None

cell : Arena.Placed s Buffer.Managed -> Int ->{State, Scope s} Int
let cell arena value =
  let layout = { element = Arena.i32; align = 4; capacity = Buffer.one }
  match Arena.buffer_in arena layout value with
  | Ok buffer -> List.sum (Arena.copy_out buffer)
  | Err _ -> 0

// eight buffers of one arena, and the arena under two names
one_arena : Unit ->{State; AppError} Unit
let one_arena () = scope {
  match made () with
  | None -> ()
  | Some arena ->
    let same = arena
    ignore (List.map (cell arena) (List.range 0 4))
    ignore (List.map (cell same) (List.range 0 4))
}

in_turn : Unit ->{State; AppError} Unit
let in_turn () =
  one_arena ()
  one_arena ()
  one_arena ()

nested : Unit ->{State; AppError} Unit
let nested () = scope {
  match made () with
  | None -> ()
  | Some arena ->
    one_arena ()
    ignore (cell arena 1)
}

text : Int -> String
let text n = if n == 0 then "end" else String.trim (text (n - 1))

depth : Int -> Int
let depth n = n + String.length (text n) - 3

quiet : Failure e -> Unit
let quiet _ = ()

waits : Int ->{State, Async} Unit
let waits count = scope owner {
  let gate : Deferred.Deferred none Unit = Deferred.make ()
  let wait _ = Fiber.spawn owner quiet (task { Deferred.await_ gate })
  let children = List.map wait (List.range 0 count)
  ignore (List.length children)
  Effect.yield_now ()
  ignore (Deferred.succeed () gate)
}

ten_wait : Unit ->{State, Async} Unit
let ten_wait () = waits 10

hundred_wait : Unit ->{State, Async} Unit
let hundred_wait () = waits 100
"#;

/// The storage of a run of `entry` on Reference and on the Engine.
fn stored(program: &Program, entry: &str) -> [StorageBytes; 2] {
    let entry = Name::new("Stored", entry);
    let run = |engine: bool| {
        let mut heap = Heap::new();
        let report = if engine {
            flick_vm_engine::execute_main_program_outcome(&mut heap, program, &entry, FUEL)
                .expect("prepared")
        } else {
            flick_vm_reference::execute_main_program_outcome(&mut heap, program, &entry, FUEL)
        };
        assert!(
            matches!(report.outcome, ProgramOutcome::Returned(Value::Unit)),
            "{report:?}"
        );
        heap.finish().expect("nothing is left");
        heap.storage()
    };
    [run(false), run(true)]
}

fn with_programs(check: impl Fn(&Program)) {
    let entries = [
        "one_arena",
        "in_turn",
        "nested",
        "depth",
        "ten_wait",
        "hundred_wait",
    ]
    .map(|entry| Name::new("Stored", entry));
    let compilation = support::compiled("Stored", STORED);
    for release in [false, true] {
        check(&support::lowered(&compilation, &entries, release).expect("lowered"));
    }
}

#[test]
fn an_arena_counts_once_while_it_is_open() {
    with_programs(|program| {
        let block = ArenaBlock::reserved_bytes_for(1024);
        let slots = ArenaBlock::max_requests(1024);
        let arena = [size_of::<Value>(), size_of::<u64>()].map(|slot| block + slots * slot);
        for (entry, at_once) in [("one_arena", 1), ("in_turn", 1), ("nested", 2)] {
            let backing = stored(program, entry).map(|storage| storage.backing);
            assert_eq!(backing, arena.map(|bytes| bytes * at_once), "{entry}");
        }
        let backing = stored(program, "ten_wait").map(|storage| storage.backing);
        assert_eq!(backing, [0; 2]);
    });
}

#[test]
fn calls_take_frames_and_registers_and_no_heap() {
    with_programs(|program| {
        let image = prepare(program, &Name::new("Stored", "depth")).expect("prepared");
        let [ten, many] = [10, 10_000].map(|depth| {
            let mut heap = Heap::new();
            let arguments = vec![Value::Int(depth)];
            let mode = HostMode::Deterministic;
            let report = execute_prepared_outcome(&mut heap, &image, arguments, FUEL, mode);
            assert!(
                matches!(report.outcome, ProgramOutcome::Returned(Value::Int(n)) if n == depth),
                "{report:?}"
            );
            heap.storage()
        });
        assert_eq!(ten.objects, many.objects);
        let [ten, many] = [ten, many].map(|storage| storage.machine.expect("the Engine"));
        assert!(many.frames > 100 * ten.frames, "{ten:?} {many:?}");
        assert!(many.registers > 100 * ten.registers, "{ten:?} {many:?}");
        assert_eq!(many.fibers, 0);
    });
}

#[test]
fn fibers_that_wait_are_counted_apart() {
    with_programs(|program| {
        let [ten, hundred] = ["ten_wait", "hundred_wait"]
            .map(|entry| stored(program, entry)[1].machine.expect(entry));
        assert!(ten.fibers > 0);
        assert!(hundred.fibers > 8 * ten.fibers, "{ten:?} {hundred:?}");
        assert_eq!(hundred.frames, ten.frames);
    });
}
