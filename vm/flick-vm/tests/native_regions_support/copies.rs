//! What a native region call copies between the VM heap and the region's arena.

use std::slice;

use flick_core::ir::memory::Name;
use flick_vm::engine::native::{self, ExecutionCounters, RegionBailoutHook};
use flick_vm::reference::{Heap, HostMode, Value};

use super::native_regions_support::lower_source;

const COPIES_SRC: &str = r"
module Regions.Copies exposing (scalars, reads, swaps, labels)
import Int
scalars : Int -> Int
let scalars n = n * 100 + 7
reads : { a : Int; b : Int } -> Int
let reads r = r.a * 100 + r.b
swaps : { a : Int; b : Int } -> { a : Int; b : Int }
let swaps r = { a = r.b; b = r.a }
labels : { a : Int; b : Int } -> { a : String; b : Int }
let labels r = { a = Int.to_string r.a; b = r.b }
";

fn record(heap: &mut Heap) -> Value {
    heap.record(vec![
        ("a".to_owned(), Value::Int(2)),
        ("b".to_owned(), Value::Int(5)),
    ])
    .expect("alloc record")
}

fn counters(
    function: &str,
    arg: fn(&mut Heap) -> Value,
    hook: RegionBailoutHook,
) -> ExecutionCounters {
    let entry = Name::new("Regions.Copies", function);
    let program = lower_source(COPIES_SRC, slice::from_ref(&entry));
    let prepared = native::prepare(&program, &entry).expect("prepare");
    let mut heap = Heap::new();
    let args = vec![arg(&mut heap)];
    let run = native::execute_prepared_with_region_hook(
        &mut heap,
        &prepared,
        args,
        100_000,
        HostMode::Deterministic,
        hook,
    );
    let _ = run.report.outcome.release(&mut heap);
    heap.finish().expect("native zero leaks");
    run.counters
}

#[test]
fn region_copies_count_heap_objects_in_both_directions() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let over_heap = RegionBailoutHook::None;
    let with_arena = RegionBailoutHook::OnlyArena;
    for (function, arg, hook, copies) in [
        (
            "scalars",
            (|_| Value::Int(3)) as fn(&mut Heap) -> Value,
            over_heap,
            0,
        ),
        // records and text are read and made in the heap
        ("reads", record, over_heap, 0),
        ("swaps", record, over_heap, 0),
        ("labels", record, over_heap, 0),
        ("reads", record, with_arena, 1),
        ("swaps", record, with_arena, 2),
        ("labels", record, with_arena, 3),
    ] {
        let counters = counters(function, arg, hook);
        assert_eq!(
            (counters.region_calls, counters.region_bailouts),
            (1, 0),
            "{function}: {counters:?}"
        );
        assert_eq!(counters.region_copies, copies, "{function}: {counters:?}");
    }
}

#[test]
fn region_copies_include_the_arguments_of_a_call_that_bails_out() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let counters = counters("labels", record, RegionBailoutHook::ForceWasmGuard);
    // the function and the one for text that the Engine then calls
    assert_eq!(counters.region_bailouts, 2, "{counters:?}");
    assert_eq!(counters.region_copies, 1, "{counters:?}");
}
