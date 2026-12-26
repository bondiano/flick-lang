//! Integration tests for bounded deferred drop work per frame (#1827):
//! - 1,000,000-element list and linked-chain drops free no more than a slice
//!   allows, and in a release build keep the longest single slice well inside
//!   an 8.3 ms frame budget, on both `Heap` and `FlatHeap`.
//! - Exact deterministic counters (`allocations`, `frees`, `drops`) match
//!   unbounded eager freeing and `finish()` proves zero leaked slots.
//! - C0-C6 finalizer and dropped-continuation LIFO order stays unchanged even
//!   under an extreme `drop_budget = Some(1)`.
//! - `EmbeddedVm` exposes `set_drop_budget` / `pending_drop_count` /
//!   `drain_drops` as a frame-boundary hook, and tight `byte_limit` allocations
//!   reclaim deferred drops on demand without false OOM.

mod embed_rust_support;

use std::time::{Duration, Instant};

use embed_rust_support::{compile_library_image, compile_module_bytes};
use flick_core::ir::memory::Name;
use flick_vm::embed::{CallOutcome, EmbedValue, EmbeddedVm};
use flick_vm::engine::execute_rooted_main_program_outcome as execute_engine_rooted_main;
use flick_vm::reference::{Heap, HostMode, Value, execute_rooted_main_program_outcome};
use flick_vm::sandbox::SandboxConfig;
use flick_vm_core::flat::{FlatHeap, FlatVal, TAG_LIST, intern_tag};
use flick_vm_core::{Data, ProgramOutcome};

const FRAME_BUDGET: Duration = Duration::from_micros(8_300);

/// Fails when the longest slice is over the frame budget, in a release build
/// only: with debug assertions the time says more about the runner than about
/// the heap. The nightly `fuzz` job runs the release build.
fn assert_within_frame_budget(what: &str, longest: Duration) {
    if !cfg!(debug_assertions) {
        assert!(
            longest < FRAME_BUDGET,
            "{what} longest slice {longest:?} exceeded {FRAME_BUDGET:?}"
        );
    }
}

#[test]
fn million_element_linked_chain_drops_within_frame_budget_on_heap_and_flat_heap() {
    const N: usize = 1_000_000;
    const SLICE: usize = 2_048;

    // 1. Reference `Heap`: 1,000,000-node linked chain.
    let mut heap = Heap::new();
    let mut node = Value::Int(0);
    for i in 0..N {
        node = heap.allocate(Data::Tagged {
            tag: "Node".to_owned(),
            ordinary_fields: 2,
            fields: vec![Value::Int(i32::try_from(i).unwrap_or(0)), node],
            layout: None,
        });
    }
    heap.set_drop_budget(Some(SLICE));
    let mut max_pause = Duration::ZERO;

    let t0 = Instant::now();
    heap.drop_value(node).expect("bounded initial drop");
    max_pause = max_pause.max(t0.elapsed());
    let mut freed = heap.stats().frees;
    assert!(freed <= SLICE, "the first slice freed {freed} objects");
    assert!(
        heap.pending_drop_count() > 0,
        "1M chain must defer remaining nodes"
    );

    let mut slices = 1usize;
    while heap.pending_drop_count() > 0 {
        let t = Instant::now();
        let drained = heap.drain_drops(SLICE).expect("bounded drain");
        max_pause = max_pause.max(t.elapsed());
        assert!(drained > 0 && drained <= SLICE);
        let frees = heap.stats().frees;
        assert!(frees - freed <= SLICE, "a slice freed {}", frees - freed);
        freed = frees;
        slices += 1;
    }
    assert!(
        slices > 100,
        "expected incremental draining, got {slices} slices"
    );
    assert_within_frame_budget("Heap 1M linked-chain", max_pause);
    let stats = heap.finish().expect("zero leaks on Heap");
    assert_eq!(stats.allocations, N);
    assert_eq!(stats.frees, N);
    assert_eq!(stats.drops, N);
    assert_eq!(stats.live_objects, 0);

    // 2. Engine `FlatHeap`: 1,000,000-node linked chain.
    let mut flat = FlatHeap::new();
    let tag = intern_tag("Node");
    let mut fnode = FlatVal::from_int(0);
    for i in 0..N {
        fnode = flat.construct_tagged(
            tag,
            2,
            &[FlatVal::from_int(i32::try_from(i).unwrap_or(0)), fnode],
        );
    }
    flat.set_drop_budget(Some(SLICE));
    let mut flat_max_pause = Duration::ZERO;

    let t0 = Instant::now();
    flat.drop_val(fnode).expect("bounded flat drop");
    flat_max_pause = flat_max_pause.max(t0.elapsed());
    let mut flat_freed = flat.stats().frees;
    assert!(
        flat_freed <= SLICE,
        "the first flat slice freed {flat_freed} objects"
    );
    assert!(
        flat.pending_drop_count() > 0,
        "1M flat chain must defer remaining nodes"
    );

    let mut flat_slices = 1usize;
    while flat.pending_drop_count() > 0 {
        let t = Instant::now();
        let drained = flat.drain_drops(SLICE).expect("bounded flat drain");
        flat_max_pause = flat_max_pause.max(t.elapsed());
        assert!(drained > 0 && drained <= SLICE);
        let frees = flat.stats().frees;
        assert!(
            frees - flat_freed <= SLICE,
            "a flat slice freed {}",
            frees - flat_freed
        );
        flat_freed = frees;
        flat_slices += 1;
    }
    assert!(flat_slices > 100);
    assert_within_frame_budget("FlatHeap 1M linked-chain", flat_max_pause);
    let fstats = flat.finish().expect("zero leaks on FlatHeap");
    assert_eq!(fstats.allocations, N);
    assert_eq!(fstats.frees, N);
    assert_eq!(fstats.drops, N);
    assert_eq!(fstats.live_objects, 0);
}

#[test]
fn million_element_flat_list_drops_within_frame_budget_with_exact_counters() {
    const N: usize = 1_000_000;
    const SLICE: usize = 4_096;
    // an element takes two steps: its entry goes, then the object it names
    const SHARE: usize = SLICE / 2;

    // 1M-element `$list` of boxed objects on `FlatHeap`.
    let mut flat = FlatHeap::new();
    let mut elems = Vec::with_capacity(N);
    for i in 0..N {
        elems.push(flat.from_int64(i64::try_from(i).unwrap_or(0)));
    }
    let list = flat.construct_tagged(TAG_LIST, N, &elems);

    flat.set_drop_budget(Some(SLICE));
    let mut max_pause = Duration::ZERO;
    let t0 = Instant::now();
    flat.drop_val(list).expect("bounded list drop");
    max_pause = max_pause.max(t0.elapsed());
    let mut freed = flat.stats().frees;
    assert!(freed <= SHARE, "the first slice freed {freed} objects");
    assert!(flat.pending_drop_count() > 900_000);

    while flat.pending_drop_count() > 0 {
        let t = Instant::now();
        let drained = flat.drain_drops(SLICE).expect("bounded list drain");
        max_pause = max_pause.max(t.elapsed());
        assert!(drained > 0 && drained <= SLICE);
        let frees = flat.stats().frees;
        assert!(frees - freed <= SHARE, "a slice freed {}", frees - freed);
        freed = frees;
    }
    assert_within_frame_budget("FlatHeap 1M list", max_pause);
    let stats = flat.finish().expect("zero leaks on FlatHeap 1M list");
    assert_eq!(stats.allocations, N + 1);
    assert_eq!(stats.frees, N + 1);
    assert_eq!(stats.drops, N + 1);
}

#[test]
fn deferred_drops_match_eager_counters_and_do_not_trigger_false_heap_limit() {
    const N: usize = 2_000;

    let mut eager = Heap::new();
    let mut n1 = Value::Int(0);
    for i in 0..N {
        n1 = eager.allocate(Data::Tagged {
            tag: "Box".to_owned(),
            ordinary_fields: 1,
            fields: vec![if i == 0 { Value::Int(1) } else { n1 }],
            layout: None,
        });
    }
    eager.drop_value(n1).expect("eager drop");
    let eager_stats = eager.finish().expect("eager zero leaks");

    let mut deferred = Heap::new();
    let mut n2 = Value::Int(0);
    for i in 0..N {
        n2 = deferred.allocate(Data::Tagged {
            tag: "Box".to_owned(),
            ordinary_fields: 1,
            fields: vec![if i == 0 { Value::Int(1) } else { n2 }],
            layout: None,
        });
    }
    let peak = deferred.live_bytes();
    deferred.set_byte_limit(Some(peak + 256));
    deferred.set_drop_budget(Some(1));
    deferred.drop_value(n2).expect("deferred drop");
    assert!(deferred.pending_drop_count() > 0);

    // Re-allocating another N-node chain under the same tight byte limit must
    // drain deferred drops on demand rather than failing with HeapMemory.
    let mut n3 = Value::Int(0);
    for i in 0..N {
        n3 = deferred
            .try_allocate(Data::Tagged {
                tag: "Box".to_owned(),
                ordinary_fields: 1,
                fields: vec![if i == 0 { Value::Int(1) } else { n3 }],
                layout: None,
            })
            .expect("allocation reclaims deferred drops before hitting byte limit");
    }
    deferred.drop_value(n3).expect("second deferred drop");
    deferred.drain_all_drops().expect("drain all");
    let deferred_stats = deferred.finish().expect("deferred zero leaks");

    assert_eq!(deferred_stats.allocations, eager_stats.allocations * 2);
    assert_eq!(deferred_stats.frees, eager_stats.frees * 2);
    assert_eq!(deferred_stats.drops, eager_stats.drops * 2);
}

#[test]
fn embedded_vm_frame_boundary_drain_and_clean_shutdown() {
    let source = r"
module App.Main exposing (drop_many)

type Chain = Leaf | Cons Int Chain

build : Int -> Chain -> Chain
let rec build n acc =
  if n <= 0 then acc
  else build (n - 1) (Cons n acc)

drop_many : Int -> Int
let drop_many n =
  let c = build n Leaf
  match c with
  | Leaf -> 0
  | Cons head _ -> head
";
    let bytes = compile_module_bytes("/App/Main.fl", source);

    let mut vm = EmbeddedVm::with_host_mode(HostMode::Deterministic, SandboxConfig::untrusted());
    vm.load_image_bytes(&bytes).expect("load image");
    vm.set_drop_budget(Some(16));
    let drop_many = vm.lookup_export("App.Main", "drop_many").expect("export");

    let outcome = vm
        .call(&drop_many, &[EmbedValue::Int(4_000)])
        .expect("call drop_many");
    assert_eq!(outcome, CallOutcome::Returned(EmbedValue::Int(1)));
    assert!(
        vm.pending_drop_count() > 0,
        "large dropped chain stays queued for host frame-boundary draining"
    );

    let mut total_drained = 0usize;
    while vm.pending_drop_count() > 0 {
        let step = vm.drain_drops(256).expect("drain slice");
        assert!(step > 0 && step <= 256);
        total_drained += step;
    }
    assert!(total_drained > 3_500);
    vm.shutdown().expect("zero leaks after drain");
}

#[test]
fn c0_c6_scope_finalizer_lifo_order_unchanged_under_budget_one() {
    let source = r#"
module App.Main exposing (main)

import Host
import Platform
import Scope

main : Unit ->{Host.Console} Unit
let main () =
  scope s {
    Scope.defer (fun _ -> Platform.stdout_line "f1")
    Scope.defer (fun _ -> Platform.stdout_line "f2")
    Scope.defer (fun _ -> Platform.stdout_line "f3")
    Platform.stdout_line "body"
  }
"#;
    let image = compile_library_image(&[("/App/Main.fl", source)]);
    let program = image.program();
    let entry = Name::new("App.Main", "main");
    let root = Name::new("Host", "live");

    // Reference with drop_budget = Some(1)
    let mut ref_heap = Heap::new();
    ref_heap.set_drop_budget(Some(1));
    let ref_report =
        execute_rooted_main_program_outcome(&mut ref_heap, program, &entry, &root, 1_000_000);
    assert!(matches!(
        ref_report.outcome,
        ProgramOutcome::Returned(Value::Unit)
    ));
    assert_eq!(ref_report.stdout, "body\nf3\nf2\nf1\n");
    ref_heap.drain_all_drops().expect("drain ref");
    ref_heap.finish().expect("zero ref leaks");

    // Engine with drop_budget = Some(1)
    let mut eng_heap = Heap::new();
    eng_heap.set_drop_budget(Some(1));
    let eng_report = execute_engine_rooted_main(&mut eng_heap, program, &entry, &root, 1_000_000)
        .expect("engine execute");
    assert!(matches!(
        eng_report.outcome,
        ProgramOutcome::Returned(Value::Unit)
    ));
    assert_eq!(eng_report.stdout, "body\nf3\nf2\nf1\n");
    eng_heap.drain_all_drops().expect("drain eng");
    eng_heap.finish().expect("zero eng leaks");
}
