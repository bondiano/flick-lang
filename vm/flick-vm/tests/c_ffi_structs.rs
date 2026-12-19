//! `@c "struct"` values through the Rust sample library (#1829): nested
//! structs by value and by pointer (`pointer i`, `pointer mut i`), and wrong
//! layouts that fail before `main` with a diagnostic naming the binding.
#![cfg(all(feature = "ffi", not(target_arch = "wasm32")))]

mod c_ffi_support;

use c_ffi_support::{
    ALL_TIERS, LoweredVm, assert_int_on_all_tiers, compile_sample_source,
    compile_sample_source_result, run_on_tier,
};
use flick_core::diagnostics::codes;
use flick_vm::engine::native::{self, ExecutionCounters};
use flick_vm::ffi::{FfiLinkErrorKind, link_program};
use flick_vm::reference::{Error, Heap, HostMode, ProgramOutcome, Value};
use flick_vm::sandbox::CapabilitySet;

const BINDINGS: &str = r#"module App.Main exposing (main)

import Host
import Platform
import UInt8

@c "struct"
type Vec2 = Vec2 Float Float

@c "struct"
type Rect = Rect Vec2 Vec2 UInt8

sample_rect_area : Rect -> Float
foreign pure sample_rect_area from "./flick_test_ffi_sample" "sample_rect_area"

sample_rect_grow : Rect -> Float -> Rect
foreign pure sample_rect_grow from "./flick_test_ffi_sample" "sample_rect_grow"

sample_rect_area_at : Rect -> Float
foreign pure sample_rect_area_at from "./flick_test_ffi_sample" "sample_rect_area_at"
  pointer 0

sample_rect_grow_at : Rect -> Float -> Rect
foreign pure sample_rect_grow_at from "./flick_test_ffi_sample" "sample_rect_grow_at"
  pointer mut 0

grown : Rect -> Bool
let grown = fun
  | Rect (Vec2 x0 y0) (Vec2 x1 y1) t ->
      x0 == -1.0 && y0 == -1.0 && x1 == 3.0 && y1 == 4.0 && UInt8.to_int t == 5
"#;

/// Runs `main` on the Engine and returns its `Int` and the run's counters.
fn engine_run(lowered: &LoweredVm) -> (i32, ExecutionCounters) {
    let prepared = match &lowered.root {
        Some(root) => native::prepare_rooted(&lowered.program, &lowered.entry, root),
        None => native::prepare(&lowered.program, &lowered.entry),
    }
    .expect("native prepare");
    let mut heap = Heap::new();
    let run = native::execute_prepared_with_counters(
        &mut heap,
        &prepared,
        vec![Value::Unit],
        u64::MAX,
        HostMode::LiveOs,
    );
    let ProgramOutcome::Returned(Value::Int(result)) = run.report.outcome else {
        panic!("expected an Int, got {:?}", run.report.outcome);
    };
    heap.finish().expect("no leaks");
    (result, run.counters)
}

/// Each failed check sets its own bit, so a mismatch on one platform names it.
#[test]
fn nested_structs_cross_by_value_and_by_pointer_on_every_tier() {
    let lowered = compile_sample_source(&format!(
        r"{BINDINGS}
main : Unit -> Int
let main () =
  let r = Rect (Vec2 0.0 0.0) (Vec2 2.0 3.0) 4u8
  let by_value = sample_rect_area r == 10.0 && grown (sample_rect_grow r 1.0)
  let by_pointer = sample_rect_area_at r == 10.0 && sample_rect_area_at (sample_rect_grow r 1.0) == 25.0
  let in_out = grown (sample_rect_grow_at r 1.0) && sample_rect_area r == 10.0
  (if by_value then 0 else 1) + (if by_pointer then 0 else 2) + (if in_out then 0 else 4)
"
    ));
    assert_int_on_all_tiers(&lowered, 0);
}

/// By value, a struct is copied out of the flat heap (1). By pointer, it is
/// also copied into its C buffer (2); `pointer mut` reads the change back out
/// of the buffer and into the flat heap (4). #2178 brings `pointer` to 0.
#[test]
fn structs_by_pointer_are_counted_as_copies() {
    let lowered = compile_sample_source(&format!(
        r"{BINDINGS}
main : Unit -> Int
let main () =
  let r = Rect (Vec2 0.0 0.0) (Vec2 2.0 3.0) 4u8
  if sample_rect_area_at r == 10.0 && grown (sample_rect_grow_at r 1.0) then 1 else 0
"
    ));
    let (result, counters) = engine_run(&lowered);
    assert_eq!(result, 1);
    assert_eq!(counters.ffi_calls, 2);
    assert_eq!(counters.ffi_copies, 2 + 4, "{counters:?}");
}

/// A `pointer` word that names no `@c "struct"` parameter or one parameter
/// twice, or a `pointer mut` whose result is another type, fails at load time.
#[test]
fn a_wrong_pointer_layout_fails_before_main_naming_its_binding() {
    for word in [
        "pointer 1",
        "pointer 2",
        "pointer 0\n  pointer 0",
        "pointer mut 0",
    ] {
        let lowered = compile_sample_source(&format!(
            r#"{BINDINGS}
sample_bad : Rect -> Float -> Float
foreign pure sample_bad from "./flick_test_ffi_sample" "sample_rect_area_at"
  {word}

main : Unit ->{{Host.Console}} Int
let main () =
  let _ = Platform.stdout_line "MUST_NOT_RUN"
  let _ = sample_bad (Rect (Vec2 0.0 0.0) (Vec2 1.0 1.0) 0u8) 1.0
  0
"#
        ));
        let err = link_program(&lowered.program, CapabilitySet::all())
            .expect_err("a wrong pointer layout fails at load time");
        assert!(
            matches!(err.kind, FfiLinkErrorKind::InvalidAbi { .. }),
            "{word}: {:?}",
            err.kind
        );
        assert_eq!(err.binding, "App.Main.sample_bad");
        for tier in ALL_TIERS {
            let (mut heap, report) = run_on_tier(&lowered, tier);
            assert_eq!(report.stdout, "", "{word} on {tier:?}");
            match &report.outcome {
                ProgramOutcome::Fault(Error::NativeFfi(msg)) => {
                    assert!(msg.contains("App.Main.sample_bad"), "{tier:?}: {msg}");
                }
                other => panic!("expected a NativeFfi fault on {tier:?}, got {other:?}"),
            }
            report.outcome.release(&mut heap).expect("release");
            heap.finish().expect("clean heap");
        }
    }
}

/// A parameter type without a C layout is refused at compile time, at the binding.
#[test]
fn a_type_without_a_c_layout_is_refused_at_the_binding() {
    let source = r#"module App.Main exposing (main)

type Pair = Pair Int Int

sample_pair : Pair -> Int
foreign pure sample_pair from "./flick_test_ffi_sample" "sample_add"

main : Unit -> Int
let main () = sample_pair (Pair 1 2)
"#;
    let Err(diagnostics) = compile_sample_source_result(source) else {
        panic!("a type without a C layout must be refused");
    };
    let refusal = diagnostics
        .iter()
        .find(|d| d.code == codes::F013)
        .unwrap_or_else(|| panic!("expected FLICK-F013, got {diagnostics:#?}"));
    let span = refusal.span.expect("the refusal has a span");
    let at = &source[span.start as usize..span.end as usize];
    assert!(
        at.contains("sample_pair"),
        "the span names the binding: `{at}`"
    );
}
