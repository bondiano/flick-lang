//! The C-ABI library written in Rust (`vm/tests/ffi-sample`) called from Flick
//! on every tier, on Linux, macOS and Windows (#1829).
#![cfg(all(feature = "ffi", not(target_arch = "wasm32")))]

mod c_ffi_support;

use c_ffi_support::{
    ALL_TIERS, assert_int_on_all_tiers, compile_sample_source, run_on_tier, run_sandboxed_on_tier,
};
use flick_vm::ffi::{FfiLinkErrorKind, link_program};
use flick_vm::reference::{Error, ProgramOutcome};
use flick_vm::runtime::{Runtime, Service};
use flick_vm::sandbox::{Capability, CapabilitySet, SandboxConfig};

const BINDINGS: &str = r#"module App.Main exposing (main)

import Bytes exposing (Bytes)
import Int64

@c "struct"
type Vec2 = Vec2 Float Float

@c from "./flick_test_ffi_sample" "sample_counter_free"
type Counter

sample_add : Int -> Int -> Int
foreign pure sample_add from "./flick_test_ffi_sample" "sample_add"

sample_mix : Int64 -> Float -> Bool -> Float
foreign pure sample_mix from "./flick_test_ffi_sample" "sample_mix"

sample_vec2_scale : Vec2 -> Float -> Vec2
foreign pure sample_vec2_scale from "./flick_test_ffi_sample" "sample_vec2_scale"

sample_sum_bytes : Bytes -> Int -> Int
foreign pure sample_sum_bytes from "./flick_test_ffi_sample" "sample_sum_bytes"

sample_counter_new : Int ->{IO} Counter
foreign sample_counter_new from "./flick_test_ffi_sample" "sample_counter_new"

sample_counter_add : Counter -> Int ->{IO} Int
foreign sample_counter_add from "./flick_test_ffi_sample" "sample_counter_add"

sample_counters_live : Unit ->{IO} Int
foreign sample_counters_live from "./flick_test_ffi_sample" "sample_counters_live"
  arity 0

sample_fold : Int -> Int -> Int -> FuncRef (Int -> Int -> Int) ->{IO} Int
foreign sample_fold from "./flick_test_ffi_sample" "sample_fold"
"#;

/// Each failed check sets its own bit, so a mismatch on one platform names it.
#[test]
fn rust_cdylib_scalars_structs_bytes_handles_and_callbacks_agree_on_every_tier() {
    let lowered = compile_sample_source(&format!(
        r"{BINDINGS}
step : Int -> Int -> Int
let step acc x = acc + x * 3

main : Unit ->{{IO, Async}} Int
let main () =
  let scalars = sample_add 40 2 == 42 && sample_mix 3i64 1.5 true == 4.5 && sample_mix 3i64 1.5 false == 3.0
  let structs = match sample_vec2_scale (Vec2 3.0 4.0) 2.0 with
    | Vec2 x y -> x == 6.0 && y == 8.0
  let bytes = match Bytes.from_list [1, 2, 3, 250] with
    | Ok bs -> sample_sum_bytes bs (Bytes.length bs) == 256
    | Err _ -> false
  let counted = scope s {{
    let c = sample_counter_new 10
    let _ = sample_counter_add c 5
    sample_counter_add c 1
  }}
  let handles = counted == 16 && sample_counters_live () == 0
  let callbacks = sample_fold 1 4 0 step == 30
  (if scalars then 0 else 1)
    + (if structs then 0 else 2)
    + (if bytes then 0 else 4)
    + (if handles then 0 else 8)
    + (if callbacks then 0 else 16)
"
    ));
    assert_int_on_all_tiers(&lowered, 0);
}

#[test]
fn a_missing_symbol_names_its_binding_and_deny_ffi_blocks_loading() {
    let lowered = compile_sample_source(&format!(
        r#"{BINDINGS}
sample_missing : Int -> Int
foreign pure sample_missing from "./flick_test_ffi_sample" "sample_symbol_that_does_not_exist"

main : Unit -> Int
let main () = sample_add (sample_missing 1) 1
"#
    ));
    let err = link_program(&lowered.program, CapabilitySet::all())
        .expect_err("a missing symbol fails at load time");
    assert!(
        matches!(err.kind, FfiLinkErrorKind::MissingSymbol { .. }),
        "{:?}",
        err.kind
    );
    assert_eq!(err.binding, "App.Main.sample_missing");
    for tier in ALL_TIERS {
        let (mut heap, report) = run_on_tier(&lowered, tier);
        match &report.outcome {
            ProgramOutcome::Fault(Error::NativeFfi(msg)) => {
                assert!(msg.contains("App.Main.sample_missing"), "{tier:?}: {msg}");
            }
            other => panic!("expected a NativeFfi fault on {tier:?}, got {other:?}"),
        }
        report.outcome.release(&mut heap).expect("release");
        heap.finish().expect("clean heap");
    }

    let denied = SandboxConfig::unrestricted().deny(Capability::Ffi);
    let err = link_program(&lowered.program, denied.capabilities)
        .expect_err("a denied `ffi` capability fails before loading");
    assert_eq!(err.kind, FfiLinkErrorKind::CapabilityDenied);
    for tier in ALL_TIERS {
        let (mut heap, report) = run_sandboxed_on_tier(&lowered, tier, &denied);
        match &report.outcome {
            ProgramOutcome::Fault(Error::CapabilityDenied { capability, .. }) => {
                assert_eq!(*capability, Capability::Ffi);
            }
            other => panic!("expected CapabilityDenied(Ffi) on {tier:?}, got {other:?}"),
        }
        report.outcome.release(&mut heap).expect("release");
        heap.finish().expect("clean heap");
    }
}

#[test]
fn an_ffi_build_provides_native_ffi_on_every_platform() {
    let runtime = Runtime::compiled();
    assert!(runtime.has(Service::NativeFfi), "{runtime:?}");
}
