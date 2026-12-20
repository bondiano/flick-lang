//! Callbacks that C keeps after a call (#1829): `keep i` registers a
//! `FuncRef` with the Rust sample library, `release i` releases it, and a call
//! from C to a released or call-scoped callback fails on the VM before user
//! code continues, naming the binding.
#![cfg(all(feature = "ffi", not(target_arch = "wasm32")))]

mod c_ffi_support;

use c_ffi_support::{
    ALL_TIERS, assert_int_on_all_tiers, compile_sample_source, lock_c_state, run_on_tier,
};
use flick_vm::ffi::{FfiLinkErrorKind, link_program};
use flick_vm::reference::ProgramOutcome;
use flick_vm::sandbox::CapabilitySet;
use flick_vm::stdlib::format_uncaught_cause;

const BINDINGS: &str = r#"module App.Main exposing (main)

import Host
import Platform

sample_on : FuncRef (Int -> Int) ->{IO} Unit
foreign sample_on from "./flick_test_ffi_sample" "sample_on"
  keep 0

sample_on_scoped : FuncRef (Int -> Int) ->{IO} Unit
foreign sample_on_scoped from "./flick_test_ffi_sample" "sample_on"

sample_fire : Int ->{IO} Int
foreign sample_fire from "./flick_test_ffi_sample" "sample_fire"

sample_off : FuncRef (Int -> Int) ->{IO} Unit
foreign sample_off from "./flick_test_ffi_sample" "sample_off"
  release 0

sample_off_forgetful : FuncRef (Int -> Int) ->{IO} Unit
foreign sample_off_forgetful from "./flick_test_ffi_sample" "sample_off_forgetful"
  release 0

sample_reset : Unit ->{IO} Unit
foreign sample_reset from "./flick_test_ffi_sample" "sample_reset"

step : Int -> Int
let step = (+ 1)
"#;

/// Each failed check sets its own bit, so a mismatch on one platform names it.
#[test]
fn a_kept_callback_runs_until_it_is_released_on_every_tier() {
    let _c = lock_c_state();
    let lowered = compile_sample_source(&format!(
        r"{BINDINGS}
main : Unit ->{{IO}} Int
let main () =
  let _ = sample_reset ()
  let idle = sample_fire 1 == -1
  let _ = sample_on step
  let fired = sample_fire 20 == 21 && sample_fire 41 == 42
  let _ = sample_off step
  let off = sample_fire 1 == -1
  let _ = sample_on (fun x -> x * 2)
  let lambda = sample_fire 21 == 42
  let _ = sample_reset ()
  (if idle then 0 else 1)
    + (if fired then 0 else 2)
    + (if off then 0 else 4)
    + (if lambda then 0 else 8)
"
    ));
    assert_int_on_all_tiers(&lowered, 0);
}

/// Runs `main` on every tier and checks that it printed `BEFORE` only and
/// failed with a defect containing each of `expected`.
fn assert_fails_before_user_code_continues(main: &str, expected: &[&str]) {
    let lowered = compile_sample_source(&format!("{BINDINGS}\n{main}"));
    for tier in ALL_TIERS {
        let (mut heap, report) = run_on_tier(&lowered, tier);
        assert_eq!(report.stdout, "BEFORE\n", "{tier:?}");
        match report.outcome {
            ProgramOutcome::Failed(cause) => {
                let text = format_uncaught_cause(&heap, &cause);
                for part in expected {
                    assert!(text.contains(part), "{tier:?}: `{part}` in {text}");
                }
                heap.drop_cause(cause).expect("drop cause");
            }
            other => panic!("expected a defect on {tier:?}, got {other:?}"),
        }
        heap.finish()
            .unwrap_or_else(|e| panic!("heap leak on {tier:?}: {e}"));
    }
}

#[test]
fn a_call_after_release_fails_naming_both_bindings() {
    let _c = lock_c_state();
    assert_fails_before_user_code_continues(
        r#"main : Unit ->{IO, Host.Console} Int
let main () =
  let _ = sample_reset ()
  let _ = sample_on step
  let _ = sample_off_forgetful step
  let _ = Platform.stdout_line "BEFORE"
  let n = sample_fire 1
  let _ = Platform.stdout_line "MUST_NOT_RUN"
  n
"#,
        &[
            "parameter 0 of `App.Main.sample_on`",
            "released by `App.Main.sample_off_forgetful`",
        ],
    );
}

#[test]
fn a_call_after_a_call_scoped_callback_returned_fails_naming_its_binding() {
    let _c = lock_c_state();
    assert_fails_before_user_code_continues(
        r#"main : Unit ->{IO, Host.Console} Int
let main () =
  let _ = sample_reset ()
  let _ = sample_on_scoped step
  let _ = Platform.stdout_line "BEFORE"
  let n = sample_fire 1
  let _ = Platform.stdout_line "MUST_NOT_RUN"
  n
"#,
        &[
            "parameter 0 of `App.Main.sample_on_scoped`",
            "after that call returned",
        ],
    );
}

/// `keep` and `release` name a `FuncRef` parameter, once, and not both.
#[test]
fn a_wrong_keep_or_release_fails_before_main_naming_its_binding() {
    for word in [
        "keep 1",
        "release 1",
        "keep 0\n  keep 0",
        "keep 0\n  release 0",
    ] {
        let lowered = compile_sample_source(&format!(
            r#"{BINDINGS}
sample_bad : FuncRef (Int -> Int) -> Int ->{{IO}} Unit
foreign sample_bad from "./flick_test_ffi_sample" "sample_on"
  {word}

main : Unit ->{{IO}} Int
let main () =
  let _ = sample_bad step 1
  0
"#
        ));
        let err = link_program(&lowered.program, CapabilitySet::all())
            .expect_err("a wrong callback word fails at load time");
        assert!(
            matches!(err.kind, FfiLinkErrorKind::InvalidAbi { .. }),
            "{word}: {:?}",
            err.kind
        );
        assert_eq!(err.binding, "App.Main.sample_bad", "{word}");
    }
}
