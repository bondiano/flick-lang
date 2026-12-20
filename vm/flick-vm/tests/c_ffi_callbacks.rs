//! Callback trampoline, load-time `dlopen`/`dlsym` error, and `--deny ffi` sandbox tests (`#987`).
#![cfg(all(feature = "ffi", unix, not(target_arch = "wasm32")))]

mod c_ffi_support;

use c_ffi_support::{
    ALL_TIERS, ExecTier, assert_int_on_all_tiers, compile_vm_source, run_on_tier,
    run_sandboxed_on_tier,
};
use flick_vm::ffi::{FOREIGN_THREAD_CALLBACK_MESSAGE, FfiLinkErrorKind, link_program};
use flick_vm::reference::{Error, ProgramOutcome};
use flick_vm::sandbox::{Capability, CapabilitySet, SandboxConfig};
use flick_vm::stdlib::format_uncaught_cause;

#[test]
fn funcref_callbacks_run_repeatedly_on_owning_thread_and_refuse_foreign_pthread() {
    let cb_prog = compile_vm_source(
        r#"module App.Main exposing (main)

@c "struct"
type Vec2 = Vec2 Float Float

c_fold_range : Int -> Int -> Int -> FuncRef (Int -> Int -> Int) ->{IO} Int
foreign c_fold_range from "__FIXTURE_LIB__" "c_fold_range"

c_map_vec2_cb : Vec2 -> FuncRef (Vec2 -> Vec2) ->{IO} Vec2
foreign c_map_vec2_cb from "__FIXTURE_LIB__" "c_map_vec2_cb"

c_invoke_thunk_twice : FuncRef (Unit -> Int) ->{IO} Int
foreign c_invoke_thunk_twice from "__FIXTURE_LIB__" "c_invoke_thunk_twice"

step_twice : Int -> Int -> Int
let step_twice acc x = acc + x * 2

swap_vec : Vec2 -> Vec2
let swap_vec = fun
  | Vec2 x y -> Vec2 (x + y) (x - y)

main : Unit ->{IO} Int
let main () =
  let folded = c_fold_range 1 5 0 step_twice
  let ok_vec = match c_map_vec2_cb (Vec2 3.5 1.5) swap_vec with
    | Vec2 rx ry -> rx == 5.0 && ry == 2.0
  let thunk_sum = c_invoke_thunk_twice (fun () -> 15)
  if folded == 30 && ok_vec && thunk_sum == 30 then 77 else 0
"#,
    );
    assert_int_on_all_tiers(&cb_prog, 77);

    // Foreign OS thread (`pthread`) callback invocation must NOT unwind across C frames;
    // it returns cleanly to C and raises the documented defect on the owning VM.
    let pthread_prog = compile_vm_source(
        r#"module App.Main exposing (main)

c_call_on_pthread : FuncRef (Int -> Int) -> Int ->{IO} Int
foreign c_call_on_pthread from "__FIXTURE_LIB__" "c_call_on_pthread"

main : Unit ->{IO} Int
let main () = c_call_on_pthread (fun x -> x + 1) 41
"#,
    );
    for tier in ALL_TIERS {
        let (mut heap, report) = run_on_tier(&pthread_prog, tier);
        match report.outcome {
            ProgramOutcome::Failed(cause) => {
                let text = format_uncaught_cause(&heap, &cause);
                assert!(
                    text.contains(FOREIGN_THREAD_CALLBACK_MESSAGE),
                    "expected foreign-thread defect on {tier:?}, got: {text}"
                );
                heap.drop_cause(cause).expect("drop cause");
            }
            other => panic!("expected Failed defect on {tier:?}, got {other:?}"),
        }
        heap.finish()
            .expect("zero leaks after pthread callback refusal");
    }
}

#[test]
fn missing_library_and_missing_symbol_fail_at_load_time_with_binding_span_and_deny_ffi_blocks() {
    let missing_lib_src = r#"module App.Main exposing (main)

import Host
import Platform

bad_lib_call : Int -> Int
foreign pure bad_lib_call from "./definitely_missing_c_lib_987.so" "nope"

main : Unit ->{Host.Console} Int
let main () =
  let _ = Platform.stdout_line "MUST_NOT_RUN"
  bad_lib_call 1
"#;
    let missing_lib = compile_vm_source(missing_lib_src);
    let link_err = link_program(&missing_lib.program, CapabilitySet::all())
        .expect_err("missing library must fail at load time");
    assert!(matches!(
        link_err.kind,
        FfiLinkErrorKind::MissingLibrary { .. }
    ));
    assert_eq!(link_err.binding, "App.Main.bad_lib_call");
    let span = link_err.decl_span.expect("load error carries binding span");
    let snippet = &missing_lib_src[span.start as usize..span.end as usize];
    assert!(
        snippet.contains("bad_lib_call"),
        "expected span on bad_lib_call declaration, got `{snippet}`"
    );

    for tier in ALL_TIERS {
        let (mut heap, report) = run_on_tier(&missing_lib, tier);
        assert_eq!(
            report.stdout, "",
            "load-time failure on {tier:?} must happen before `main` runs"
        );
        match &report.outcome {
            ProgramOutcome::Fault(Error::NativeFfi(msg)) => {
                assert!(msg.contains("App.Main.bad_lib_call"), "{msg}");
            }
            other => panic!("expected NativeFfi fault on {tier:?}, got {other:?}"),
        }
        report.outcome.release(&mut heap).expect("release");
        heap.finish().expect("clean heap");
    }

    // `--deny ffi` / untrusted sandbox must refuse BEFORE `dlopen`!
    let denied_sandbox = SandboxConfig::unrestricted().deny(Capability::Ffi);
    let denied_link = link_program(&missing_lib.program, denied_sandbox.capabilities)
        .expect_err("denied ffi must fail before dlopen");
    assert_eq!(denied_link.kind, FfiLinkErrorKind::CapabilityDenied);
    for tier in [
        ExecTier::Reference,
        ExecTier::Engine,
        ExecTier::EngineNative,
    ] {
        let (mut heap, report) = run_sandboxed_on_tier(&missing_lib, tier, &denied_sandbox);
        assert_eq!(report.stdout, "");
        match &report.outcome {
            ProgramOutcome::Fault(Error::CapabilityDenied { capability, .. }) => {
                assert_eq!(*capability, Capability::Ffi);
            }
            other => panic!("expected CapabilityDenied(Ffi) on {tier:?}, got {other:?}"),
        }
        report.outcome.release(&mut heap).expect("release");
        heap.finish().expect("clean heap");
    }

    // Missing symbol in an existing C library also fails at load time with the binding's span.
    let missing_sym = compile_vm_source(
        r#"module App.Main exposing (main)

import Host
import Platform

missing_sym_fn : Int -> Int
foreign pure missing_sym_fn from "__FIXTURE_LIB__" "symbol_that_does_not_exist_987"

main : Unit ->{Host.Console} Int
let main () =
  let _ = Platform.stdout_line "MUST_NOT_RUN"
  missing_sym_fn 1
"#,
    );
    let sym_err = link_program(&missing_sym.program, CapabilitySet::all())
        .expect_err("missing symbol must fail at load time");
    assert!(matches!(
        sym_err.kind,
        FfiLinkErrorKind::MissingSymbol { .. }
    ));
    assert_eq!(sym_err.binding, "App.Main.missing_sym_fn");
    assert!(sym_err.decl_span.is_some());
    for tier in ALL_TIERS {
        let (heap, report) = run_on_tier(&missing_sym, tier);
        assert_eq!(report.stdout, "");
        assert!(matches!(
            report.outcome,
            ProgramOutcome::Fault(Error::NativeFfi(_))
        ));
        heap.finish().expect("clean heap");
    }
}
