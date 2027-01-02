//! Integration tests for `flick_vm::embed` (#993, #1335):
//! safe Rust embedding API, checked value marshalling, host callback signature
//! verification, export lookup, and file/bytes image round-trips.

mod embed_rust_support;

use std::env;
use std::fs;
use std::process;
use std::sync::Arc;
use std::sync::atomic::{AtomicI32, Ordering};

use embed_rust_support::{compile_library_image, compile_module_bytes};
use flick_vm::embed::{
    CallOutcome, EmbedError, EmbedValue, EmbeddedVm, HostCallOutcome, same_signature,
};
use flick_vm::sandbox::SandboxConfig;

const GAME_SCORE_SRC: &str = r#"
module Game.Score exposing (apply_turn, constant_val, double_sum)

turn_bonus : () ->{} Int
foreign pure turn_bonus from "host" "turn_bonus"

constant_val : Int
let constant_val = 7

apply_turn : { score : Int; points : Int } ->{} Int
let apply_turn turn =
    turn.score + turn.points + turn_bonus ()

double_sum : Int -> Int -> Int
let double_sum a b =
    (a + b) * 2
"#;

#[test]
fn repeated_calls_recheck_arguments_identity_and_manifest() {
    use flick_vm::embed::device::Manifest;

    let image = compile_library_image(&[("/Game/Score.fl", GAME_SCORE_SRC)]);
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.load_image(&image).expect("load");
    let apply = vm.lookup_export("Game.Score", "apply_turn").expect("apply");
    let args = [EmbedValue::record([
        ("score", EmbedValue::Int(5)),
        ("points", EmbedValue::Int(3)),
    ])];
    assert!(matches!(
        vm.start_call(&apply, &args),
        Err(EmbedError::UnboundHostFunction { .. })
    ));
    vm.register_host_fn("host", "turn_bonus", "() -> Int", |_, _| {
        Ok(HostCallOutcome::Ready(EmbedValue::Int(2)))
    })
    .expect("register");
    assert_eq!(
        vm.call(&apply, &args).expect("first call"),
        CallOutcome::Returned(EmbedValue::Int(10))
    );
    assert!(matches!(
        vm.start_call(&apply, &[EmbedValue::Unit]),
        Err(EmbedError::TypeMismatch { .. })
    ));
    let mut missing = apply.clone();
    missing.module = "Other".into();
    assert!(matches!(
        vm.start_call(&missing, &args),
        Err(EmbedError::MissingExport { .. })
    ));
    assert_eq!(
        vm.call(&apply, &args).expect("repeat call"),
        CallOutcome::Returned(EmbedValue::Int(10))
    );
    vm.set_manifest(Manifest::default()).expect("revoke host");
    assert_eq!(
        vm.start_call(&apply, &args),
        Err(EmbedError::MissingService {
            service: "host".into(),
            function: "turn_bonus".into(),
        })
    );
    vm.shutdown().expect("zero leaks");
}

#[test]
fn revoking_a_capability_invalidates_a_successful_preflight() {
    use flick_vm::sandbox::Capability;

    let src = r#"
module NativeFfi exposing (read_abs)

native_c : Int ->{} Int
foreign pure native_c from "libc" "abs"

read_abs : Int ->{} Int
let read_abs x = native_c x
"#;
    let image = compile_library_image(&[("/NativeFfi.fl", src)]);
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted().allow(Capability::Ffi));
    vm.load_image(&image).expect("load");
    let read = vm.lookup_export("NativeFfi", "read_abs").expect("read_abs");
    // Get through preflight without invoking native code, even on builds without FFI.
    assert!(matches!(
        vm.start_call(&read, &[EmbedValue::Unit]),
        Err(EmbedError::TypeMismatch { .. })
    ));
    vm.set_sandbox(SandboxConfig::untrusted());
    assert!(matches!(
        vm.start_call(&read, &[EmbedValue::Unit]),
        Err(EmbedError::CapabilityDenied {
            capability: Capability::Ffi,
            ..
        })
    ));
    vm.shutdown().expect("zero leaks");
}

#[test]
fn two_turn_game_rule_and_exports_in_pure_sandbox() {
    let bytes = compile_module_bytes("/Game/Score.fl", GAME_SCORE_SRC);
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());

    let bonus_calls = Arc::new(AtomicI32::new(0));
    let bonus_counter = Arc::clone(&bonus_calls);
    vm.register_host_fn("host", "turn_bonus", "() -> Int", move |_ctx, args| {
        assert_eq!(args, &[EmbedValue::Unit]);
        bonus_counter.fetch_add(1, Ordering::Relaxed);
        Ok(HostCallOutcome::Ready(EmbedValue::Int(1)))
    })
    .expect("register turn_bonus");

    vm.load_image_bytes(&bytes).expect("load image bytes");

    let apply_turn = vm
        .lookup_export("Game.Score", "apply_turn")
        .expect("lookup apply_turn");
    assert_eq!(apply_turn.module, "Game.Score");
    assert_eq!(apply_turn.name, "apply_turn");
    assert_eq!(apply_turn.arity(), 1);
    assert!(same_signature(
        &apply_turn.display_type,
        "{ score : Int, points : Int } ->{} Int"
    ));

    let turn1 = EmbedValue::record([
        ("score", EmbedValue::Int(0)),
        ("points", EmbedValue::Int(2)),
    ]);
    assert_eq!(
        vm.call(&apply_turn, &[turn1]).expect("turn 1"),
        CallOutcome::Returned(EmbedValue::Int(3))
    );

    let turn2 = EmbedValue::record([
        ("score", EmbedValue::Int(3)),
        ("points", EmbedValue::Int(4)),
    ]);
    assert_eq!(
        vm.call(&apply_turn, &[turn2]).expect("turn 2"),
        CallOutcome::Returned(EmbedValue::Int(8))
    );
    assert_eq!(bonus_calls.load(Ordering::Relaxed), 2);

    // Multi-argument curried export.
    let double_sum = vm
        .lookup_export("Game.Score", "double_sum")
        .expect("lookup double_sum");
    assert_eq!(double_sum.arity(), 2);
    assert_eq!(
        vm.call(&double_sum, &[EmbedValue::Int(3), EmbedValue::Int(4)])
            .expect("double_sum"),
        CallOutcome::Returned(EmbedValue::Int(14))
    );

    // Missing export & non-function export errors.
    assert!(matches!(
        vm.lookup_export("Game.Score", "no_such_fn"),
        Err(EmbedError::MissingExport { .. })
    ));
    assert!(matches!(
        vm.lookup_export("Game.Score", "constant_val"),
        Err(EmbedError::NotAFunction { .. })
    ));

    // Arity and record field validation fail cleanly without panicking or leaking.
    assert!(matches!(
        vm.call(&apply_turn, &[]),
        Err(EmbedError::ArityMismatch {
            expected: 1,
            actual: 0,
            ..
        })
    ));
    let missing_field = EmbedValue::record([("score", EmbedValue::Int(1))]);
    assert!(matches!(
        vm.call(&apply_turn, &[missing_field]),
        Err(EmbedError::TypeMismatch { .. })
    ));
    let extra_field = EmbedValue::record([
        ("score", EmbedValue::Int(1)),
        ("points", EmbedValue::Int(2)),
        ("extra", EmbedValue::Int(3)),
    ]);
    assert!(matches!(
        vm.call(&apply_turn, &[extra_field]),
        Err(EmbedError::TypeMismatch { .. })
    ));
    let wrong_field = EmbedValue::record([
        ("score", EmbedValue::String("bad".into())),
        ("points", EmbedValue::Int(2)),
    ]);
    assert!(matches!(
        vm.call(&apply_turn, &[wrong_field]),
        Err(EmbedError::TypeMismatch { .. })
    ));

    vm.shutdown().expect("zero leaks on shutdown");
}

#[test]
fn load_image_file_round_trip() {
    let bytes = compile_module_bytes("/Game/Score.fl", GAME_SCORE_SRC);
    let path = env::temp_dir().join(format!(
        "flick_embed_test_{}_{}.fvm",
        process::id(),
        bytes.len()
    ));
    fs::write(&path, &bytes).expect("write temp image");

    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.load_image_file(&path).expect("load image file");
    let _ = fs::remove_file(&path);

    // Calling without registering `turn_bonus` fails with UnboundHostFunction.
    let apply_turn = vm
        .lookup_export("Game.Score", "apply_turn")
        .expect("lookup apply_turn");
    let arg = EmbedValue::record([
        ("score", EmbedValue::Int(1)),
        ("points", EmbedValue::Int(2)),
    ]);
    assert_eq!(
        vm.call(&apply_turn, &[arg]),
        Err(EmbedError::UnboundHostFunction {
            from: "host".into(),
            name: "turn_bonus".into(),
        })
    );
    vm.shutdown().expect("zero leaks on shutdown");
}

#[test]
fn host_signature_validation_both_orders_and_effects() {
    let src = r#"
module SigTest exposing (run_pure, run_async)

import Host exposing (Console)

compute : { a : Int; b : String } -> Int
foreign pure compute from "host:math" "compute"

fetch : Int ->{Console} Int
foreign fetch from "host:net" "fetch"

run_pure : Int -> Int
let run_pure x =
    compute { a = x; b = "ok" }

run_async : Int ->{Console} Int
let run_async x =
    fetch x
"#;
    let img = compile_library_image(&[("/SigTest.fl", src)]);

    // Order 1: register mismatched signature BEFORE load_image -> load_image fails.
    let mut vm1 = EmbeddedVm::new(SandboxConfig::untrusted());
    vm1.register_host_fn("host:math", "compute", "Int -> Int", |_, _| {
        Ok(HostCallOutcome::Ready(EmbedValue::Int(0)))
    })
    .expect("register before load");
    let res1 = vm1.load_image(&img);
    assert!(
        matches!(res1, Err(EmbedError::SignatureMismatch { .. })),
        "expected SignatureMismatch for wrong param type, got {res1:?}"
    );

    // Register effect mismatch (`->` vs `->{Console}`) BEFORE load_image -> fails.
    let mut vm2 = EmbeddedVm::new(SandboxConfig::untrusted());
    vm2.register_host_fn("host:net", "fetch", "Int -> Int", |_, _| {
        Ok(HostCallOutcome::Ready(EmbedValue::Int(0)))
    })
    .expect("register wrong effect");
    let res2 = vm2.load_image(&img);
    assert!(
        matches!(res2, Err(EmbedError::SignatureMismatch { .. })),
        "expected SignatureMismatch for wrong effect row, got {res2:?}"
    );

    // Order 2: load_image FIRST, then attempt bad registration -> rejected without mutating.
    let mut vm3 = EmbeddedVm::new(SandboxConfig::untrusted());
    vm3.load_image(&img).expect("load image");
    assert!(matches!(
        vm3.register_host_fn("host:math", "compute", "String -> Int", |_, _| {
            Ok(HostCallOutcome::Ready(EmbedValue::Int(0)))
        }),
        Err(EmbedError::SignatureMismatch { .. })
    ));
    // Reordered record fields & comma/semicolon normalization succeed.
    vm3.register_host_fn(
        "host:math",
        "compute",
        "{ b : String; a : Int } ->{} Int",
        |_, args| {
            let rec = args[0].as_record().expect("record");
            let a = rec.get("a").and_then(EmbedValue::as_int).expect("a");
            let b = rec.get("b").and_then(EmbedValue::as_str).expect("b");
            Ok(HostCallOutcome::Ready(EmbedValue::Int(
                a + i32::try_from(b.len()).expect("len"),
            )))
        },
    )
    .expect("register normalized record signature");
    let run_pure = vm3
        .lookup_export("SigTest", "run_pure")
        .expect("lookup run_pure");
    assert_eq!(
        vm3.call(&run_pure, &[EmbedValue::Int(10)]).expect("call"),
        CallOutcome::Returned(EmbedValue::Int(12))
    );
    vm3.shutdown().expect("zero leaks");
}

#[test]
fn round_trip_all_embed_value_variants_and_eff_auto_await() {
    let src = r"
module TypesTest exposing (Move(..), echo_all, make_eff)

import Bytes exposing (Bytes)

type Move = Step Int | Jump Int Int

echo_all : () -> Bool -> Int -> Int64 -> Float -> String -> Bytes -> List Int -> (Int, String) -> Option Int -> Result String Int -> Move -> { u : (); b : Bool; i : Int; i64 : Int64; f : Float; s : String; bs : Bytes; xs : List Int; pair : (Int, String); opt : Option Int; res : Result String Int; mv : Move }
let echo_all u b i i64 f s bs xs pair opt res mv =
    { u = u; b = b; i = i; i64 = i64; f = f; s = s; bs = bs; xs = xs; pair = pair; opt = opt; res = res; mv = mv }

make_eff : Int ->{} Int
let make_eff n =
    n + 5
";
    let img = compile_library_image(&[("/TypesTest.fl", src)]);
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.load_image(&img).expect("load image");

    let echo = vm
        .lookup_export("TypesTest", "echo_all")
        .expect("lookup echo_all");
    let args = vec![
        EmbedValue::Unit,
        EmbedValue::Bool(true),
        EmbedValue::Int(-42),
        EmbedValue::Int64(9_000_000_001),
        EmbedValue::Float(3.5),
        EmbedValue::String("hello-flick".into()),
        EmbedValue::Bytes(vec![1, 2, 255]),
        EmbedValue::List(vec![EmbedValue::Int(10), EmbedValue::Int(20)]),
        EmbedValue::Tuple(vec![EmbedValue::Int(9), EmbedValue::String("nine".into())]),
        EmbedValue::variant("Some", vec![EmbedValue::Int(77)]),
        EmbedValue::variant("Ok", vec![EmbedValue::Int(88)]),
        EmbedValue::variant("Jump", vec![EmbedValue::Int(3), EmbedValue::Int(4)]),
    ];
    let CallOutcome::Returned(EmbedValue::Record(out)) =
        vm.call(&echo, &args).expect("echo_all call")
    else {
        panic!("expected record return");
    };
    assert_eq!(out.get("u"), Some(&EmbedValue::Unit));
    assert_eq!(out.get("b"), Some(&EmbedValue::Bool(true)));
    assert_eq!(out.get("i"), Some(&EmbedValue::Int(-42)));
    assert_eq!(out.get("i64"), Some(&EmbedValue::Int64(9_000_000_001)));
    assert_eq!(out.get("f"), Some(&EmbedValue::Float(3.5)));
    assert_eq!(
        out.get("s"),
        Some(&EmbedValue::String("hello-flick".into()))
    );
    assert_eq!(out.get("bs"), Some(&EmbedValue::Bytes(vec![1, 2, 255])));
    assert_eq!(
        out.get("xs"),
        Some(&EmbedValue::List(vec![
            EmbedValue::Int(10),
            EmbedValue::Int(20)
        ]))
    );
    assert_eq!(
        out.get("pair"),
        Some(&EmbedValue::Tuple(vec![
            EmbedValue::Int(9),
            EmbedValue::String("nine".into())
        ]))
    );
    assert_eq!(
        out.get("opt").and_then(EmbedValue::as_variant),
        Some(("Prelude.Option.Some", &[EmbedValue::Int(77)][..]))
    );
    assert_eq!(
        out.get("res").and_then(EmbedValue::as_variant),
        Some(("Prelude.Result.Ok", &[EmbedValue::Int(88)][..]))
    );
    let (mv_tag, mv_fields) = out
        .get("mv")
        .and_then(EmbedValue::as_variant)
        .expect("mv variant");
    assert!(mv_tag == "Jump" || mv_tag.ends_with(".Jump"));
    assert_eq!(mv_fields, &[EmbedValue::Int(3), EmbedValue::Int(4)]);

    // Also test None and Err variants + Eff auto-await.
    let mut args2 = args;
    args2[9] = EmbedValue::variant("None", vec![]);
    args2[10] = EmbedValue::variant("Err", vec![EmbedValue::String("oops".into())]);
    args2[11] = EmbedValue::variant("TypesTest.Move.Step", vec![EmbedValue::Int(5)]);
    assert!(matches!(
        vm.call(&echo, &args2).expect("echo2"),
        CallOutcome::Returned(EmbedValue::Record(_))
    ));

    let make_eff = vm
        .lookup_export("TypesTest", "make_eff")
        .expect("lookup make_eff");
    assert_eq!(
        vm.call(&make_eff, &[EmbedValue::Int(37)])
            .expect("make_eff"),
        CallOutcome::Returned(EmbedValue::Int(42))
    );
    vm.shutdown().expect("zero leaks");
}

#[test]
fn an_embedded_call_refuses_a_function_whose_allocations_only_the_engine_checks() {
    let source = r"
module Game.Steps exposing (marked, plain)

@no_alloc
marked : Int -> Int
let marked x = x * 2

plain : Int -> Int
let plain x = x * 2
";
    let bytes = compile_module_bytes("/Game/Steps.fl", source);
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.load_image_bytes(&bytes).expect("load image bytes");
    let mut call = |name: &str| {
        let export = vm.lookup_export("Game.Steps", name).expect("the export");
        vm.call(&export, &[EmbedValue::Int(21)])
    };
    let refused = call("marked").expect("the marked call");
    assert!(
        matches!(&refused, CallOutcome::Fault(why) if why.contains("`@no_alloc`")),
        "{refused:?}"
    );
    // the refusal leaves the instance usable
    let answer = call("plain").expect("the plain call");
    assert_eq!(answer, CallOutcome::Returned(EmbedValue::Int(42)));
}

#[test]
fn integer_columns_are_opt_in_composable_and_bounded() {
    use flick_vm::embed::int_columns;
    let src = r#"
module Columns exposing (run, total)
import Bytes exposing (Bytes)

range : Int -> Int -> Bytes
foreign pure range from "host:int-columns" "range"

multiply : Int -> Bytes -> Bytes
foreign pure multiply from "host:int-columns" "multiply"

sort : Bytes -> Bytes
foreign pure sort from "host:int-columns" "sort"

decimal_pairs : Bytes -> Bytes -> Bytes
foreign pure decimal_pairs from "host:int-columns" "decimal_pairs"

sum : Bytes -> Int
foreign pure sum from "host:int-columns" "sum"

run : Int -> Bytes
let run n =
    let keys = range 0 n
    decimal_pairs keys (sort (multiply (0 - 2) keys))

total : Bytes -> Int
let total xs = sum xs
"#;
    let img = compile_library_image(&[("/Columns.fl", src)]);
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.load_image(&img).expect("load");
    let run = vm.lookup_export("Columns", "run").expect("run");
    let total = vm.lookup_export("Columns", "total").expect("total");
    let args = [EmbedValue::Int(2)];
    assert!(matches!(
        vm.call(&run, &args),
        Err(EmbedError::UnboundHostFunction { .. })
    ));
    int_columns::register(&mut vm).expect("register");
    assert_eq!(
        vm.call(&run, &args).expect("packed rows"),
        CallOutcome::Returned(EmbedValue::Bytes(b"\0\0\0\0\x02-2\x01\0\0\0\x010".to_vec()))
    );
    for n in [65_537, i32::MAX] {
        assert!(matches!(
            vm.call(&run, &[EmbedValue::Int(n)]),
            Ok(CallOutcome::Fault(_))
        ));
    }
    assert!(matches!(
        vm.call(&total, &[EmbedValue::Bytes(vec![1])]),
        Ok(CallOutcome::Fault(_))
    ));
    assert_eq!(
        vm.call(&total, &[EmbedValue::Bytes(vec![1, 0, 0, 0])])
            .expect("after rejection"),
        CallOutcome::Returned(EmbedValue::Int(1))
    );
    vm.shutdown().expect("zero leaks");
}

#[test]
fn conflicting_column_signature_leaves_other_bindings_untouched() {
    let src = r#"
module Conflict exposing (make, bad)
import Bytes exposing (Bytes)

range : Int -> Int -> Bytes
foreign pure range from "host:int-columns" "range"

sum : Bytes -> String
foreign pure sum from "host:int-columns" "sum"

make : Int -> Bytes
let make n = range 0 n

bad : Bytes -> String
let bad xs = sum xs
"#;
    let image = compile_library_image(&[("/Conflict.fl", src)]);
    let mut vm = EmbeddedVm::new(SandboxConfig::untrusted());
    vm.load_image(&image).expect("load");
    assert!(matches!(
        flick_vm::embed::int_columns::register(&mut vm),
        Err(EmbedError::SignatureMismatch { .. })
    ));
    let make = vm.lookup_export("Conflict", "make").expect("make");
    assert!(matches!(
        vm.start_call(&make, &[EmbedValue::Int(1)]),
        Err(EmbedError::UnboundHostFunction { .. })
    ));
    vm.shutdown().expect("zero leaks");
}
