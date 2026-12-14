//! End-to-end Go codegen and execution tests for concrete typed Go function
//! signatures (`GoType::Fun`, `#1051`).

use std::env;
use std::fs;
use std::process;
use std::sync::atomic::{AtomicUsize, Ordering};

use flick_backend_go::specialize::SpecializeConfig;

use super::specialize_tests::{build_go_with, find_go_file, run_emitted_go};
use crate::build::Artifact;

fn run_go_status_and_output(artifacts: &[Artifact]) -> (bool, String, String) {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-go-fun-{}-{id}", process::id()));
    for art in artifacts {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write");
    }
    let out = super::tests::run_fixture(
        &dir.join("go/main"),
        &[("GOTOOLCHAIN", "local"), ("CGO_ENABLED", "0")],
    );
    let _ = fs::remove_dir_all(&dir);
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn typed_go_function_values_adapt_bidirectionally_and_avoid_apply() {
    let src = r"module App.Main exposing (main)

import Host
import List
import Platform
import Ref

add1 : Int -> Int
let add1 x = x + x + 1

add : Int -> Int -> Int
let add x y = x * 10 + y

apply_n : Int -> (Int -> Int) -> Int -> Int
let rec apply_n k f x = if k <= 0 then x else apply_n (k - 1) f (f x)

fold_pair : Int -> (Int -> Int -> Int) -> Int -> Int -> Int
let rec fold_pair k f a b = if k <= 0 then a else fold_pair (k - 1) f (f a b) b

consume_erased : List (Int -> Int) -> Int -> Int
let consume_erased fs x =
  match fs with
  | [f] -> apply_n 2 f x
  | _ -> x

map_with_typed_cb : (Int -> Int) -> List Int -> List Int
let map_with_typed_cb cb xs = List.map cb xs

fold_with_typed_cb : (Int -> Int -> Int) -> Int -> List Int -> Int
let fold_with_typed_cb cb init xs = List.fold_left cb init xs

eff_step : Ref Int -> Int ->{Host.Console; AppError} Int
let eff_step counter x =
  let cur = Ref.get counter
  let _ = Ref.set counter (cur + 1)
  x + cur

run_eff_fn : (Int ->{Host.Console; AppError} Int) -> Int ->{Host.Console; AppError} Int
let run_eff_fn f x = f x

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  let mut k = 10 + n
  let captured_partial = add k
  k = k + 100
  let direct1 = apply_n (2 + n) add1 5
  let direct2 = apply_n (2 + n) (add 1) 5
  let direct3 = fold_pair (1 + n) add 3 4
  let direct4 = captured_partial 7
  // Typed closure passed into #743 list fallback, then unboxed back into typed apply_n.
  let wrapped = Ref.make [fun x -> x * 2]
  let roundtrip = consume_erased (Ref.get wrapped) 7
  // Effectful function value preserves invocation fiber and Ref mutation.
  let ctr = Ref.make 100
  let eff_val = eff_step ctr
  let e1 = run_eff_fn eff_val 5
  let e2 = run_eff_fn eff_val 5
  // Typed GoType::Fun callback passed to List.map and List.fold_left without Apply/Apply2.
  let cb_fn = if n >= 0 then (_ * 2 + 1) else (* 3)
  let ys = map_with_typed_cb cb_fn [1, 2, 3]
  let bin_cb = if n >= 0 then (fun acc x -> acc * 10 + x) else (fun acc x -> acc - x + 1)
  let folded = fold_with_typed_cb bin_cb 0 ys
  Platform.stdout_line (show (direct1, direct2, direct3, direct4, roundtrip, e1, e2, k, folded))
";

    let (dbg_art, dbg_diags, _) = build_go_with(src, &[], false, &SpecializeConfig::default());
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let (rel_art, rel_diags, _) = build_go_with(src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");

    let rel_main = find_go_file(&rel_art, "m_App_Main.go");
    assert!(
        rel_main.contains("func F_App_Main__apply_n(fb *flickrt.Fiber,")
            && rel_main.contains("func(*flickrt.Fiber, int32) int32"),
        "expected typed FunRepr on apply_n:\n{rel_main}"
    );
    assert!(
        rel_main.contains("func F_App_Main__fold_pair(fb *flickrt.Fiber,")
            && rel_main.contains("func(*flickrt.Fiber, int32) func(*flickrt.Fiber, int32) int32"),
        "expected curried typed FunRepr on fold_pair:\n{rel_main}"
    );
    assert!(
        rel_main.contains("flickrt.ListMapSlice(") && rel_main.contains("flickrt.ListFoldSlice("),
        "expected typed ListMapSlice and ListFoldSlice:\n{rel_main}"
    );
    for fn_name in [
        "func F_App_Main__apply_n(",
        "func F_App_Main__fold_pair(",
        "func F_App_Main__run_eff_fn(",
        "func F_App_Main__main(",
    ] {
        let start = rel_main
            .find(fn_name)
            .unwrap_or_else(|| panic!("missing {fn_name} in:\n{rel_main}"));
        let rest = &rel_main[start..];
        let end = rest[1..].find("\nfunc ").map_or(rest.len(), |i| i + 1);
        let body = &rest[..end];
        assert!(
            !body.contains("flickrt.Apply"),
            "{fn_name} unexpectedly used flickrt.Apply:\n{body}"
        );
    }

    let dbg_out = run_emitted_go(&dbg_art);
    let rel_out = run_emitted_go(&rel_art);
    assert_eq!(dbg_out, rel_out);
    assert_eq!(rel_out.trim(), "(23, 25, 34, 107, 28, 105, 106, 110, 357)");
}

#[test]
fn nested_fun_repr_boxing_does_not_shadow_parameter_names() {
    let src = r"module App.Main exposing (main)

import Host
import List
import Platform
import Ref

id : a -> a
let id x = x

f1 : Int -> Int
let f1 x = (x + 1) * 1

wrap_erased : List ((Int -> Int) -> (Int -> Int)) -> (Int -> Int) -> (Int -> Int)
let wrap_erased fs g =
  match fs with
  | [f] -> f g
  | _ -> g

apply_fn : (Int -> Int) -> (Int -> Int)
let apply_fn f = fun x -> f (x + 2)

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  let g0 = id f1
  let id_ref = Ref.make [apply_fn]
  let g1 = id (wrap_erased (Ref.get id_ref) g0)
  Platform.stdout_line (show (g0 (2 + n), g1 (2 + n)))
";

    let (dbg_art, dbg_diags, _) = build_go_with(src, &[], false, &SpecializeConfig::default());
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let (rel_art, rel_diags, _) = build_go_with(src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");
    assert_eq!(run_emitted_go(&dbg_art), run_emitted_go(&rel_art));
    assert_eq!(run_emitted_go(&rel_art).trim(), "(3, 5)");
}

#[test]
fn nullary_and_local_functions_pass_as_typed_values_and_hashmap_callbacks() {
    let src = r"module App.Main exposing (main)

import EqHash
import HashMap
import Host
import List
import Platform

const42 : Unit -> Int
let const42 () = 42

call_thunk_n : Int -> (Unit -> Int) -> Int
let rec call_thunk_n k f = if k <= 0 then 0 else f () + call_thunk_n (k - 1) f

apply_int_n : Int -> (Int -> Int) -> Int -> Int
let rec apply_int_n k f x = if k <= 0 then x else apply_int_n (k - 1) f (f x)

modify_with : (Int -> Int) -> HashMap.HashMap EqHash.Canonical Int Int -> HashMap.HashMap EqHash.Canonical Int Int
let modify_with f m = HashMap.modify 1 f m

reduce_with : (Int -> Int -> Int -> Int) -> HashMap.HashMap EqHash.Canonical Int Int -> Int
let reduce_with f m = HashMap.reduce 0 f m

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  local_inc : Int -> Int
  let local_inc x = x + n + 1
  local_thunk : Unit -> Int
  let local_thunk () = n + 7
  let r1 = call_thunk_n (1 + n) const42
  let r2 = call_thunk_n (1 + n) local_thunk
  let r3 = apply_int_n (1 + n) local_inc 10
  let m0 = HashMap.empty |> HashMap.insert 1 10 |> HashMap.insert 2 20
  let m1 = modify_with local_inc m0
  let step = if n >= 0 then (fun acc v k -> acc + v + k) else (fun acc v _ -> acc + v)
  let total = reduce_with step m1
  Platform.stdout_line (show (r1, r2, r3, total))
";

    let (dbg_art, dbg_diags, _) = build_go_with(src, &[], false, &SpecializeConfig::default());
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let (rel_art, rel_diags, _) = build_go_with(src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");

    let rel_main = find_go_file(&rel_art, "m_App_Main.go");
    assert!(
        rel_main.contains("func F_App_Main__call_thunk_n(")
            && rel_main.contains("func(*flickrt.Fiber, flickrt.Value) int32")
            && rel_main.contains("flickrt.HashMapModifyInt(")
            && rel_main.contains("flickrt.HashMapReduceInt"),
        "expected typed nullary thunk signature and typed HashMap callbacks:\n{rel_main}"
    );
    assert!(
        !rel_main.contains("flickrt.Apply"),
        "unexpected flickrt.Apply in module:\n{rel_main}"
    );

    let dbg_out = run_emitted_go(&dbg_art);
    let rel_out = run_emitted_go(&rel_art);
    assert_eq!(dbg_out, rel_out);
    assert_eq!(rel_out.trim(), "(42, 7, 11, 34)");
}

#[test]
fn curried_application_preserves_left_to_right_stage_order_and_defects() {
    let apply_order_src = r#"module App.Main exposing (main)

import Host
import Int
import Platform

say : String ->{Host.Console} Unit
let say = Platform.stdout_line

early : Int -> Unit -> Int
let early n =
  let quotient = Int.unsafe_div 1 n
  fun () -> quotient

through : (Int -> Unit -> Int) ->{Host.Console} Int
let through f = f 0 (say "late")

main : Unit ->{Host.Console; AppError} Unit
let main () =
  say "before"
  ignore (through early)
"#;

    for release in [false, true] {
        let (art, diags, _) =
            build_go_with(apply_order_src, &[], release, &SpecializeConfig::default());
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let (ok, stdout, _stderr) = run_go_status_and_output(&art);
        assert!(!ok, "release={release} expected div0 defect");
        assert_eq!(stdout, "before\n", "release={release}: {stdout:?}");
    }

    let erased_defect_src = r#"module App.Main exposing (main)

import Host
import Int
import List
import Platform
import Ref

die_int : String -> Int
let die_int tag =
  if tag == "mk2_b" then Int.unsafe_rem 1 0 else Int.unsafe_div 1 0

mk2_erased_fn : Unit -> Int -> Int -> Int -> Int
let mk2_erased_fn () =
  fun a ->
    if a < 0 then fun _ _ -> 0
    else fun b ->
      if b == 2 then
        let _ = die_int "mk2_b"
        fun _ -> 0
      else (a + b +)

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  let f_ref = Ref.make [mk2_erased_fn ()]
  let r = match Ref.get f_ref with
    | [f] -> f (0 + n) 2 (die_int "arg3")
    | _ -> 0
  Platform.stdout_line (show r)
"#;

    for release in [false, true] {
        let (art, diags, _) = build_go_with(
            erased_defect_src,
            &[],
            release,
            &SpecializeConfig::default(),
        );
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let (ok, _stdout, stderr) = run_go_status_and_output(&art);
        assert!(!ok, "release={release} expected mk2_b defect");
        assert!(
            stderr.contains("Int.unsafe_rem") && !stderr.contains("Int.unsafe_div"),
            "release={release} evaluated arg3 before mk2_b: {stderr}"
        );
    }
}
