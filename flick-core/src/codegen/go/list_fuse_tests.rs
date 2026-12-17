//! End-to-end Go codegen and debug-vs-release execution tests for `List`
//! combinator fusion outside `for` (#1053) and `List.map` over `List.range`
//! slice preallocation.

use flick_backend_go::specialize::SpecializeConfig;

use super::specialize_tests::{build_go_with, find_go_file, run_emitted_go};

#[test]
fn list_map_over_list_range_preallocates_typed_slice_without_list_range_slice() {
    let src = r"module App.Main exposing (main)

import Host
import Platform
import List

double_range : Int -> Int -> List Int
let double_range lo hi = List.map (* 2) (List.range lo hi)

piped_range : Int -> Int -> List Int
let piped_range lo hi = List.map (_ * 2 + 1) (hi |> List.range lo)

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = List.length (Platform.args ())
  let a = double_range (0 + n) (4 + n)
  let b = double_range (-2 + n) (2 + n)
  let c = double_range (5 + n) (2 + n)
  let d = piped_range (-1 + n) (3 + n)
  let e = piped_range (0 + n) (0 + n)
  Platform.stdout_line (show (a, b, c, d, e))
";

    let (dbg_art, dbg_diags, _) = build_go_with(src, &[], false, &SpecializeConfig::default());
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let (rel_art, rel_diags, _) = build_go_with(src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");

    let main_go = find_go_file(&rel_art, "m_App_Main.go");
    assert!(
        !main_go.contains("ListRangeSlice") && !main_go.contains("ListMapSlice"),
        "m_App_Main.go must not contain ListRangeSlice or ListMapSlice:\n{main_go}"
    );
    for name in ["double_range", "piped_range"] {
        let fn_body = main_go
            .split(&format!("func F_App_Main__{name}("))
            .nth(1)
            .and_then(|r| r.split("\nfunc ").next())
            .unwrap_or_else(|| panic!("missing {name} in:\n{main_go}"));
        assert!(
            fn_body.contains("make([]int32"),
            "{name} must preallocate []int32 directly:\n{fn_body}"
        );
    }

    let dbg_out = run_emitted_go(&dbg_art);
    let rel_out = run_emitted_go(&rel_art);
    assert_eq!(dbg_out, rel_out);
    assert_eq!(
        rel_out.trim(),
        "([0, 2, 4, 6], [-4, -2, 0, 2], [], [-1, 1, 3, 5], [])"
    );
}

#[test]
fn fused_list_pipelines_match_debug_on_go_for_all_combinators_and_short_circuits() {
    let src = r"module App.Main exposing (main)

import Host
import Platform
import List

sum_triples : Int -> Int
let sum_triples n =
  List.fold_left (+) 0 (List.filter (_ % 2 == 0) (List.map (* 3) (List.range 0 n)))

chain_let : Int -> Int
let chain_let n =
  let a = List.range 0 n
  let b = List.map (+ 1) a
  let c = List.filter_map (fun x -> if x % 2 == 0 then Some (x * 10) else None) b
  let d = List.take 4 c
  List.sum d

checks : Int -> (Int, Bool, Bool, Int, Int)
let checks n =
  let len = List.length (List.take 3 (List.filter (_ % 2 == 1) (List.range 0 n)))
  let any_hit = List.any (> 10) (List.map (* 3) (List.range 0 n))
  let all_pos = List.all (> 0) (List.map (+ 1) (List.range 0 n))
  let cnt = List.count_by (_ % 3 == 0) (List.map (* 2) (List.range 0 n))
  let take_zero = List.length (List.take 0 (List.map (+ 1) (List.range 0 n)))
  (len, any_hit, all_pos, cnt, take_zero)

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let n = 10 + List.length (Platform.args ())
  Platform.stdout_line (show (sum_triples n, chain_let n, checks n))
";

    let (dbg_art, dbg_diags, _) = build_go_with(src, &[], false, &SpecializeConfig::default());
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let (rel_art, rel_diags, _) = build_go_with(src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");

    let main_go = find_go_file(&rel_art, "m_App_Main.go");
    let sum_fn = main_go
        .split("func F_App_Main__sum_triples(")
        .nth(1)
        .and_then(|r| r.split("\nfunc ").next())
        .expect("sum_triples");
    for forbidden in [
        "ListRange",
        "ListMap",
        "ListFilter",
        "ListFold",
        "make([]",
        "append(",
    ] {
        assert!(
            !sum_fn.contains(forbidden),
            "unexpected {forbidden} in fused Go sum_triples:\n{sum_fn}"
        );
    }

    let dbg_out = run_emitted_go(&dbg_art);
    let rel_out = run_emitted_go(&rel_art);
    assert_eq!(dbg_out, rel_out);
    assert_eq!(rel_out.trim(), "(60, 200, (3, true, true, 4, 0))");
}

#[test]
fn throwing_map_and_throwing_filter_observe_same_failure_as_debug_on_go() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::{env, fs, process};

    use super::tests::run_fixture;
    use crate::build::Artifact;

    let src = r"module App.Main exposing (main, both_throw)

import Host
import Platform
import List

both_throw : List BigInt -> List BigInt
let both_throw xs =
  // Filter divides by zero on element 0 (0n), while map raises negative exponent on element 1 (-1n).
  // Without fusion (debug), map runs over all elements first and fails on negative exponent.
  List.filter (10n / _ > 0n) (List.map (if _1 < 0n then 2n ** _1 else _1) xs)

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let z = if List.is_empty (Platform.args ()) then 0n else 1n
  let xs = [0n + z, -1n + z]
  Platform.stdout_line (show (both_throw xs))
";

    let (dbg_art, dbg_diags, _) = build_go_with(src, &[], false, &SpecializeConfig::default());
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let (rel_art, rel_diags, _) = build_go_with(src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");

    let main_go = find_go_file(&rel_art, "m_App_Main.go");
    let fn_body = main_go
        .split("func F_App_Main__both_throw(")
        .nth(1)
        .and_then(|r| r.split("\nfunc ").next())
        .expect("both_throw");
    assert!(
        fn_body.matches("for ").count() >= 2
            || (fn_body.contains("ListMap") && fn_body.contains("ListFilter")),
        "expected separate map and filter passes for both_throw:\n{fn_body}"
    );

    let run_out = |artifacts: &[Artifact]| -> (bool, String) {
        static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("flick-go-fuse-err-{}-{id}", process::id()));
        for art in artifacts {
            let full = dir.join(&art.path);
            if let Some(parent) = full.parent() {
                fs::create_dir_all(parent).expect("mkdir");
            }
            fs::write(&full, &art.contents).expect("write artifact");
        }
        let out = run_fixture(
            &dir.join("go/main"),
            &[("GOTOOLCHAIN", "local"), ("CGO_ENABLED", "0")],
        );
        let _ = fs::remove_dir_all(&dir);
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };

    let (dbg_ok, dbg_err) = run_out(&dbg_art);
    let (rel_ok, rel_err) = run_out(&rel_art);
    assert!(
        !dbg_ok && !rel_ok,
        "expected both debug and release to fail"
    );
    assert!(
        dbg_err.contains("Exponent must be non-negative")
            && rel_err.contains("Exponent must be non-negative"),
        "expected negative-exponent failure from map before filter division by zero:\ndbg:\n{dbg_err}\nrel:\n{rel_err}"
    );
}

#[test]
fn tail_list_append_accumulates_in_place_and_keeps_caller_slice_immutable() {
    let src = r#"module App.Main exposing (main)

import Host
import List
import Platform

build_concat : List Int -> Int -> Int -> List Int
let rec build_concat acc i n =
  if i >= n then acc
  else build_concat (acc ++ [i]) (i + 1) n

build_append : List Int -> Int -> Int -> List Int
let rec build_append acc i n =
  if i >= n then acc
  else build_append (acc ++ [i, i + 10]) (i + 1) n

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let extra = if List.is_empty (Platform.args ()) then 0 else 1
  let base = [10, 20]
  let a = build_concat base 1 (4 + extra)
  let b = build_append base 7 (9 + extra)
  let c = a ++ [99]
  Platform.stdout_line (show base ++ "|" ++ show a ++ "|" ++ show b ++ "|" ++ show c)
"#;

    let (dbg_art, dbg_diags, _) = build_go_with(src, &[], false, &SpecializeConfig::default());
    assert!(dbg_diags.is_empty(), "{dbg_diags:#?}");
    let (rel_art, rel_diags, _) = build_go_with(src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "{rel_diags:#?}");

    let main_go = find_go_file(&rel_art, "m_App_Main.go");
    for name in [
        "func F_App_Main__build_concat",
        "func F_App_Main__build_append",
    ] {
        let fn_body = main_go
            .split(name)
            .nth(1)
            .and_then(|r| r.split("\nfunc ").next())
            .unwrap_or_else(|| panic!("missing {name} in:\n{main_go}"));
        assert!(
            fn_body.contains("= append(") && fn_body.contains("[:len("),
            "{name} should accumulate in a private growable slice and cap capacity on exit:\n{fn_body}"
        );
        assert!(
            !fn_body.contains("ListAppendSlice"),
            "{name} should avoid per-element ListAppendSlice bookkeeping:\n{fn_body}"
        );
    }

    let want = "[10, 20]|[10, 20, 1, 2, 3]|[10, 20, 7, 17, 8, 18]|[10, 20, 1, 2, 3, 99]\n";
    assert_eq!(run_emitted_go(&dbg_art), want);
    assert_eq!(run_emitted_go(&rel_art), want);
}
