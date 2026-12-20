//! Issue #1852 tests: convert untyped `List T` bindings once at binding instead
//! of calling `AsList*` on every `List.get` / `List.length`, type local
//! `Stmt::Fun` functions directly, and keep O(1) `listLength` / `listGet`
//! allocation-free on untyped values.

use super::specialize::SpecializeConfig;
use super::specialize_tests::{build_go_program, build_go_with, run_emitted_go};
use crate::build::Artifact;

fn find_go<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let paths: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {paths:?}")
        })
}

fn fn_block<'a>(src: &'a str, header_prefix: &str) -> &'a str {
    let start = src
        .find(header_prefix)
        .unwrap_or_else(|| panic!("missing `{header_prefix}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

/// Extracts the first `for { ... }` loop body inside `fn_src`.
fn first_for_loop(fn_src: &str) -> &str {
    let start = fn_src
        .find("\tfor {")
        .or_else(|| fn_src.find("\tfor "))
        .unwrap_or_else(|| panic!("missing `for` loop in:\n{fn_src}"));
    let rest = &fn_src[start..];
    let mut depth = 0usize;
    let mut opened = false;
    for (i, ch) in rest.char_indices() {
        match ch {
            '{' => {
                depth += 1;
                opened = true;
            }
            '}' => {
                depth = depth.saturating_sub(1);
                if opened && depth == 0 {
                    return &rest[..=i];
                }
            }
            _ => {}
        }
    }
    rest
}

fn assert_no_list_conv(label: &str, snippet: &str) {
    for forbidden in [
        "AsListInt",
        "AsListFloat",
        "AsListBool",
        "AsListString",
        "AsListCast",
        "AsListOrdering",
        "ListToGo",
        "BoxListInt",
        "BoxListFloat",
        "BoxListBool",
        "BoxListString",
        "BoxListDirect",
        "BoxListOrdering",
        "ListFromGo",
    ] {
        assert!(
            !snippet.contains(forbidden),
            "{label} unexpectedly contains `{forbidden}`:\n{snippet}"
        );
    }
}

#[test]
fn bytes_from_string_while_list_get_has_zero_list_conversions_in_loop() {
    let src = r#"module App.Main exposing (main, sum_bytes)

import Bytes
import Host
import List
import Option
import Platform

sum_bytes : String -> Int
let sum_bytes s =
  let bs = Bytes.from_string s
  let mut i = 0
  let mut acc = 0
  while i < List.length bs do {
    acc = acc + Option.with_default 0 (List.get i bs)
    i = i + 1
  }
  acc

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (sum_bytes "ABCD"))
"#;
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");
        let blk = fn_block(go, "func F_App_Main__sum_bytes(");
        let loop_body = first_for_loop(blk);
        assert_no_list_conv(&format!("sum_bytes loop (release={release})"), loop_body);
        assert_eq!(run_emitted_go(&art).trim(), "266", "release={release}");
    }
}

#[test]
fn list_map_effect_while_list_get_has_zero_list_conversions_in_loop() {
    let src = r"module App.Main exposing (main, sum_mapped)

import Host
import List
import Option
import Platform

sum_mapped : Int ->{} Int
let sum_mapped n =
  let xs = List.map_effect (_ * 2 + 1) (List.range 0 n)
  let mut i = 0
  let mut acc = 0
  while i < List.length xs do {
    acc = acc + Option.with_default 0 (List.get i xs)
    i = i + 1
  }
  acc

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (sum_mapped 10))
";
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");
        let blk = fn_block(go, "func F_App_Main__sum_mapped(");
        let loop_body = first_for_loop(blk);
        assert_no_list_conv(&format!("sum_mapped loop (release={release})"), loop_body);
        assert_eq!(run_emitted_go(&art).trim(), "100", "release={release}");
    }
}

#[test]
fn local_at_function_in_while_loop_is_typed_with_zero_conversions_in_loop() {
    let src = r#"module App.Main exposing (main, sum_via_at)

import Bytes
import Host
import List
import Option
import Platform

sum_via_at : String -> Int
let sum_via_at s =
  let cs = Bytes.from_string s
  let at xs i = Option.with_default 0 (List.get i xs)
  let mut i = 0
  let mut acc = 0
  while i < List.length cs do {
    acc = acc + at cs i
    i = i + 1
  }
  acc

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (sum_via_at "ABCD"))
"#;
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");
        let blk = fn_block(go, "func F_App_Main__sum_via_at(");
        let loop_body = first_for_loop(blk);
        assert_no_list_conv(&format!("sum_via_at loop (release={release})"), loop_body);
        assert!(
            !loop_body.contains("flickrt.Apply"),
            "sum_via_at loop (release={release}) should call typed local `at` directly:\n{loop_body}"
        );
        assert_eq!(run_emitted_go(&art).trim(), "266", "release={release}");
    }
}

#[test]
fn untyped_list_length_and_single_get_never_convert_whole_list() {
    let src = r#"module App.Main exposing (main, len_direct, len_loop, get_direct)

import Bytes
import Host
import List
import Option
import Platform

len_direct : String -> Int
let len_direct s =
  let a = List.length (Bytes.from_string s)
  let b = Bytes.from_string s |> List.length
  a + b

len_loop : String -> Int
let len_loop s =
  let bs = Bytes.from_string s
  let mut i = 0
  let mut acc = 0
  while i < List.length bs do {
    acc = acc + i
    i = i + 1
  }
  acc

get_direct : String -> Int
let get_direct s =
  let a = Option.with_default 0 (List.get 1 (Bytes.from_string s))
  let b = Option.with_default 0 (Bytes.from_string s |> List.get 2)
  a + b

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (len_direct "ABCD", len_loop "ABCD", get_direct "ABCD"))
"#;
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");
        for name in [
            "func F_App_Main__len_direct(",
            "func F_App_Main__len_loop(",
            "func F_App_Main__get_direct(",
        ] {
            let blk = fn_block(go, name);
            assert_no_list_conv(&format!("{name} (release={release})"), blk);
        }
        assert_eq!(
            run_emitted_go(&art).trim(),
            "(8, 6, 133)",
            "release={release}"
        );
    }
}

#[test]
fn pure_value_passthrough_does_not_emit_redundant_list_conversion() {
    let src = r#"module App.Main exposing (main, encode_b64)

import Bytes
import Host
import Platform

encode_b64 : String -> String
let encode_b64 s =
  let bs = Bytes.from_string s
  Bytes.to_base64url bs

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (encode_b64 "hello")
"#;
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");
        assert_no_list_conv(&format!("encode_b64 (release={release})"), go);
        assert_eq!(run_emitted_go(&art).trim(), "aGVsbG8", "release={release}");
    }
}

#[test]
fn destructured_and_lambda_untyped_lists_unbox_once_outside_loop() {
    let src = r#"module App.Main exposing (main, sum_pair, sum_opt, sum_lambda)

import Bytes
import Host
import List
import Option
import Platform
import String

make_pair : String -> (List Int, Int)
let make_pair = (Bytes.from_string _1, String.length _1)

sum_pair : String -> Int
let sum_pair s =
  let (xs, n) = make_pair s
  let mut i = 0
  let mut acc = 0
  while i < n do {
    acc = acc + Option.with_default 0 (List.get i xs)
    i = i + 1
  }
  acc

sum_opt : String -> Int
let sum_opt s =
  match Bytes.from_base64url s with
  | None -> 0
  | Some xs ->
    let mut i = 0
    let mut acc = 0
    while i < List.length xs do {
      acc = acc + Option.with_default 0 (List.get i xs)
      i = i + 1
    }
    acc

apply_fn : (List Int -> Int) -> List Int -> Int
let apply_fn f xs = f xs

sum_lambda : String -> Int
let sum_lambda s =
  let f = fun xs ->
    let mut i = 0
    let mut acc = 0
    while i < List.length xs do {
      acc = acc + Option.with_default 0 (List.get i xs)
      i = i + 1
    }
    acc
  apply_fn f (Bytes.from_string s)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (sum_pair "ABCD", sum_opt "QUJDRA", sum_lambda "ABCD"))
"#;
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");
        for name in [
            "func F_App_Main__sum_pair(",
            "func F_App_Main__sum_opt(",
            "func F_App_Main__sum_lambda(",
        ] {
            let blk = fn_block(go, name);
            let loop_body = first_for_loop(blk);
            assert_no_list_conv(&format!("{name} loop (release={release})"), loop_body);
        }
        assert_eq!(
            run_emitted_go(&art).trim(),
            "(266, 266, 266)",
            "release={release}"
        );
    }
}

#[test]
fn typed_local_fun_supports_recursion_partial_application_and_first_class_escape() {
    let src = r#"module App.Main exposing (main)

import Bytes
import Host
import List
import Option
import Platform

use_funs : String -> (Int, Int, List Int, List Int, Int)
let use_funs s =
  let cs = Bytes.from_string s
  let at xs i = Option.with_default 0 (List.get i xs)
  let double_plus_one x = x * 2 + 1
  tail_sum : Int -> Int -> Int
  let rec tail_sum i acc =
    if i >= List.length cs then acc else tail_sum (i + 1) (acc + at cs i)
  fib : Int -> Int
  let rec fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)
  let indices = [0, 1, 2, 3]
  let mapped_partial = List.map (at cs) indices
  let mapped_direct = List.map double_plus_one indices
  let escaped = at
  let from_escaped = escaped cs 2
  (tail_sum 0 0, fib 10, mapped_partial, mapped_direct, from_escaped)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (use_funs "ABCD"))
"#;
    let expected = "(266, 55, [65, 66, 67, 68], [1, 3, 5, 7], 67)";
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        assert_eq!(run_emitted_go(&art).trim(), expected, "release={release}");
    }
}

const ID_ERASED_GO: &str = r#"package main

import "flick.app/flickrt"

func IdErased(_ *flickrt.Fiber, v flickrt.Value) flickrt.Value {
	return v
}
"#;

#[test]
fn erased_destructure_and_all_opt_repr_list_get_avoid_whole_list_conversion() {
    let src = r#"module App.Main exposing (main, sum_erased_pair, sum_erased_opt, get_all_reprs)

import Bytes
import Host
import Int64
import List
import Option
import Platform
import Ref
import String

id_erased : a -> a
foreign pure id_erased from "./id_erased.mjs" "IdErased"

sum_erased_pair : String -> Int
let sum_erased_pair s =
  let (xs, n) = id_erased (Bytes.from_string s, String.length s)
  let mut i = 0
  let mut acc = 0
  while i < n do {
    acc = acc + Option.with_default 0 (List.get i xs)
    i = i + 1
  }
  acc

sum_erased_opt : String -> Int
let sum_erased_opt s =
  match id_erased (Some (Bytes.from_string s)) with
  | None -> 0
  | Some xs ->
    let mut i = 0
    let mut acc = 0
    while i < List.length xs do {
      acc = acc + Option.with_default 0 (List.get i xs)
      i = i + 1
    }
    acc

get_all_reprs : Unit ->{State} String
let get_all_reprs () =
  let r0 = Ref.make 7
  let r1 = Ref.make 9
  let gi = Option.with_default 0 (List.get 1 (id_erased [10, 20]))
  let gf = Option.with_default 0.0 (List.get 0 (id_erased [1.5, 2.5]))
  let gs = Option.with_default "" (List.get 1 (id_erased ["x", "ok"]))
  let gb = Option.with_default false (List.get 1 (id_erased [false, true]))
  let go_ = Option.with_default EQ (List.get 0 (id_erased [LT, GT]))
  let gbig = Option.with_default 0n (List.get 1 (id_erased [1n, 99n]))
  let gtup = Option.with_default (0, "") (List.get 0 (id_erased [(3, "t")]))
  let glist = Option.with_default [] (List.get 1 (id_erased [[1], [2, 3]]))
  let gopt = Option.with_default None (List.get 0 (id_erased [Some 4, None]))
  let gref = match List.get 1 (id_erased [r0, r1]) with | Some r -> Ref.get r | None -> 0
  let gi64 = Option.with_default 0i64 (List.get 1 (id_erased [1i64, 42i64]))
  show (gi, gf, gs, gb, go_, gbig, gtup, glist, gopt, gref, gi64)

main : Unit ->{State, Host.Console; AppError} Unit
let main () =
  let a = sum_erased_pair "ABCD"
  let b = sum_erased_opt "ABCD"
  let c = get_all_reprs ()
  Platform.stdout_line (show (a, b) ++ " " ++ c)
"#;
    let extra = [("src/App/id_erased.go", ID_ERASED_GO)];
    let expected = r#"(266, 266) (20, 1.5, "ok", true, LT, 99n, (3, "t"), [2, 3], Some 4, 9, 42)"#;
    for release in [false, true] {
        let (art, diags, _) = build_go_with(src, &extra, release, &SpecializeConfig::default());
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go_src = find_go(&art, "m_App_Main.go");
        for name in [
            "func F_App_Main__sum_erased_pair(",
            "func F_App_Main__sum_erased_opt(",
        ] {
            let blk = fn_block(go_src, name);
            let loop_body = first_for_loop(blk);
            assert_no_list_conv(&format!("{name} loop (release={release})"), loop_body);
        }
        assert_eq!(run_emitted_go(&art).trim(), expected, "release={release}");
    }
}

#[test]
fn effectful_local_fun_and_mutually_recursive_local_funs_compile_and_run() {
    let src = r#"module App.Main exposing (main)

import Bytes
import Host
import List
import Option
import Platform
import Ref

run_eff : String ->{State} (Int, List Int, Int)
let run_eff s =
  let cs = Bytes.from_string s
  let total = Ref.make 0
  let bump x =
    Ref.set total (Ref.get total + x)
    x + 1
  let mut i = 0
  while i < List.length cs do {
    ignore (bump (Option.with_default 0 (List.get i cs)))
    i = i + 1
  }
  let mapped = List.map_effect bump [10, 20]
  let deferred = task { bump 5 }
  let after_task = await deferred
  (Ref.get total, mapped, after_task)

main : Unit ->{State, Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (run_eff "AB"))
"#;
    let expected = "(166, [11, 21], 6)";
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        assert_eq!(run_emitted_go(&art).trim(), expected, "release={release}");
    }
}

#[test]
fn mutual_tail_rec_list_match_has_zero_list_conversions_in_group_loop() {
    let src = r#"module App.Main exposing (main)

import Host
import List
import Platform

rec {
  even_len : List a -> Bool
  let even_len xs =
    match xs with
    | [] -> true
    | [_, ...rest] -> odd_len rest

  odd_len : List a -> Bool
  let odd_len xs =
    let ys = xs
    match ys with
    | [] -> false
    | [_, ...rest] ->
      let next = rest
      even_len next
}

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let big = List.range 0 100000
  Platform.stdout_line (show (even_len big) ++ " " ++ show (odd_len [1, 2, 3]))
"#;
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");
        let blk = fn_block(go, "func G_App_Main__even_len");
        assert_no_list_conv(&format!("even_len group (release={release})"), blk);
        assert_eq!(
            run_emitted_go(&art).trim(),
            "true true",
            "release={release}"
        );
    }
}
