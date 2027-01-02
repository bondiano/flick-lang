//! Issue #1781 regression tests: uncurried local `Stmt::Fun` loops with fiber
//! omission, acyclic top-level function alias resolution, and post-specialization
//! inlining of tiny `$s_` helpers into non-`$s_` built-in callers.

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

#[test]
fn non_escaping_multi_arg_local_rec_uncurries_and_omits_fiber_when_pure() {
    let src = r"module App.Main exposing (main, scan_cursor, effectful_loop)

import Host
import Platform
import Ref

type alias Cursor = {
  pos : Int
  limit : Int
  step : Int
}

scan_cursor : Int -> Int
let scan_cursor n =
  let c0 = { pos = 0; limit = n; step = 2 }
  go : Cursor -> Int -> Int -> Int -> Int
  let go cur acc bonus weight =
    if cur.pos >= cur.limit then
      acc + bonus
    else
      let next = { ...cur; pos = cur.pos + cur.step }
      go next (acc + cur.pos * weight) (bonus + 1) weight
  go c0 0 0 3

effectful_loop : Int ->{State} Int
let effectful_loop n =
  let total = Ref.make 0
  feed : Int -> Int ->{State} Int
  let feed i step =
    if i >= n then
      Ref.get total
    else
      Ref.set total (Ref.get total + i)
      feed (i + step) step
  feed 0 2

main : Unit ->{State, Host.Console; AppError} Unit
let main () =
  let n = Ref.get (Ref.make 10)
  let a = scan_cursor n
  let b = effectful_loop n
  Platform.stdout_line (show (a, b))
";
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");

        let scan_blk = fn_block(go, "func F_App_Main__scan_cursor(");
        assert!(
            !scan_blk.contains("flickrt.Fn") && !scan_blk.contains("flickrt.Apply"),
            "scan_cursor (release={release}) must not allocate Fn or Apply:\n{scan_blk}"
        );
        assert!(
            !scan_blk.contains("func(*flickrt.Fiber,"),
            "pure fiber-free local rec `go` (release={release}) must omit *flickrt.Fiber:\n{scan_blk}"
        );
        assert!(
            scan_blk.contains("var l_go func(") && scan_blk.contains("for {"),
            "scan_cursor (release={release}) must emit typed local tail loop:\n{scan_blk}"
        );

        let eff_blk = fn_block(go, "func F_App_Main__effectful_loop(");
        assert!(
            !eff_blk.contains("flickrt.Fn")
                && !eff_blk.contains("flickrt.Apply")
                && !eff_blk.contains("flickrt.DirectOp"),
            "effectful_loop (release={release}) must uncurry local rec without Fn/Apply:\n{eff_blk}"
        );
        assert!(
            eff_blk.contains("var l_feed func(*flickrt.Fiber, int32, int32) int32")
                && eff_blk.contains("flickrt.Check(fb)"),
            "effectful local rec `feed` (release={release}) must keep *flickrt.Fiber and Check(fb):\n{eff_blk}"
        );

        assert_eq!(run_emitted_go(&art).trim(), "(65, 20)", "release={release}");
    }
}

#[test]
fn top_level_function_alias_chain_calls_target_directly_without_boxing_cursor() {
    let inner = r"module App.Inner exposing (Cursor, peek_cursor, advance)

type alias Cursor = {
  pos : Int
  len : Int
}

peek_cursor : Cursor -> Int
let peek_cursor c = c.pos * 10 + c.len

advance : Cursor -> Int -> Cursor
let advance c n = { ...c; pos = c.pos + n }
";
    let mid = r"module App.Mid exposing (peek, bump)

import App.Inner

peek : App.Inner.Cursor -> Int
let peek = App.Inner.peek_cursor

bump : App.Inner.Cursor -> Int -> App.Inner.Cursor
let bump = App.Inner.advance
";
    let main_src = r"module App.Main exposing (main, use_aliases)

import App.Inner
import App.Mid
import Host
import List
import Platform
import Ref

peek2 : App.Inner.Cursor -> Int
let peek2 = App.Mid.peek

bump2 : App.Inner.Cursor -> Int -> App.Inner.Cursor
let bump2 = App.Mid.bump

base_cursor : App.Inner.Cursor
let base_cursor = { pos = 2; len = 7 }

base_copy : App.Inner.Cursor
let base_copy = base_cursor

use_aliases : Int -> (Int, List Int)
let use_aliases delta =
  let c1 = bump2 base_copy delta
  let c2 = App.Mid.bump c1 1
  let direct = peek2 c1 + App.Mid.peek c2
  let mapped = List.map peek2 [c1, c2]
  (direct, mapped)

run_app : Unit ->{State, Host.Console; AppError} Unit
let run_app () =
  let delta = Ref.get (Ref.make 3)
  Platform.stdout_line (show (use_aliases delta))

main : Unit ->{State, Host.Console; AppError} Unit
let main = run_app
";
    let extra = [("src/App/Inner.fl", inner), ("src/App/Mid.fl", mid)];
    for release in [false, true] {
        let (art, diags, _) =
            build_go_with(main_src, &extra, release, &SpecializeConfig::default());
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go_main = find_go(&art, "m_App_Main.go");
        let go_mid = find_go(&art, "m_App_Mid.go");

        assert!(
            !go_mid.contains("V_App_Mid__peek") && !go_mid.contains("V_App_Mid__bump"),
            "m_App_Mid.go (release={release}) must not emit alias vars:\n{go_mid}"
        );
        assert!(
            !go_main.contains("V_App_Main__peek2")
                && !go_main.contains("V_App_Main__bump2")
                && !go_main.contains("V_App_Main__main"),
            "m_App_Main.go (release={release}) must not emit function alias vars:\n{go_main}"
        );
        let blk = fn_block(go_main, "func F_App_Main__use_aliases(");
        assert!(
            !blk.contains("flickrt.Apply"),
            "use_aliases (release={release}) must not emit flickrt.Apply:\n{blk}"
        );
        assert!(
            blk.contains("F_App_Inner__peek_cursor(") && blk.contains("F_App_Inner__advance("),
            "use_aliases (release={release}) must call underlying typed functions directly:\n{blk}"
        );
        assert_eq!(
            run_emitted_go(&art).trim(),
            "(124, [57, 67])",
            "release={release}"
        );
    }
}

#[test]
fn fln_release_inlines_option_with_default_resolves_lex_aliases_and_uncurries_read_rest() {
    let src = r#"module App.Main exposing (main)

import Fln.Codec
import Host
import List
import Platform

type alias Entry = {
  id : Int
  name : String
  tags : List String
  note : Option String
} deriving Schema

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let schema = Schema.list Entry.schema
  let input = [
    { id = 1; name = "alpha"; tags = ["x", "y"]; note = Some "ok" },
    { id = 2; name = "beta"; tags = []; note = None }
  ]
  match Fln.Codec.encode schema input with
  | Err _ -> Platform.stdout_line "encode-err"
  | Ok text ->
    match Fln.Codec.decode schema text with
    | Err _ -> Platform.stdout_line "decode-err"
    | Ok decoded -> Platform.stdout_line (show (List.length decoded))
"#;
    let (debug_art, debug_diags) = build_go_program(src, false);
    assert!(debug_diags.is_empty(), "debug: {debug_diags:#?}");
    let debug_out = run_emitted_go(&debug_art);

    let (rel_art, rel_diags) = build_go_program(src, true);
    assert!(rel_diags.is_empty(), "release: {rel_diags:#?}");
    let rel_out = run_emitted_go(&rel_art);
    assert_eq!(debug_out.trim(), "2");
    assert_eq!(rel_out.trim(), debug_out.trim());

    let fln_fast = find_go(&rel_art, "m_Fln_Fast.go");
    assert!(
        !fln_fast.contains("__with_default_x24_s_"),
        "m_Fln_Fast.go must inline tiny Option.with_default$s_* helpers:\n{fln_fast}"
    );

    let fln_lex = find_go(&rel_art, "m_Fln_Lex.go");
    assert!(
        !fln_lex.contains("V_Fln_Lex__peek") && !fln_lex.contains("V_Fln_Lex__bump"),
        "m_Fln_Lex.go must not emit alias variables for Fln.Lex.Text functions"
    );

    // the instances of `Fln.Parse` are in the module whose code needs them
    let fln_parse = (rel_art.iter())
        .map(|artifact| artifact.contents.as_str())
        .find(|text| text.contains("l_read_rest"))
        .expect("an instance of the parser");
    assert!(
        fln_parse.contains("F_Fln_Lex_Text__peek(") && !fln_parse.contains("V_Fln_Lex__peek"),
        "the parser must call F_Fln_Lex_Text__peek directly"
    );
    assert!(
        fln_parse.contains("var l_read_rest func(*flickrt.Fiber, R_"),
        "the parser must uncurry l_read_rest with unboxed Cursor record"
    );
}

#[test]
fn consecutive_local_rec_local_mut_and_escaping_funs_preserve_debug_release_parity() {
    let src = r"module App.Main exposing (main, exercise)

import Host
import List
import Platform
import Ref

exercise : Int ->{State} (Int, Int, Int, List Int, Int)
let exercise n =
  let hits = Ref.make 0
  count_down : Int -> Int ->{State} Int
  let count_down k acc =
    if k <= 0 then
      acc
    else
      Ref.set hits (Ref.get hits + 1)
      count_down (k - 1) (acc + k)
  let sum = count_down n 0

  fib : Int -> Int
  let fib k =
    if k < 2 then k else fib (k - 1) + fib (k - 2)
  sum_fibs : Int -> Int -> Int
  let sum_fibs k acc =
    if k <= 0 then acc else sum_fibs (k - 1) (acc + fib k)
  let fib_total = sum_fibs n 0

  let sum_to limit =
    let mut acc = 0
    let mut i = 1
    while i <= limit do {
      acc = acc + i
      i = i + 1
    }
    acc
  let mut_sum = sum_to n

  let add_scaled scale x =
    let prod = x * scale
    prod + 1
  let escaped_add = add_scaled
  let mapped = List.map (add_scaled 3) [1, 2, 3]
  let direct_and_escaped = add_scaled 2 5 + escaped_add 4 2

  (sum + Ref.get hits, fib_total, mut_sum, mapped, direct_and_escaped)

main : Unit ->{State, Host.Console; AppError} Unit
let main () =
  let n = Ref.get (Ref.make 6)
  Platform.stdout_line (show (exercise n))
";
    let expected = "(27, 20, 21, [4, 7, 10], 20)";
    for release in [false, true] {
        let (art, diags) = build_go_program(src, release);
        assert!(diags.is_empty(), "release={release}: {diags:#?}");
        let go = find_go(&art, "m_App_Main.go");
        let blk = fn_block(go, "func F_App_Main__exercise(");
        assert!(
            blk.contains("var l_count_down func(*flickrt.Fiber, int32, int32) int32")
                && blk.contains("var l_fib func(int32) int32")
                && blk.contains("var l_sum_fibs func(int32, int32) int32")
                && blk.contains("var l_sum_to func(int32) int32"),
            "local funs (release={release}) should uncurry and omit fiber when pure:\n{blk}"
        );
        assert_eq!(run_emitted_go(&art).trim(), expected, "release={release}");
    }
}
