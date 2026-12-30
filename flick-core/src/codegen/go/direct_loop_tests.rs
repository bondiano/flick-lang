//! End-to-end Go codegen and runtime tests for direct single-level `break` and
//! `continue` without `$loop` / `$loop$step` flags (`#2249`).

use flick_backend_go::specialize::SpecializeConfig;

use super::specialize_tests::{build_go_with, find_go_file, run_emitted_go};

const DIRECT_LOOP_SRC: &str = r"module App.Main exposing (main, walk_hops, sum_skip, match_in_loop, switch_in_loop, nested_single, expr_fallback, multi_level)

import Host
import Platform

type Step = Go Int | Skip | Stop Int

walk_hops : Int -> Int -> Int
let walk_hops start hops =
  let mut cur = start
  let mut d = hops
  loop {
    if d <= 0 then break
    cur = cur * 3 + 1
    d = d - 1
  }
  cur

sum_skip : Int -> Int
let sum_skip n =
  let mut i = 0
  let mut acc = 0
  loop {
    if i >= n then break acc
    i = i + 1
    if i % 3 == 0 then continue
    acc = acc + i
  }

match_in_loop : Int -> Int
let match_in_loop n =
  let mut i = 0
  let mut acc = 0
  loop {
    let step =
      if i >= n then Stop acc
      else if i % 3 == 0 then Skip
      else Go i
    match step with
    | Stop v when v >= 0 -> break v
    | Skip ->
      i = i + 1
      continue
    | Go k ->
      acc = acc + k
      i = i + 1
    | _ -> break (-1)
  }

switch_in_loop : Int -> Int
let switch_in_loop n =
  let mut i = 1
  let mut acc = 0
  loop {
    match i % 4 with
    | 0 ->
      if i >= n then break acc
      i = i + 1
      continue
    | 1 ->
      acc = acc + i
      i = i + 1
    | 2 ->
      acc = acc + i * 2
      i = i + 1
    | _ ->
      if i >= n then break acc
      acc = acc + 1
      i = i + 1
  }

nested_single : Int -> Int
let nested_single n =
  let mut total = 0
  let mut i = 0
  loop {
    if i >= n then break total
    let mut j = 0
    loop {
      if j >= i then break
      total = total + 1
      j = j + 1
    }
    i = i + 1
  }

expr_fallback : Int -> Int
let expr_fallback n =
  let mut i = 0
  loop {
    let v = if i >= n then break (i * 10) else i
    i = v + 1
  }

multi_level : Int -> Int
let multi_level limit =
  let mut acc = 0
  let mut i = 0
  'outer: loop {
    if i >= 10 then break acc
    let mut j = 0
    loop {
      if j >= 10 then break
      acc = acc + 1
      if acc >= limit then break 'outer acc
      j = j + 1
    }
    i = i + 1
  }

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let a = walk_hops 1 3
  let b = sum_skip 10
  let c = match_in_loop 7
  let cs = switch_in_loop 7
  let d = nested_single 5
  let e = expr_fallback 4
  let f = multi_level 17
  Platform.stdout_line (show (a, b, c, cs, d, e, f))
";

fn fn_body<'a>(go_src: &'a str, full_name: &str) -> &'a str {
    let start = go_src
        .find(&format!("func {full_name}("))
        .unwrap_or_else(|| panic!("missing {full_name}:\n{go_src}"));
    let rest = &go_src[start..];
    let end = rest.find("\nfunc ").unwrap_or(rest.len());
    &rest[..end]
}

#[test]
fn direct_loops_omit_step_flags_and_label_match_barriers_in_go() {
    for release in [false, true] {
        let (art, diags, _) =
            build_go_with(DIRECT_LOOP_SRC, &[], release, &SpecializeConfig::default());
        assert!(diags.is_empty(), "release={release}: {diags:#?}");

        let main_go = find_go_file(&art, "m_App_Main.go");
        for name in [
            "F_App_Main__walk_hops",
            "F_App_Main__sum_skip",
            "F_App_Main__match_in_loop",
            "F_App_Main__switch_in_loop",
            "F_App_Main__nested_single",
        ] {
            let body = fn_body(main_go, name);
            assert!(
                !body.contains("_x24_step"),
                "release={release} `{name}` must not emit $step flag:\n{body}"
            );
        }
        // Value-returning `sum_skip` loop result stays typed `int32` (no `flickrt.AsInt`).
        let sum_body = fn_body(main_go, "F_App_Main__sum_skip");
        assert!(
            !sum_body.contains("flickrt.AsInt") && !sum_body.contains("flickrt.Value"),
            "release={release} `sum_skip` must keep typed int32 result:\n{sum_body}"
        );
        // Guarded match inside `match_in_loop` creates a match `for` barrier, so the
        // outer loop gets a label and uses `break loop_*` / `continue loop_*`.
        let match_body = fn_body(main_go, "F_App_Main__match_in_loop");
        assert!(
            match_body.contains("loop_") && match_body.contains("break loop_"),
            "release={release} `match_in_loop` must emit labeled break:\n{match_body}"
        );
        if !release {
            assert!(
                match_body.contains("continue loop_"),
                "debug `match_in_loop` must emit labeled continue:\n{match_body}"
            );
        }
        let switch_body = fn_body(main_go, "F_App_Main__switch_in_loop");
        assert!(
            switch_body.contains("switch ") && switch_body.contains("break loop_"),
            "release={release} `switch_in_loop` must label break across Go switch:\n{switch_body}"
        );
        // Fallback loops keep `$step`.
        for name in ["F_App_Main__expr_fallback", "F_App_Main__multi_level"] {
            let body = fn_body(main_go, name);
            assert!(
                body.contains("_x24_step"),
                "release={release} `{name}` must use completion-flag fallback:\n{body}"
            );
        }

        let stdout = run_emitted_go(&art);
        assert_eq!(
            stdout.trim(),
            "(40, 37, 12, 23, 10, 40, 17)",
            "release={release}"
        );
    }
}

#[test]
fn a_function_over_local_state_loops_on_its_tail_call_in_go() {
    let src = super::tests::app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         @inline never\nfill : Int -> Local.Array.Array s Int ->{mut s} Int\n\
         let fill i a = if Local.Array.try_set a i i then fill (i + 1) a else i\n\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () = Platform.stdout_line (show (mut { fill 0 (Local.Array.make 9 0) }))\n",
    );
    let fill = fn_body(&src, "F_App__fill");
    // local state is atomic: the loop is no place to stop
    assert!(
        fill.contains("for {") && !fill.contains("flickrt.Check"),
        "{fill}"
    );
    assert_eq!(fill.matches("F_App__fill").count(), 1, "{fill}");
}
