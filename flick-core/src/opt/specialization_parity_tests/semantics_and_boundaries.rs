//! Semantic boundary, UTF-16, dynamic Option/parse, mutation, owner evidence,
//! lazy force, handler order, budget exhaustion, and incremental imported-body
//! edit parity tests across JS and Go (#809).

use flick_backend_support::opt::eval::{BodyKey, EvalConfig, StopReason};

use super::{
    build_project, find_artifact, item_shape, optimize_with_telemetry_for, run_emitted_go,
};

#[test]
fn options_and_pipes_fixtures_telemetry_shape_and_parity() {
    let options_src = include_str!("../../../../docs/src/playground/examples/options.fl").replace(
        "import Platform\n",
        "import Platform\nimport Int\nimport List\n",
    );
    let options_stdout = include_str!("../../../../docs/src/playground/examples/options.stdout");
    let (_, opt_rep) =
        optimize_with_telemetry_for("Main", &options_src, true, &EvalConfig::default());
    assert!(
        opt_rep.telemetry.eval.trials_accepted >= 4,
        "{:#?}",
        opt_rep.telemetry.eval
    );
    assert!(
        opt_rep.telemetry.shape_after.pure_calls < opt_rep.telemetry.shape_before.pure_calls,
        "before={:?} after={:?}",
        opt_rep.telemetry.shape_before,
        opt_rep.telemetry.shape_after
    );
    let (_, go_dbg) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", &options_src)],
        false,
    );
    let (_, go_rel) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", &options_src)],
        true,
    );
    assert_eq!(run_emitted_go(&go_dbg, &[]), options_stdout);
    assert_eq!(run_emitted_go(&go_rel, &[]), options_stdout);

    let pipes_src = include_str!("../../../../docs/tour/basics/pipes.fl")
        .replace("import Platform\n", "import Platform\nimport List\n");
    let (_, pipe_rep) =
        optimize_with_telemetry_for("Main", &pipes_src, true, &EvalConfig::default());
    assert!(pipe_rep.telemetry.eval.trials_accepted >= 1);
    let (_, p_dbg) = build_project("Main", "src/Main.fl", &[("src/Main.fl", &pipes_src)], false);
    let (_, p_rel) = build_project("Main", "src/Main.fl", &[("src/Main.fl", &pipes_src)], true);
    assert_eq!(run_emitted_go(&p_dbg, &[]), "15\n27\n");
    assert_eq!(run_emitted_go(&p_rel, &[]), "15\n27\n");
}

#[test]
fn utf16_materialization_boundary_and_dynamic_option_parse_parity() {
    let src = "\
module Main exposing (main, closed_utf16, lone_slice, runtime_utf16, parse_age)

import Host
import Int
import List
import Option
import Platform
import String

closed_utf16 : (Int, Int, String, String)
let closed_utf16 =
  let s = \"a😀b\"
  (
    String.length s,
    String.length (String.slice 1 2 s),
    String.slice 1 3 s,
    String.slice 0 2 s ++ String.slice 2 4 s,
  )

// Evaluates to a lone UTF-16 high surrogate (0xD83D), which cannot be
// materialized as a UTF-8 IR literal (#805 boundary -> StopReason::Unmaterializable).
lone_slice : String
let lone_slice = String.slice 1 2 \"a😀b\"

runtime_utf16 : String -> (Int, String, Bool, Bool)
let runtime_utf16 s =
  (String.length s, String.slice 1 3 s, String.starts_with \"a\" s, String.contains \"😀\" s)

parse_age : String -> String
let parse_age raw =
  raw
  |> Int.parse
  |> Option.filter (>= 0)
  |> Option.map (+ 1)
  |> Option.map show
  |> Option.with_default (\"bad:\" ++ raw)

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let dyn_s = Option.with_default \"a😀b\" (List.get 0 args)
  let raw_ok = Option.with_default \"36\" (List.get 1 args)
  let raw_neg = Option.with_default \"-1\" (List.get 2 args)
  let raw_bad = Option.with_default \"ada\" (List.get 3 args)
  Platform.stdout_line (show closed_utf16)
  Platform.stdout_line (show (String.length lone_slice))
  Platform.stdout_line (show (runtime_utf16 dyn_s))
  Platform.stdout_line (parse_age raw_ok)
  Platform.stdout_line (parse_age raw_neg)
  Platform.stdout_line (parse_age raw_bad)
  Platform.stdout_line (parse_age \"\")
";
    let (ir, rep) = optimize_with_telemetry_for("Main", src, true, &EvalConfig::default());
    let closed_shape = item_shape(&ir, "closed_utf16");
    assert_eq!(
        closed_shape.pure_calls, 0,
        "closed_utf16 must fold: {closed_shape:?}"
    );
    let lone_shape = item_shape(&ir, "lone_slice");
    assert_eq!(
        lone_shape.pure_calls, 1,
        "lone surrogate slice must remain residual (#805): {lone_shape:?}"
    );
    assert!(
        rep.telemetry
            .eval
            .reason_count(StopReason::Unmaterializable)
            >= 1,
        "expected Unmaterializable decline for lone surrogate: {:?}",
        rep.telemetry.eval.by_reason
    );
    let runtime_shape = item_shape(&ir, "runtime_utf16");
    assert!(
        runtime_shape.pure_calls >= 4,
        "runtime_utf16 must keep all 4 UTF-16 calls: {runtime_shape:?}"
    );

    let (js_rel, go_rel) = build_project("Main", "src/Main.fl", &[("src/Main.fl", src)], true);
    let (_, go_dbg) = build_project("Main", "src/Main.fl", &[("src/Main.fl", src)], false);
    assert!(
        find_artifact(&js_rel, "Main.js")
            .contains("export const closed_utf16 = [4, 1, \"😀\", \"a😀b\"];"),
        "expected folded closed_utf16 in JS release:\n{}",
        find_artifact(&js_rel, "Main.js")
    );

    // UTF-16: "a😀b" has length 4, lone slice length 1, slice(1,3)="😀", rejoined="a😀b".
    let want = "(4, 1, \"😀\", \"a😀b\")\n1\n(4, \"😀\", true, true)\n37\nbad:-1\nbad:ada\nbad:\n";
    let args = ["a😀b", "36", "-1", "ada"];
    assert_eq!(run_emitted_go(&go_dbg, &args), want);
    assert_eq!(run_emitted_go(&go_rel, &args), want);
}

#[test]
fn mutation_owner_evidence_lazy_force_and_handler_order_parity() {
    let src = "\
module Main exposing (main)

import Host
import Platform
import Ref

type alias Counter = { mut value : Int }
type error Boom = Boom

new_counter : Int ->{mut s} Local s Counter
let new_counter n = { value = n }

region_sum : Int -> Int
let region_sum start = mut {
  let c = new_counter start
  c.value = c.value + 5
  c.value = c.value * 2
  c.value
}

mut_loop_sum : Int -> Int
let mut_loop_sum limit =
  let mut acc = 0
  let mut i = 1
  while i <= limit do
    acc = acc + i
    i = i + 1
  acc

lazy_and_handlers : Unit ->{State, Host.Console; AppError} Unit
let lazy_and_handlers () =
  let forced = Ref.make 0
  let lazy used =
    Ref.set forced (Ref.get forced + 1)
    21 * 2
  let lazy _unused =
    Ref.set forced (Ref.get forced + 100)
    999
  let a = await used
  let b = await used
  Platform.stdout_line (show (a, b, Ref.get forced))
  let trace = Ref.make \"\"
  let res =
    try
      Ref.set trace (Ref.get trace ++ \"body>\")
      let inner =
        try
          Ref.set trace (Ref.get trace ++ \"inner>\")
          Fail.fail Boom
        with
        | Boom ->
          Ref.set trace (Ref.get trace ++ \"catch1>\")
          Fail.fail Boom
      inner
    with
    | Boom ->
      Ref.set trace (Ref.get trace ++ \"catch2\")
      77
  Platform.stdout_line (Ref.get trace ++ \":\" ++ show res)

main : Unit ->{State, Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (region_sum 10))
  Platform.stdout_line (show (mut_loop_sum 10))
  lazy_and_handlers ()
";
    let (_, go_dbg) = build_project("Main", "src/Main.fl", &[("src/Main.fl", src)], false);
    let (_, go_rel) = build_project("Main", "src/Main.fl", &[("src/Main.fl", src)], true);
    let want = "30\n55\n(42, 42, 1)\nbody>inner>catch1>catch2:77\n";
    assert_eq!(run_emitted_go(&go_dbg, &[]), want);
    assert_eq!(run_emitted_go(&go_rel, &[]), want);
}

#[test]
fn recursion_budget_exhaustion_and_workload_body_counts() {
    let src = "\
module Main exposing (main, one_shot, repeated, deep, huge)

import Host
import Platform

tri : Int -> Int
let rec tri n = if n <= 0 then 0 else n + tri (n - 1)

grow : Int -> String -> String
let rec grow n s = if n <= 0 then s else grow (n - 1) (s ++ s)

// One-shot non-recursive helper (> 8 nodes so it reaches evaluator cleanly).
bump : Int -> Int
let bump x = (x + 1) + (x + 2) + (x + 3) + (x + 4) + (x + 5)

one_shot : Int
let one_shot = bump 10

repeated : Int
let repeated = tri 6 + tri 5

deep : Int
let deep = tri 200

huge : Int
let huge =
  let s = grow 14 \"x\"
  if s == \"\" then 0 else 16384

main : Unit ->{State, Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (one_shot, repeated, deep, huge))
";
    let (_, rep) = optimize_with_telemetry_for("Main", src, true, &EvalConfig::default());
    let tri_key = BodyKey::Global {
        module: "Main".to_owned(),
        name: "tri".to_owned(),
    };
    let tri_stats = rep
        .telemetry
        .eval
        .body_invocations
        .get(&tri_key)
        .expect("tri stats");
    assert!(
        tri_stats.calls >= 13,
        "expected repeated calls on tri: {tri_stats:?}"
    );
    assert!(
        rep.telemetry.eval.reason_count(StopReason::FrameDepth) >= 1,
        "{:?}",
        rep.telemetry.eval.by_reason
    );
    assert!(
        rep.telemetry
            .eval
            .reason_count(StopReason::ConstructedBytes)
            >= 1,
        "{:?}",
        rep.telemetry.eval.by_reason
    );
    assert!(rep.telemetry.eval.peak_constructed_bytes > 0);
    assert!(rep.telemetry.eval.peak_frame_depth >= 60);

    let (_, go_dbg) = build_project("Main", "src/Main.fl", &[("src/Main.fl", src)], false);
    let (_, go_rel) = build_project("Main", "src/Main.fl", &[("src/Main.fl", src)], true);
    let want = "(65, 36, 20100, 16384)\n";
    assert_eq!(run_emitted_go(&go_dbg, &[]), want);
    assert_eq!(run_emitted_go(&go_rel, &[]), want);
}

#[test]
fn incremental_imported_body_edit_updates_release_on_js_and_go() {
    let main_src = "\
module Main exposing (main, answer)

import Host
import Lib
import Platform

answer : Int
let answer = Lib.factor 7

main : Unit ->{State, Host.Console; AppError} Unit
let main () = Platform.stdout_line (show answer)
";
    let lib_v1 = "\
module Lib exposing (factor)

factor : Int -> Int
let factor x = x * 3 + 1
";
    // Same exported type signature, different body.
    let lib_v2 = "\
module Lib exposing (factor)

factor : Int -> Int
let factor x = x * 5 + 2
";

    let (js_v1, go_v1) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", main_src), ("src/Lib.fl", lib_v1)],
        true,
    );
    assert!(find_artifact(&js_v1, "Main.js").contains("export const answer = 22;"));
    assert_eq!(run_emitted_go(&go_v1, &[]), "22\n");

    let (js_v2, go_v2) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", main_src), ("src/Lib.fl", lib_v2)],
        true,
    );
    let (_, go_v2_dbg) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", main_src), ("src/Lib.fl", lib_v2)],
        false,
    );
    assert!(
        find_artifact(&js_v2, "Main.js").contains("export const answer = 37;"),
        "edited imported body must update release JS:\n{}",
        find_artifact(&js_v2, "Main.js")
    );
    assert_eq!(run_emitted_go(&go_v2_dbg, &[]), "37\n");
    assert_eq!(run_emitted_go(&go_v2, &[]), "37\n");
}
