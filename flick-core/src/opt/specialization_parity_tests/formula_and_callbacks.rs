//! Formula 3-mode comparison (#815), #869 4-case matrix, and distinct closure
//! environments (#808) with IR-shape, telemetry, and JS/Go debug/release parity.

use flick_backend_support::opt::eval::{BodyKey, EvalConfig, EvalDecisionOutcome, StopReason};

use super::{
    build_project, find_artifact, item_shape, optimize_with_telemetry_for, run_emitted_go,
};

const FORMULA_THREE_MODES: &str = "\
module Main exposing (main, price, closed_total, known_dynamic, runtime_eval)

import Host
import Int
import List
import Option
import Platform

type Formula = Input | Number Int | Add Formula Formula | Times Formula Formula

eval : Formula -> Int -> Int
let rec eval formula x =
  match formula with
  | Input -> x
  | Number n -> n
  | Add a b -> eval a x + eval b x
  | Times a b -> eval a x * eval b x

price : Int -> Int
let price x =
  eval (Add (Times Input (Number 3)) (Add (Number 2) (Number 5))) x

closed_total : Int
let closed_total = price 10

known_dynamic : Int -> Int
let known_dynamic x = price x

build_formula : Int -> Formula
let build_formula tag =
  if tag % 2 == 0 then
    Add (Times Input (Number 3)) (Add (Number 2) (Number 5))
  else
    Times (Add Input (Number 2)) (Number 4)

runtime_eval : Int -> Int -> Int
let runtime_eval tag x = eval (build_formula tag) x

parse_arg : Int -> Int -> List String -> Int
let parse_arg idx fallback args =
  match List.get idx args with
  | Some text -> Option.with_default fallback (Int.parse text)
  | None -> fallback

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let x = parse_arg 0 10 args
  let tag = parse_arg 1 1 args
  Platform.stdout_line (show closed_total)
  Platform.stdout_line (show (known_dynamic x))
  Platform.stdout_line (show (runtime_eval tag x))
";

#[test]
fn formula_three_modes_ir_shape_telemetry_and_runtime_parity() {
    for use_go in [false, true] {
        let (ir1, rep1) = optimize_with_telemetry_for(
            "Main",
            FORMULA_THREE_MODES,
            use_go,
            &EvalConfig::default(),
        );
        let (ir2, rep2) = optimize_with_telemetry_for(
            "Main",
            FORMULA_THREE_MODES,
            use_go,
            &EvalConfig::default(),
        );
        assert_eq!(
            ir1, ir2,
            "use_go={use_go}: optimized IR must be deterministic"
        );
        assert_eq!(
            rep1.telemetry, rep2.telemetry,
            "use_go={use_go}: telemetry must be deterministic"
        );

        // Mode 1 (closed `price 10`): zero retained calls, branches, or allocations.
        let closed = item_shape(&ir1, "closed_total");
        assert_eq!(
            closed.pure_calls, 0,
            "closed_total retained calls: {closed:?}"
        );
        assert_eq!(
            closed.branches, 0,
            "closed_total retained branches: {closed:?}"
        );
        assert_eq!(
            closed.inferred_allocations, 0,
            "closed_total retained allocs: {closed:?}"
        );

        // Mode 3 (runtime-supplied formula): retains runtime `eval`/`build_formula` call.
        let runtime = item_shape(&ir1, "runtime_eval");
        assert!(
            runtime.pure_calls >= 1,
            "runtime_eval must retain runtime call: {runtime:?}"
        );

        // Evaluator invoked `Main.eval` repeatedly while folding `closed_total`.
        let eval_key = BodyKey::Global {
            module: "Main".to_owned(),
            name: "eval".to_owned(),
        };
        let eval_stats = rep1
            .telemetry
            .eval
            .body_invocations
            .get(&eval_key)
            .expect("Main.eval invocation telemetry");
        assert!(
            eval_stats.calls >= 7,
            "expected >= 7 eval calls, got {eval_stats:?}"
        );
        assert!(
            rep1.telemetry
                .eval
                .decisions
                .iter()
                .any(|d| d.outcome == EvalDecisionOutcome::Accepted),
            "expected accepted decision in telemetry"
        );
    }

    let (js_rel, go_rel) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", FORMULA_THREE_MODES)],
        true,
    );
    let (js_dbg, go_dbg) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", FORMULA_THREE_MODES)],
        false,
    );

    let main_js_rel = find_artifact(&js_rel, "Main.js");
    let main_js_dbg = find_artifact(&js_dbg, "Main.js");
    assert!(
        main_js_rel.contains("export const closed_total = 37;"),
        "{main_js_rel}"
    );
    assert!(
        !main_js_dbg.contains("export const closed_total = 37;"),
        "{main_js_dbg}"
    );

    // Independent runtime verification across multiple dynamic `(x, tag)` inputs.
    for (x, tag) in [(-3, 0), (0, 1), (10, 0), (42, 1)] {
        let want_closed = 37;
        let want_known = x * 3 + 7;
        let want_runtime = if tag % 2 == 0 { x * 3 + 7 } else { (x + 2) * 4 };
        let want = format!("{want_closed}\n{want_known}\n{want_runtime}\n");
        let xs = x.to_string();
        let ts = tag.to_string();
        let actual_dbg = run_emitted_go(&go_dbg, &[&xs, &ts]);
        let actual_rel = run_emitted_go(&go_rel, &[&xs, &ts]);
        assert_eq!(actual_dbg, want, "Go debug mismatch for x={x}, tag={tag}");
        assert_eq!(actual_rel, want, "Go release mismatch for x={x}, tag={tag}");
    }
}

const MATRIX_869_SOURCE: &str = "\
module Main exposing (main, closed_case, known_cb_case, opaque_cb_case, declined_case)

import Host
import Int
import List
import Option
import Platform

apply_transform : (Int -> Int) -> Int -> Int
let apply_transform f x = f (x + 5) * 2 + 1

apply_pair : (Int -> Int) -> Int -> Int -> Int
let apply_pair f a b = f a + f b

sum_with : (Int -> Int) -> Int -> Int -> Int
let rec sum_with f n acc =
  if n <= 0 then acc else sum_with f (n - 1) (acc + f n)

// Case 1: completely closed higher-order pipeline.
closed_case : Int
let closed_case =
  [1, 2, 3, 4, 5]
  |> List.map (_ * 3 + 1)
  |> List.filter (> 5)
  |> List.fold_left (+) 0

// Case 2: known callback with runtime-supplied input (single-use callback inlines).
known_cb_case : Int -> Int
let known_cb_case x = apply_transform (_ * 2 + 1) x

// Case 3: opaque callback chosen at runtime.
pick_cb : Int -> Int -> Int
let pick_cb mode =
  if mode % 2 == 0 then (_ * 3 + 1) else (_ * 5 - 2)

opaque_cb_case : Int -> Int -> Int
let opaque_cb_case mode x =
  let f = pick_cb mode
  apply_pair f x (x + 4)

// Case 4: deliberately declined deep recursion exceeding evaluator frame depth.
declined_case : Int
let declined_case = sum_with (+ 1) 120 0

parse_arg : Int -> Int -> List String -> Int
let parse_arg idx fallback args =
  match List.get idx args with
  | Some text -> Option.with_default fallback (Int.parse text)
  | None -> fallback

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let x = parse_arg 0 7 args
  let mode = parse_arg 1 1 args
  Platform.stdout_line (show closed_case)
  Platform.stdout_line (show (known_cb_case x))
  Platform.stdout_line (show (opaque_cb_case mode x))
  Platform.stdout_line (show declined_case)
";

#[test]
fn protocol_869_four_case_matrix_decisions_and_checksums() {
    let (ir, report) =
        optimize_with_telemetry_for("Main", MATRIX_869_SOURCE, true, &EvalConfig::default());

    // Case 1 (closed): folded completely to `44` with zero surviving sites.
    let c1 = item_shape(&ir, "closed_case");
    assert_eq!(c1.pure_calls, 0, "closed_case: {c1:?}");
    assert_eq!(c1.closures, 0, "closed_case: {c1:?}");
    assert_eq!(c1.inferred_allocations, 0, "closed_case: {c1:?}");

    // Case 2 (known callback, dynamic input): `apply_transform` inlined, closure gone.
    let c2 = item_shape(&ir, "known_cb_case");
    assert_eq!(
        c2.pure_calls, 0,
        "known_cb_case should inline apply_transform: {c2:?}"
    );
    assert_eq!(
        c2.closures, 1,
        "known_cb_case should only have its outer lambda: {c2:?}"
    );

    // Case 3 (opaque callback): retains dynamic call (`pick_cb` + indirect `f`).
    let c3 = item_shape(&ir, "opaque_cb_case");
    assert!(
        c3.pure_calls >= 2,
        "opaque_cb_case must keep dynamic calls: {c3:?}"
    );

    // Case 4 (deliberately declined): tail-recursive `sum_with` hits ConstructedBytes
    // (then RetryCap on the second round) and keeps the runtime call.
    let c4 = item_shape(&ir, "declined_case");
    assert!(c4.pure_calls >= 1, "declined_case must keep call: {c4:?}");
    assert!(
        report
            .telemetry
            .eval
            .reason_count(StopReason::ConstructedBytes)
            >= 1
            || report.telemetry.eval.reason_count(StopReason::StepBudget) >= 1
            || report.telemetry.eval.reason_count(StopReason::FrameDepth) >= 1,
        "expected budget decline reason: {:?}",
        report.telemetry.eval.by_reason
    );
    assert!(
        report.telemetry.eval.reason_count(StopReason::RetryCap) >= 1,
        "expected RetryCap on bounded retry: {:?}",
        report.telemetry.eval.by_reason
    );

    let (js_rel, go_rel) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", MATRIX_869_SOURCE)],
        true,
    );
    let (_, go_dbg) = build_project(
        "Main",
        "src/Main.fl",
        &[("src/Main.fl", MATRIX_869_SOURCE)],
        false,
    );
    assert!(
        find_artifact(&js_rel, "Main.js").contains("export const closed_case = 46;"),
        "{}",
        find_artifact(&js_rel, "Main.js")
    );

    // Independent mathematical checksum verification.
    let want_closed: i32 = [1, 2, 3, 4, 5]
        .into_iter()
        .map(|x| x * 3 + 1)
        .filter(|&x| x > 5)
        .sum();
    let want_declined: i32 = (1..=120).map(|x| x + 1).sum();
    for (x, mode) in [(7, 0), (11, 1)] {
        let want_known = ((x + 5) * 2 + 1) * 2 + 1;
        let want_opaque = if mode % 2 == 0 {
            (x * 3 + 1) + ((x + 4) * 3 + 1)
        } else {
            (x * 5 - 2) + ((x + 4) * 5 - 2)
        };
        let want = format!("{want_closed}\n{want_known}\n{want_opaque}\n{want_declined}\n");
        let xs = x.to_string();
        let ms = mode.to_string();
        assert_eq!(run_emitted_go(&go_dbg, &[&xs, &ms]), want);
        assert_eq!(run_emitted_go(&go_rel, &[&xs, &ms]), want);
    }
}

#[test]
fn distinct_closure_environments_and_shadowing_parity() {
    let src = "\
module Main exposing (main, closed_pair)

import Host
import Int
import List
import Option
import Platform

make_affine : Int -> Int -> Int -> Int
let make_affine scale bias =
  let shifted = bias + 1
  fun x -> x * scale + shifted

closed_pair : (Int, Int)
let closed_pair =
  let f = make_affine 3 4
  let g = make_affine 10 2
  let x = 100
  let h = make_affine 2 0
  (f 5 + h x, g 5)

main : Unit ->{Host.Console, Host.Arguments; AppError} Unit
let main () =
  let x = match List.get 0 (Platform.args ()) with
    | Some s -> Option.with_default 6 (Int.parse s)
    | None -> 6
  let f = make_affine 3 4
  let g = make_affine 10 2
  Platform.stdout_line (show closed_pair)
  Platform.stdout_line (show (f x, g x))
";
    let (js_rel, go_rel) = build_project("Main", "src/Main.fl", &[("src/Main.fl", src)], true);
    let (_, go_dbg) = build_project("Main", "src/Main.fl", &[("src/Main.fl", src)], false);
    assert!(
        find_artifact(&js_rel, "Main.js").contains("export const closed_pair = [221, 53];"),
        "{}",
        find_artifact(&js_rel, "Main.js")
    );
    let want = "(221, 53)\n(29, 83)\n";
    assert_eq!(run_emitted_go(&go_dbg, &["8"]), want);
    assert_eq!(run_emitted_go(&go_rel, &["8"]), want);
}
