//! End-to-end debug/release specialization parity across the official `flick/js`
//! and `flick/go` backend components (#809, #869).
//!
//! Ignored by default because it executes both Node and Go binaries against the
//! built JS runtime; picked up automatically by `just e2e-tests`.

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

use common::{APP, flick_in, project};
use flick_core::build::go::executable;

fn run_built(dir: &Path, target: &str, release: bool, args: &[&str]) -> (bool, String, String) {
    let profile = if release { "release" } else { "debug" };
    let build_args = ["build", "--target", target, "--profile", profile];
    let built = flick_in(dir, &build_args);
    assert!(
        built.status.success(),
        "flick {build_args:?} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr),
    );
    let out = match target {
        "js" => {
            let entry = dir.join("dist/flick-main.js");
            let mut cmd = Command::new("node");
            cmd.arg(&entry);
            cmd.args(args);
            cmd.current_dir(dir).output().expect("node runs")
        }
        "go" => {
            let bin = dir.join("dist").join(executable("main"));
            let mut cmd = Command::new(&bin);
            cmd.args(args);
            cmd.current_dir(dir).output().expect("go binary runs")
        }
        other => panic!("unsupported target {other}"),
    };
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn assert_four_way_stdout(dir: &Path, args: &[&str], expected: &str, label: &str) {
    for (target, release) in [("js", false), ("js", true), ("go", false), ("go", true)] {
        let (ok, stdout, stderr) = run_built(dir, target, release, args);
        assert!(
            ok,
            "{label} ({target}, release={release}, args={args:?}) failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert_eq!(
            stdout, expected,
            "{label} ({target}, release={release}, args={args:?}) stdout mismatch"
        );
    }
}

#[test]
#[ignore = "runs JS and Go debug/release binaries via official components; run `just e2e-tests`"]
fn formula_three_modes_and_869_matrix_match_js_and_go_debug_release() {
    let main = "\
module App.Main exposing (main, price, closed_total, known_dynamic, runtime_eval, closed_case, known_cb_case, opaque_cb_case, declined_case)

import Host
import Int
import List
import Option
import Platform

type Formula = Input | Number Int | Add Formula Formula | Times Formula Formula

eval : Formula -> Int -> Int
let eval formula x =
  match formula with
  | Input -> x
  | Number n -> n
  | Add a b -> eval a x + eval b x
  | Times a b -> eval a x * eval b x

price : Int -> Int
let price x = eval (Add (Times Input (Number 3)) (Add (Number 2) (Number 5))) x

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

apply_transform : (Int -> Int) -> Int -> Int
let apply_transform f x = f (x + 5) * 2 + 1

apply_pair : (Int -> Int) -> Int -> Int -> Int
let apply_pair f a b = f a + f b

sum_with : (Int -> Int) -> Int -> Int -> Int
let sum_with f n acc =
  if n <= 0 then acc else sum_with f (n - 1) (acc + f n)

closed_case : Int
let closed_case =
  [1, 2, 3, 4, 5]
  |> List.map (_ * 3 + 1)
  |> List.filter (> 5)
  |> List.fold_left (+) 0

known_cb_case : Int -> Int
let known_cb_case x = apply_transform (_ * 2 + 1) x

pick_cb : Int -> Int -> Int
let pick_cb mode =
  if mode % 2 == 0 then (_ * 3 + 1) else (_ * 5 - 2)

opaque_cb_case : Int -> Int -> Int
let opaque_cb_case mode x = apply_pair (pick_cb mode) x (x + 4)

declined_case : Int
let declined_case = sum_with (+ 1) 120 0

parse_arg : Int -> Int -> List String -> Int
let parse_arg idx fallback args =
  match List.at idx args with
  | Some text -> Option.with_default fallback (Int.parse text)
  | None -> fallback

main : Unit ->{State, Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let x = parse_arg 0 10 args
  let mode = parse_arg 1 0 args
  Platform.stdout_line (show (closed_total, known_dynamic x, runtime_eval mode x))
  Platform.stdout_line (show (closed_case, known_cb_case x, opaque_cb_case mode x, declined_case))
";
    let dir = project(
        "opt_parity_809_matrix",
        &[("flick.toml", APP), ("src/App/Main.fl", main)],
    );
    let want_closed_case: i32 = [1, 2, 3, 4, 5]
        .into_iter()
        .map(|v| v * 3 + 1)
        .filter(|&v| v > 5)
        .sum();
    let want_declined: i32 = (1..=120).map(|v| v + 1).sum();
    for (x, mode) in [(-3, 0), (10, 1)] {
        let want_known = x * 3 + 7;
        let want_runtime = if mode % 2 == 0 {
            x * 3 + 7
        } else {
            (x + 2) * 4
        };
        let want_known_cb = ((x + 5) * 2 + 1) * 2 + 1;
        let want_opaque_cb = if mode % 2 == 0 {
            (x * 3 + 1) + ((x + 4) * 3 + 1)
        } else {
            (x * 5 - 2) + ((x + 4) * 5 - 2)
        };
        let expected = format!(
            "(37, {want_known}, {want_runtime})\n({want_closed_case}, {want_known_cb}, {want_opaque_cb}, {want_declined})\n"
        );
        let xs = x.to_string();
        let ms = mode.to_string();
        assert_four_way_stdout(&dir, &[&xs, &ms], &expected, "formula_and_matrix");
    }
}

#[test]
#[ignore = "runs JS and Go debug/release binaries via official components; run `just e2e-tests`"]
fn semantic_boundaries_utf16_traps_and_incremental_edits_match_js_and_go() {
    // 1. UTF-16, dynamic Option/parse, mutation, owner evidence, lazy force, handlers.
    let boundaries = "\
module App.Main exposing (main)

import Host
import Int
import List
import Option
import Platform
import Ref
import String

type alias Counter = { mut value : Int }
type error Boom = Boom

new_counter : Int ->{mut s} Local s Counter
let new_counter n = { value = n }

region_sum : Int -> Int
let region_sum start = mut {
  let c = new_counter start
  c.value = c.value + 5
  c.value * 2
}

main : Unit ->{State, Host.Console, Host.Arguments; AppError} Unit
let main () =
  let args = Platform.args ()
  let s = Option.with_default \"a😀b\" (List.at 0 args)
  let raw = Option.with_default \"ada\" (List.at 1 args)
  let utf = (String.length s, String.slice 1 3 s, String.char_code_at 1 s, String.index_of \"😀\" s)
  let parsed = raw |> Int.parse |> Option.filter (>= 0) |> Option.map (+ 1)
  let forced = Ref.make 0
  let lazy used =
    Ref.set forced (Ref.get forced + 1)
    42
  let lazy _unused =
    Ref.set forced (Ref.get forced + 100)
    0
  let pair = (await used, await used, Ref.get forced)
  let trace = Ref.make \"\"
  let handled =
    try
      Ref.set trace (Ref.get trace ++ \"a>\")
      try
        Ref.set trace (Ref.get trace ++ \"b>\")
        Fail.fail Boom
      with
      | Boom ->
        Ref.set trace (Ref.get trace ++ \"c>\")
        Fail.fail Boom
    with
    | Boom ->
      Ref.set trace (Ref.get trace ++ \"d\")
      9
  Platform.stdout_line (show utf)
  Platform.stdout_line (show (parsed, region_sum 10, pair))
  Platform.stdout_line (Ref.get trace ++ \":\" ++ show handled)
";
    let dir = project(
        "opt_parity_809_boundaries",
        &[("flick.toml", APP), ("src/App/Main.fl", boundaries)],
    );
    let expected = "(4, \"😀\", Some 55357, Some 1)\n(None, 30, (42, 42, 1))\na>b>c>d:9\n";
    assert_four_way_stdout(&dir, &["a😀b", "ada"], expected, "boundaries");
    assert_staged_trap_parity();
    assert_incremental_edit_parity();
}

fn assert_staged_trap_parity() {
    // #803 stopped first-stage trap vs arg-first pipe order (runtime trap must fire!).
    let trap = "\
module App.Main exposing (main)

import Host
import List
import Option
import Platform

staged : BigInt -> BigInt -> BigInt
let staged x =
  let checked = 2n ** x
  fun y -> checked + y

main : Unit ->{State, Host.Console, Host.Arguments; AppError} Unit
let main () =
  let mode = Option.with_default \"ok\" (List.at 0 (Platform.args ()))
  if mode == \"ok\" then
    Platform.stdout_line (show (5n |> staged 3n))
  else
    Platform.stdout_line (show (staged (-1n) 5n))
";
    let trap_dir = project(
        "opt_parity_809_trap",
        &[("flick.toml", APP), ("src/App/Main.fl", trap)],
    );
    assert_four_way_stdout(&trap_dir, &["ok"], "13n\n", "staged_ok");
    for (target, release) in [("js", false), ("js", true), ("go", false), ("go", true)] {
        let (ok, stdout, stderr) = run_built(&trap_dir, target, release, &["trap"]);
        assert!(
            !ok,
            "staged (-1n) must fail at runtime on {target} release={release}; stdout={stdout} stderr={stderr}"
        );
    }
}

fn assert_incremental_edit_parity() {
    // Incremental imported-body edit: identical signature, changed body.
    let inc_main = "\
module App.Main exposing (main)

import App.Lib
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (App.Lib.factor 7))
";
    let lib_v1 =
        "module App.Lib exposing (factor)\n\nfactor : Int -> Int\nlet factor x = x * 3 + 1\n";
    let lib_v2 =
        "module App.Lib exposing (factor)\n\nfactor : Int -> Int\nlet factor x = x * 5 + 2\n";
    let inc_dir = project(
        "opt_parity_809_incremental",
        &[
            ("flick.toml", APP),
            ("src/App/Main.fl", inc_main),
            ("src/App/Lib.fl", lib_v1),
        ],
    );
    assert_four_way_stdout(&inc_dir, &[], "22\n", "incremental_v1");
    fs::write(inc_dir.join("src/App/Lib.fl"), lib_v2).expect("edit imported body");
    assert_four_way_stdout(&inc_dir, &[], "37\n", "incremental_v2");
}

const BASELINE_2089_LIB: &str = "\
module App.Lib exposing (Maybe(..), inc, score, shifted, add_by, map_maybe, with_default)

delta : Int
let delta = 10

inc : Int -> Int
let inc = (+ 1)

score : { score : Int } -> Int
let score = .score

shifted : Int -> Int
let shifted x = x + delta

add_by : Int -> Int -> Int
let add_by a b = a + b

type Maybe a = Nothing | Just a

map_maybe : (a -> b) -> Maybe a -> Maybe b
let map_maybe f m =
  match m with
  | Nothing -> Nothing
  | Just x -> Just (f x)

with_default : a -> Maybe a -> a
let with_default fallback m =
  match m with
  | Nothing -> fallback
  | Just x -> x
";

const BASELINE_2089_APP: &str = "\
module App.Main exposing (same, other, known, via_field, via_private, partial_call, maybe_known, maybe_runtime, main)

import App.Lib exposing (Maybe(..))
import Host
import List
import Platform

inc : Int -> Int
let inc = (+ 1)

same : Int -> Int
let same x = inc x

other : Int -> Int
let other x = App.Lib.inc x

known : Int
let known = App.Lib.inc 41

via_field : { score : Int } -> Int
let via_field row = App.Lib.score row

via_private : Int -> Int
let via_private x = App.Lib.shifted x

partial_call : Int -> Int
let partial_call x =
  let plus5 = App.Lib.add_by 5
  plus5 x

maybe_known : Maybe Int -> Int
let maybe_known value =
  value
  |> App.Lib.map_maybe (* 2)
  |> App.Lib.with_default 0

maybe_runtime : (Int -> Int) -> Maybe Int -> Int
let maybe_runtime f value =
  value
  |> App.Lib.map_maybe f
  |> App.Lib.with_default 0

choose_cb : Int -> (Int -> Int)
let choose_cb n = if n % 2 == 0 then (* 3) else (+ 7)

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  let max_int = if n >= 0 then 2147483647 else 0
  let dyn_maybe = if n == 0 then Nothing else Just (n * 7)
  let cb = choose_cb n
  Platform.stdout_line (show (same n))
  Platform.stdout_line (show (other n))
  Platform.stdout_line (show known)
  Platform.stdout_line (show (via_field { score = n }))
  Platform.stdout_line (show (same 2147483647))
  Platform.stdout_line (show (other 2147483647))
  Platform.stdout_line (show (same max_int))
  Platform.stdout_line (show (other max_int))
  Platform.stdout_line (show (via_private n))
  Platform.stdout_line (show (partial_call n))
  Platform.stdout_line (show (maybe_known Nothing))
  Platform.stdout_line (show (maybe_known (Just 21)))
  Platform.stdout_line (show (maybe_known dyn_maybe))
  Platform.stdout_line (show (maybe_runtime cb Nothing))
  Platform.stdout_line (show (maybe_runtime cb (Just 21)))
  Platform.stdout_line (show (maybe_runtime cb dyn_maybe))
";

#[test]
#[ignore = "runs JS and Go debug/release binaries via official components; run `just e2e-tests`"]
fn unannotated_two_module_inline_eval_call_baseline_2089() {
    let dir = project(
        "opt_parity_2089_baseline",
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", BASELINE_2089_LIB),
            ("src/App/Main.fl", BASELINE_2089_APP),
        ],
    );
    let zero_expected = "1\n1\n42\n0\n-2147483648\n-2147483648\n-2147483648\n-2147483648\n10\n5\n0\n42\n0\n0\n63\n0\n";
    let three_expected = "4\n4\n42\n3\n-2147483648\n-2147483648\n-2147483648\n-2147483648\n13\n8\n0\n42\n42\n0\n28\n28\n";
    assert_four_way_stdout(&dir, &[], zero_expected, "baseline_2089_zero");
    assert_four_way_stdout(
        &dir,
        &["a", "b", "c"],
        three_expected,
        "baseline_2089_three",
    );

    // Inspect emitted release artifacts before host optimization on both targets.
    let js_rel = flick_in(&dir, &["build", "--target", "js", "--profile", "release"]);
    assert!(js_rel.status.success());
    let js_app = fs::read_to_string(dir.join("dist/App/Main.js")).expect("App/Main.js");
    assert!(
        js_app.contains("export const same = (x) => x + 1 | 0;"),
        "{js_app}"
    );
    assert!(js_app.contains("export const known = 42;"), "{js_app}");
    assert!(js_app.contains("$m_App$Lib.inc("), "{js_app}");
    assert!(
        js_app.contains("export const via_field = (row) => row.score;"),
        "{js_app}"
    );
    assert!(!js_app.contains("$m_App$Lib.score("), "{js_app}");
    assert!(js_app.contains("$m_App$Lib.shifted("), "{js_app}");
    assert!(js_app.contains("$m_App$Lib.map_maybe"), "{js_app}");
    assert!(js_app.contains("$m_App$Lib.with_default"), "{js_app}");

    let go_rel = flick_in(&dir, &["build", "--target", "go", "--profile", "release"]);
    assert!(go_rel.status.success());
    let go_app = fs::read_to_string(dir.join("dist/go/main/m_App_Main/m_App_Main.go"))
        .expect("m_App_Main.go");
    assert!(go_app.contains("F_App_Lib__inc("), "{go_app}");
    assert!(!go_app.contains("F_App_Lib__score("), "{go_app}");
    assert!(go_app.contains("F_App_Lib__shifted("), "{go_app}");
    // the instances lie here, each with a call of both functions
    for instance in [
        "F_App_Main__map_maybe_x24_s_",
        "F_App_Main__with_default_x24_s_",
    ] {
        assert_eq!(go_app.matches(instance).count(), 3, "{go_app}");
    }
}
