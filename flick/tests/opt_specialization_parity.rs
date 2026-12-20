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
let rec eval formula x =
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
let rec sum_with f n acc =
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
  match List.get idx args with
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
  let s = Option.with_default \"a😀b\" (List.get 0 args)
  let raw = Option.with_default \"ada\" (List.get 1 args)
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
  let mode = Option.with_default \"ok\" (List.get 0 (Platform.args ()))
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
