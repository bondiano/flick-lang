//! End-to-end CLI tests for `@inline` hint semantics, constant evaluation,
//! callback/pipe order, traps, lazy sharing, and dictionary selection across
//! official `flick/js` and `flick/go` backend components (#2093).

mod common;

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
        "js" => Command::new("node")
            .arg(dir.join("dist/flick-main.js"))
            .args(args)
            .current_dir(dir)
            .output()
            .expect("node runs"),
        "go" => Command::new(dir.join("dist").join(executable("main")))
            .args(args)
            .current_dir(dir)
            .output()
            .expect("go binary runs"),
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
            "{label} ({target}, release={release}, args={args:?}) mismatch"
        );
    }
}

fn assert_four_way_traps(dir: &Path, args: &[&str], label: &str) {
    for (target, release) in [("js", false), ("js", true), ("go", false), ("go", true)] {
        let (ok, stdout, stderr) = run_built(dir, target, release, args);
        assert!(
            !ok,
            "{label} ({target}, release={release}, args={args:?}) must trap at runtime; stdout={stdout} stderr={stderr}"
        );
    }
}

const LIB_2093: &str = "\
module App.Lib exposing (Maybe(..), inc_never, make_adder, apply_two, keep_first, staged, priv_trap, pair_order, map_maybe, with_default)

type Maybe a = Nothing | Just a

priv_pow : BigInt -> BigInt
let priv_pow = (2n **)

@inline never
inc_never : Int -> Int
let inc_never = (+ 1)

@inline
make_adder : Int -> Int -> Int
let make_adder k x = x + k

@inline
apply_two : (Int -> Int) -> (Int -> Int) -> Int -> (Int, Int)
let apply_two f g x = (f x, g x)

@inline
keep_first : Int -> BigInt -> Int
let keep_first a _b = a

@inline
staged : BigInt -> BigInt -> BigInt
let staged x =
  let checked = 2n ** x
  fun y -> checked + y

@inline
priv_trap : BigInt -> BigInt
let priv_trap n = priv_pow n + 1n

@inline
pair_order : Int -> Int -> Int
let pair_order a b = a * 10 + b

@inline
map_maybe : (a -> b) -> Maybe a -> Maybe b
let map_maybe f m =
  match m with
  | Nothing -> Nothing
  | Just x -> Just (f x)

@inline
with_default : a -> Maybe a -> a
let with_default fallback m =
  match m with
  | Nothing -> fallback
  | Just x -> x
";

const APP_2093: &str = "\
module App.Main exposing (main)

import App.Lib exposing (Maybe(..))
import Host
import List
import Option
import Platform
import Ref

type error Boom = Boom

main : Unit ->{State, Host.Arguments, Host.Console} Unit
let main () =
  let mode = Option.with_default \"ok\" (List.get 0 (Platform.args ()))
  match mode with
  | \"unused_trap\" ->
    Platform.stdout_line (show (App.Lib.keep_first 7 (2n ** (-1n))))
  | \"staged_trap\" ->
    Platform.stdout_line (show (App.Lib.staged (-1n) 5n))
  | \"piped_staged_trap\" ->
    Platform.stdout_line (show (5n |> App.Lib.staged (-1n)))
  | \"priv_trap\" ->
    Platform.stdout_line (show (App.Lib.priv_trap (-1n)))
  | _ ->
    let f1 = App.Lib.make_adder 10
    let f2 = App.Lib.make_adder 100
    let env_pair = App.Lib.apply_two f1 f2 5
    let closed_never = App.Lib.inc_never 41
    let r = Ref.make 2
    let left () =
      Ref.set r (Ref.get r + 1)
      Ref.get r
    let right () =
      Ref.set r (Ref.get r * 4)
      Ref.get r
    let piped = left () |> App.Lib.pair_order (right ())
    let log = Ref.make \"\"
    let _ =
      try
        scope {
          defer { Ref.set log (Ref.get log ++ \"D>\") }
          Ref.set log (Ref.get log ++ \"B>\")
          Fail.fail Boom
        }
      with
      | Boom -> Ref.set log (Ref.get log ++ \"H\")
    let m = Just 21 |> App.Lib.map_maybe (* 2) |> App.Lib.with_default 0
    Platform.stdout_line (show (env_pair, closed_never, piped, m, App.Lib.keep_first 7 (2n ** 3n)))
    Platform.stdout_line (Ref.get log)
";

#[test]
#[ignore = "runs JS and Go debug/release binaries via official components; run `just e2e-tests`"]
fn eval_and_inline_hints_preserve_order_traps_and_cleanup_2093() {
    let dir = project(
        "opt_inline_hints_2093",
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", LIB_2093),
            ("src/App/Main.fl", APP_2093),
        ],
    );
    // left() sets r=3; right() sets r=12; pair_order 12 3 = 123.
    assert_four_way_stdout(
        &dir,
        &["ok"],
        "((15, 105), 42, 123, 42, 7)\nB>D>H\n",
        "2093_ok",
    );
    assert_four_way_traps(&dir, &["unused_trap"], "2093_unused_trap");
    assert_four_way_traps(&dir, &["staged_trap"], "2093_staged_trap");
    assert_four_way_traps(&dir, &["piped_staged_trap"], "2093_piped_staged_trap");
    assert_four_way_traps(&dir, &["priv_trap"], "2093_priv_trap");
}
