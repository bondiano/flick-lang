//! End-to-end CLI tests for `@inline` hint semantics, constant evaluation,
//! callback/pipe order, traps, lazy sharing, and dictionary selection across
//! official `flick/js` and `flick/go` backend components (#2093).

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

use common::{APP, flick_in, project};
use flick_core::build::go::executable;

fn run_built_with_flags(
    dir: &Path,
    target: &str,
    release: bool,
    no_native_overrides: bool,
    args: &[&str],
) -> (bool, String, String) {
    let profile = if release { "release" } else { "debug" };
    let mut build_args = vec!["build", "--target", target, "--profile", profile];
    if no_native_overrides {
        build_args.push("--no-native-overrides");
    }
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

fn run_built(dir: &Path, target: &str, release: bool, args: &[&str]) -> (bool, String, String) {
    run_built_with_flags(dir, target, release, false, args)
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

const USER_OPT_2095: &str = "\
module App.UserOpt exposing (Maybe(..), Outcome(..), map_maybe, with_default_maybe, map_outcome, map_err_outcome, bind_outcome, with_default_outcome)

type Maybe a = Nothing | Just a

type Outcome e a = Fail e | Good a

@inline
map_maybe : (a -> b) -> Maybe a -> Maybe b
let map_maybe f m =
  match m with
  | Nothing -> Nothing
  | Just x -> Just (f x)

@inline
with_default_maybe : a -> Maybe a -> a
let with_default_maybe fallback m =
  match m with
  | Nothing -> fallback
  | Just x -> x

@inline
map_outcome : (a -> b) -> Outcome e a -> Outcome e b
let map_outcome f r =
  match r with
  | Fail e -> Fail e
  | Good x -> Good (f x)

@inline
map_err_outcome : (e -> e2) -> Outcome e a -> Outcome e2 a
let map_err_outcome f r =
  match r with
  | Fail e -> Fail (f e)
  | Good x -> Good x

@inline
bind_outcome : (a -> Outcome e b) -> Outcome e a -> Outcome e b
let bind_outcome f r =
  match r with
  | Fail e -> Fail e
  | Good x -> f x

@inline
with_default_outcome : a -> Outcome e a -> a
let with_default_outcome fallback r =
  match r with
  | Fail _ -> fallback
  | Good x -> x
";

const SHADOW_2095: &str = "\
module App.Shadow exposing (with_default)

with_default : Int -> Option Int -> Int
let with_default fallback value =
  match value with
  | None -> fallback + 100
  | Some x -> x + 1000
";

const APP_2095: &str = "\
module App.Main exposing (main)

import App.Shadow
import App.UserOpt exposing (Maybe(..), Outcome(..))
import Host
import Int
import List
import Option
import Platform
import Result

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let raw = Option.with_default \"\" (List.get 0 (Platform.args ()))
  let parsed = Int.parse raw
  let m =
    match parsed with
    | None -> Nothing
    | Some n -> Just n
  let res =
    match parsed with
    | None -> Err \"bad\"
    | Some n -> Ok n
  let out =
    match parsed with
    | None -> Fail \"bad\"
    | Some n -> Good n
  let opt_pair = (
    parsed |> Option.map (* 2) |> Option.with_default 0,
    m |> App.UserOpt.map_maybe (* 2) |> App.UserOpt.with_default_maybe 0,
  )
  let res_pair = (
    res
      |> Result.map (* 2)
      |> Result.map_err (++ \"!\")
      |> Result.bind (fun n -> if n > 10 then Ok (n + 1) else Err \"small\")
      |> Result.with_default (-1),
    out
      |> App.UserOpt.map_outcome (* 2)
      |> App.UserOpt.map_err_outcome (++ \"!\")
      |> App.UserOpt.bind_outcome (fun n -> if n > 10 then Good (n + 1) else Fail \"small\")
      |> App.UserOpt.with_default_outcome (-1),
  )
  let xs = List.map (* 2) [1, 2, 3]
  let list_info = (List.head xs, List.is_empty xs, List.is_empty [])
  let shadow = App.Shadow.with_default 5 parsed
  Platform.stdout_line (show (opt_pair, res_pair, list_info, shadow))
";

#[test]
#[ignore = "runs JS and Go debug/release binaries via official components; run `just e2e-tests`"]
fn std_and_user_combinators_match_with_and_without_native_overrides_2095() {
    let dir = project(
        "opt_inline_hints_2095",
        &[
            ("flick.toml", APP),
            ("src/App/UserOpt.fl", USER_OPT_2095),
            ("src/App/Shadow.fl", SHADOW_2095),
            ("src/App/Main.fl", APP_2095),
        ],
    );
    let cases = [
        ("absent", "((0, 0), (-1, -1), (Some 2, false, true), 105)\n"),
        ("21", "((42, 42), (43, 43), (Some 2, false, true), 1021)\n"),
    ];
    for no_native in [false, true] {
        for (target, release) in [("js", false), ("js", true), ("go", false), ("go", true)] {
            for (arg, expected) in cases {
                let (ok, stdout, stderr) =
                    run_built_with_flags(&dir, target, release, no_native, &[arg]);
                assert!(
                    ok,
                    "2095 ({target}, release={release}, no_native={no_native}, arg={arg}) failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
                );
                assert_eq!(
                    stdout, expected,
                    "2095 ({target}, release={release}, no_native={no_native}, arg={arg}) mismatch"
                );
            }
        }
    }
}

#[test]
#[ignore = "runs JS and Go debug/release binaries via official components; run `just e2e-tests`"]
fn optimize_preserves_full_and_partial_calls_across_modules() {
    let lib = "\
module App.Lib exposing (fast, compact, trace)

@optimize(speed)
@inline never
fast : Int -> Int -> Int
let fast x y = x * 10 + y

@optimize(size)
@inline never
compact : Int -> Int -> Int
let compact x y = fast y x

@optimize(none)
trace : Int -> Int -> Int
let trace x y = fast x y + compact x y
";
    let main = "\
module App.Main exposing (main)

import App.Lib as Lib
import Host
import List
import Platform

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  let apply = Lib.trace n
  Platform.stdout_line (show (Lib.fast n 4, Lib.compact n 4, apply 4, Lib.trace 4 n))
";
    let dir = project(
        "optimize_calls",
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", lib),
            ("src/App/Main.fl", main),
        ],
    );
    assert_four_way_stdout(&dir, &["x", "y"], "(24, 42, 66, 66)\n", "optimize");
}

/// Everything `target` generated in the last build of `dir`, one text.
fn generated(dir: &Path, extension: &str) -> String {
    let mut text = String::new();
    let mut pending = vec![dir.join("dist")];
    while let Some(folder) = pending.pop() {
        for entry in fs::read_dir(&folder).expect("a build folder") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == extension) {
                text.push_str(&fs::read_to_string(&path).expect("generated code"));
            }
        }
    }
    text
}

const KEPT: &str = "\
module App.Kept exposing (hidden, ops, same)

@inline never
hidden : Int -> Int
let hidden n = n * 7919 + 1

ops : Int -> { run : Int -> Int; by : Int }
let ops by = { run = hidden; by = by }

@inline never
same : Eq a => a -> a -> Int
let same a b = if a == b then 7907 else 2
";

const KEPT_APP: &str = "\
module App.Main exposing (main)

import App.Kept
import Host
import List
import Platform

type Colour
  = Red
  | Green
  deriving Eq

held : Int -> Int
let held = (App.Kept.ops 2).run

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let n = List.length (Platform.args ())
  let colour = if n > 1 then Red else Green
  Platform.stdout_line (show (held n, App.Kept.hidden n, App.Kept.same n 2, App.Kept.same colour Red))
";

#[test]
#[ignore = "runs JS and Go debug/release binaries via official components; run `just e2e-tests`"]
fn never_keeps_one_copy_behind_records_and_specialization() {
    let dir = project(
        "inline_never_copies",
        &[
            ("flick.toml", APP),
            ("src/App/Kept.fl", KEPT),
            ("src/App/Main.fl", KEPT_APP),
        ],
    );
    let expected = "(15839, 15839, 7907, 7907)\n";
    for (target, extension) in [("js", "js"), ("go", "go")] {
        let (ok, stdout, stderr) = run_built(&dir, target, true, &["x", "y"]);
        assert!(ok, "{target}: {stderr}");
        assert_eq!(stdout, expected, "{target}");
        let code = generated(&dir, extension);
        // the body is written once, where the function is
        assert_eq!(code.matches("7919").count(), 1, "{target}:\n{code}");
    }
    let built = flick_in(
        &dir,
        &[
            "build",
            "--target",
            "js",
            "--profile",
            "release",
            "--typescript",
        ],
    );
    assert!(built.status.success(), "{built:?}");
    let code = generated(&dir, "ts");
    assert_eq!(code.matches("7919").count(), 1, "typescript:\n{code}");
    assert_four_way_stdout(&dir, &["x", "y"], expected, "never");
}

/// A list operation a target writes as a loop calls its callback as the
/// function does: in order, once an element, and never for an empty list.
#[test]
#[ignore = "runs JS and Go debug/release binaries via official components; run `just e2e-tests`"]
fn list_loops_call_the_callback_as_the_function_does() {
    let main = "\
module App.Main exposing (main)

import Host
import List
import Option
import Platform

power : BigInt -> BigInt
let power n = 2n ** n + 1n

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let args = Platform.args ()
  let n = List.length args
  let powers = List.map (fun _ -> 0n - 1n) (List.drop 1 args)
  let xs = [n, n + 1, n + 2]
  let folded = xs |> List.fold_left (fun a x -> a * 10 + x) 0
  let mapped = xs |> List.map (fun x -> x * 2 + n)
  let named = List.map power powers
  let written = powers |> List.map (fun p -> 2n ** p + 1n)
  let all = Option.all (List.map (fun x -> if x > n + 1 then None else Some (x * 2)) xs)
  Platform.stdout_line (show (folded, mapped, all, List.length named + List.length written))
";
    let dir = project(
        "inline_list_loops",
        &[("flick.toml", APP), ("src/App/Main.fl", main)],
    );
    assert_four_way_stdout(&dir, &["x"], "(123, [3, 5, 7], None, 0)\n", "loops");
    assert_four_way_traps(&dir, &["x", "y"], "loops_trap");
}
