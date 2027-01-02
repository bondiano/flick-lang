//! Incremental CLI build cache and path-package cache tests for `@inline`
//! hint edits, imported body edits, re-exports, newly-available bodies, and
//! `@native` target selection (#2094).

mod common;

use std::fs;
use std::path::Path;
use std::process::Command;

use common::{APP, flick_in, project};
use flick_core::build::go::executable;

fn build_with_log(dir: &Path, target: &str, extra: &[&str]) -> (bool, String) {
    let mut args = vec!["build", "--target", target, "--profile", "release"];
    args.extend_from_slice(extra);
    let out = flick_in(dir, &args);
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        out.status.success(),
        "flick {args:?} failed:\nstdout:\n{}\nstderr:\n{stderr}",
        String::from_utf8_lossy(&out.stdout),
    );
    (stderr.contains("Restoring cached artifacts"), stderr)
}

fn run_dist(dir: &Path, target: &str, args: &[&str]) -> String {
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
            .expect("go runs"),
        other => panic!("unsupported target {other}"),
    };
    assert!(
        out.status.success(),
        "run {target} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn app_artifact(dir: &Path, target: &str) -> String {
    let path = match target {
        "js" => dir.join("dist/App/Main.js"),
        "go" => dir.join("dist/go/main/m_App_Main/m_App_Main.go"),
        other => panic!("unsupported target {other}"),
    };
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

fn clean_artifact(name: &str, files: &[(&str, &str)], target: &str, extra: &[&str]) -> String {
    let clean = project(name, files);
    let (hit, _) = build_with_log(&clean, target, extra);
    assert!(!hit, "clean build {name} must not be a cache hit");
    app_artifact(&clean, target)
}

const APP_MAIN: &str = "\
module App.Main exposing (other, known, main)

import App.Lib
import Host
import Int
import List
import Option
import Platform

other : Int -> Int
let other x = App.Lib.inc x

known : Int
let known = App.Lib.inc 41

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let raw = Option.with_default \"41\" (List.at 0 (Platform.args ()))
  let n = Option.with_default 0 (Int.parse raw)
  Platform.stdout_line (show (other n))
  Platform.stdout_line (show known)
";

fn lib_with(hint: &str, delta: i32) -> String {
    let attr = if hint.is_empty() {
        String::new()
    } else {
        format!("{hint}\n")
    };
    format!("module App.Lib exposing (inc)\n\n{attr}inc : Int -> Int\nlet inc = (+ {delta})\n")
}

#[test]
#[ignore = "runs JS and Go release builds via official components; run `just e2e-tests`"]
fn rebuild_invalidates_hint_only_and_body_only_edits_2094() {
    let v_plain = lib_with("", 1);
    let v_always = lib_with("@inline always", 1);
    let v_never = lib_with("@inline never", 1);
    let v_prefer_2 = lib_with("@inline", 2);
    let v_never_2 = lib_with("@inline never", 2);

    let dir = project(
        "opt_cache_2094_hints",
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", &v_plain),
            ("src/App/Main.fl", APP_MAIN),
        ],
    );

    for target in ["js", "go"] {
        fs::write(dir.join("src/App/Lib.fl"), &v_plain).expect("write plain");
        let (hit0, _) = build_with_log(&dir, target, &[]);
        assert!(!hit0, "initial {target} build must miss");
        assert_eq!(run_dist(&dir, target, &["41"]), "42\n42\n");
        let (hit_same, _) = build_with_log(&dir, target, &[]);
        assert!(hit_same, "unchanged {target} rebuild must hit cache");

        // Hint-only cycle: automatic -> always -> never -> automatic.
        let steps: [(&str, &str, bool); 3] = [
            ("always", &v_always, true),
            ("never", &v_never, false),
            ("plain_back", &v_plain, false),
        ];
        for (label, lib_src, expect_inlined) in steps {
            fs::write(dir.join("src/App/Lib.fl"), lib_src).expect("write hint step");
            let (hit, _) = build_with_log(&dir, target, &[]);
            if label != "plain_back" {
                assert!(!hit, "{target} {label} hint edit must miss cache");
            }
            let warm = app_artifact(&dir, target);
            let clean = clean_artifact(
                &format!("opt_cache_2094_clean_{target}_{label}"),
                &[
                    ("flick.toml", APP),
                    ("src/App/Lib.fl", lib_src),
                    ("src/App/Main.fl", APP_MAIN),
                ],
                target,
                &[],
            );
            assert_eq!(warm, clean, "{target} {label}: warm vs clean artifact");
            let call_sig = if target == "js" {
                "$m_App$Lib.inc("
            } else {
                "F_App_Lib__inc("
            };
            assert_eq!(
                !warm.contains(call_sig),
                expect_inlined,
                "{target} {label} inline shape:\n{warm}"
            );
            assert_eq!(run_dist(&dir, target, &["41"]), "42\n42\n");
        }

        // Body-only edits (`+ 1` -> `+ 2`): accepted import and `@inline never`
        // must both refresh dynamic and folded `41` -> `43`.
        for (label, lib_src, expect_inlined) in [
            ("prefer_plus2", &v_prefer_2, true),
            ("never_plus2", &v_never_2, false),
        ] {
            fs::write(dir.join("src/App/Lib.fl"), lib_src).expect("write body step");
            let (hit, _) = build_with_log(&dir, target, &[]);
            assert!(!hit, "{target} {label} body edit must miss cache");
            let warm = app_artifact(&dir, target);
            let clean = clean_artifact(
                &format!("opt_cache_2094_clean_{target}_{label}"),
                &[
                    ("flick.toml", APP),
                    ("src/App/Lib.fl", lib_src),
                    ("src/App/Main.fl", APP_MAIN),
                ],
                target,
                &[],
            );
            assert_eq!(warm, clean, "{target} {label}: warm vs clean artifact");
            let call_sig = if target == "js" {
                "$m_App$Lib.inc("
            } else {
                "F_App_Lib__inc("
            };
            assert_eq!(
                !warm.contains(call_sig),
                expect_inlined,
                "{target} {label} inline shape:\n{warm}"
            );
            assert_eq!(run_dist(&dir, target, &["41"]), "43\n43\n");
        }
    }
}

fn verify_reexport_and_availability() {
    let facade =
        "module App.Facade exposing (inc, shifted)\n\nimport App.Lib exposing (inc, shifted)\n";
    let main_reexport = "\
module App.Main exposing (other, via_shift, known, main)

import App.Facade as F
import Host
import Int
import List
import Option
import Platform

other : Int -> Int
let other x = F.inc x

via_shift : Int -> Int
let via_shift x = F.shifted x

known : Int
let known = F.inc 41

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let raw = Option.with_default \"41\" (List.at 0 (Platform.args ()))
  let n = Option.with_default 0 (Int.parse raw)
  Platform.stdout_line (show (other n))
  Platform.stdout_line (show (via_shift n))
  Platform.stdout_line (show known)
";
    let lib_priv = "\
module App.Lib exposing (inc, shifted)

delta : Int
let delta = 10

@inline
inc : Int -> Int
let inc = (+ 1)

@inline
shifted : Int -> Int
let shifted x = x + delta
";
    let lib_exposed = "\
module App.Lib exposing (inc, shifted, delta)

delta : Int
let delta = 10

@inline
inc : Int -> Int
let inc = (+ 2)

@inline
shifted : Int -> Int
let shifted x = x + delta
";
    let reexport_dir = project(
        "opt_cache_2094_reexport",
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", lib_priv),
            ("src/App/Facade.fl", facade),
            ("src/App/Main.fl", main_reexport),
        ],
    );
    let (hit, _) = build_with_log(&reexport_dir, "js", &[]);
    assert!(!hit);
    let before_js = app_artifact(&reexport_dir, "js");
    assert!(before_js.contains("$m_App$Lib.shifted("), "{before_js}");
    assert_eq!(run_dist(&reexport_dir, "js", &["41"]), "42\n51\n42\n");

    // Expose `delta` and bump `inc`: previously declined `shifted` must now inline.
    fs::write(reexport_dir.join("src/App/Lib.fl"), lib_exposed).expect("expose delta");
    let (hit2, _) = build_with_log(&reexport_dir, "js", &[]);
    assert!(!hit2, "exposing dependency must miss cache");
    let after_js = app_artifact(&reexport_dir, "js");
    let clean_js = clean_artifact(
        "opt_cache_2094_reexport_clean",
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", lib_exposed),
            ("src/App/Facade.fl", facade),
            ("src/App/Main.fl", main_reexport),
        ],
        "js",
        &[],
    );
    assert_eq!(after_js, clean_js);
    assert!(
        !after_js.contains("$m_App$Lib.shifted("),
        "newly eligible body must expand after cache miss:\n{after_js}"
    );
    assert_eq!(run_dist(&reexport_dir, "js", &["41"]), "43\n51\n43\n");
}

fn verify_path_package() {
    let pkg_toml = "\
schema-version = 1

[package]
name = \"mylib\"
version = \"0.1.0\"

[project]
kind = \"lib\"
";
    let pkg_v1 = "\
module Mylib exposing (bump)

bump : Int -> Int
let bump = (+ 1)
";
    let pkg_v2 = "\
module Mylib exposing (bump)

@inline
bump : Int -> Int
let bump = (+ 2)
";
    let app_toml = APP.replace(
        "[dependencies]\n",
        "[dependencies]\nmylib = { path = \"../mylib\" }\n",
    );
    let root = project(
        "opt_cache_2094_pkg",
        &[
            ("mylib/flick.toml", pkg_toml),
            ("mylib/src/Mylib.fl", pkg_v1),
            ("app/flick.toml", &app_toml),
            (
                "app/src/App/Main.fl",
                "\
module App.Main exposing (call_bump, known, main)

import Host
import Int
import List
import Mylib
import Option
import Platform

call_bump : Int -> Int
let call_bump x = Mylib.bump x

known : Int
let known = Mylib.bump 41

main : Unit ->{Host.Arguments, Host.Console} Unit
let main () =
  let raw = Option.with_default \"41\" (List.at 0 (Platform.args ()))
  let n = Option.with_default 0 (Int.parse raw)
  Platform.stdout_line (show (call_bump n))
  Platform.stdout_line (show known)
",
            ),
        ],
    );
    let app_dir = root.join("app");
    let (h1, _) = build_with_log(&app_dir, "js", &[]);
    assert!(!h1);
    assert_eq!(run_dist(&app_dir, "js", &["41"]), "42\n42\n");
    let (h2, _) = build_with_log(&app_dir, "js", &[]);
    assert!(h2, "unchanged path package rebuild must hit cache");

    fs::write(root.join("mylib/src/Mylib.fl"), pkg_v2).expect("edit path package");
    let (h3, _) = build_with_log(&app_dir, "js", &[]);
    assert!(!h3, "edited path package must miss build and package cache");
    let js_pkg = app_artifact(&app_dir, "js");
    assert!(
        !js_pkg.contains("Mylib.bump("),
        "hinted path-package function must inline on JS:\n{js_pkg}"
    );
    assert_eq!(run_dist(&app_dir, "js", &["41"]), "43\n43\n");
}

fn verify_native_selection() {
    let native_lib = "\
module App.Lib exposing (hypot_sq)

import Float

@inline
hypot_sq : Float -> Float -> Float
let hypot_sq a b = Float.sqrt (a * a + b * b)
  @native \"Math.hypot\" when js
";
    let native_main = "\
module App.Main exposing (calc, main)

import App.Lib
import Host
import Platform

calc : Float -> Float -> Float
let calc a b = App.Lib.hypot_sq a b

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (calc 3.0 4.0))
";
    let native_dir = project(
        "opt_cache_2094_native",
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", native_lib),
            ("src/App/Main.fl", native_main),
        ],
    );
    let (nh1, _) = build_with_log(&native_dir, "js", &[]);
    assert!(!nh1);
    assert_eq!(run_dist(&native_dir, "js", &[]), "5\n");
    let (nh2, _) = build_with_log(&native_dir, "js", &["--no-native-overrides"]);
    assert!(!nh2, "toggling --no-native-overrides must miss cache");
    assert_eq!(run_dist(&native_dir, "js", &[]), "5\n");
    let js_no_native = app_artifact(&native_dir, "js");
    let clean_no_native = clean_artifact(
        "opt_cache_2094_native_clean",
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", native_lib),
            ("src/App/Main.fl", native_main),
        ],
        "js",
        &["--no-native-overrides"],
    );
    assert_eq!(js_no_native, clean_no_native);
}

#[test]
#[ignore = "runs JS and Go release builds via official components; run `just e2e-tests`"]
fn rebuild_covers_reexport_path_package_availability_and_native_2094() {
    verify_reexport_and_availability();
    verify_path_package();
    verify_native_selection();
}
