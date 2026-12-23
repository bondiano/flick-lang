//! What a package may watch: calls, a tag and a service.

use std::fs;

use super::{LIB, app, flick, trace};

/// A module of the library with a maker and a service.
const MARKS: &str = "module Marks exposing (fresh, Tick)\n\n@maker\nfresh : Float -> Float\nlet fresh n = n\n\nservice Tick =\n  now : Unit ->{} Float\n";

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_wasm_plugin_watches_a_tag_and_a_service() {
    let main = "module App.Main exposing (main, made, timed)\n\nimport Marks\n\nmade : Float -> Float\nlet made n = Marks.fresh n\n\ntimed : Unit ->{Marks.Tick} Float\nlet timed () = Marks.Tick.now ()\n\nmain : Unit ->{; AppError} Unit\nlet main () = ()\n";
    let root = app("plugins-marks", main);
    let watch = "watch = [\"@maker\", \"Marks.Tick\"]\n";
    let lib = LIB.replace("watch = [\"Pairs.tally\", \"*.boom\"]\n", watch);
    assert!(lib.contains(watch));
    fs::write(root.join("lib/flick.toml"), lib).expect("write");
    fs::write(root.join("lib/src/Marks.fl"), MARKS).expect("write");
    let checked = flick(&root, &["check"]);
    let stderr = String::from_utf8_lossy(&checked.stderr);
    assert!(!checked.status.success(), "{stderr}");
    // the name of a maker inside a function, with the row of the function
    assert!(stderr.contains("pairs/X006"), "{stderr}");
    let named = "`Marks.fresh` reaches `Marks.fresh` of `@maker` inside {}";
    assert!(stderr.contains(named), "{stderr}");
    // the function whose signature names the service, with what it gives
    assert!(stderr.contains("pairs/X007"), "{stderr}");
    let asks = "`timed` asks for `Marks.Tick` to give `Float`";
    assert!(stderr.contains(asks), "{stderr}");
}

/// A module that calls `tally` twice, once with a count of `n`.
fn counting(n: &str) -> String {
    format!(
        "module App.Main exposing (main, counted)\n\nimport Pairs exposing (tally)\nimport Host\nimport Platform\n\ncounted : Float\nlet counted = tally {n} + tally 2.0\n\nmain : Unit ->{{Host.Console; AppError}} Unit\nlet main () = Platform.stdout_line (show counted)\n"
    )
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_wasm_plugin_checks_the_calls_its_package_watches() {
    let root = app("plugins-calls", &counting("0.0"));
    let checked = flick(&root, &["check"]);
    let stderr = String::from_utf8_lossy(&checked.stderr);
    assert!(!checked.status.success(), "{stderr}");
    assert!(stderr.contains("pairs/X005"), "{stderr}");
    assert!(stderr.contains("`tally` counts from one"), "{stderr}");
    // the two calls of `tally` and the two places that name it go in
    // one call of the plugin; `version` is no watched name
    assert!(
        trace(&root).iter().any(|l| l == "check-calls pairs 4"),
        "{:?}",
        trace(&root)
    );
    // a count of one is what the plugin accepts
    fs::write(root.join("app/src/App/Main.fl"), counting("1.0")).expect("write");
    let checked = flick(&root, &["check"]);
    assert!(checked.status.success(), "{checked:?}");
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_package_without_watch_is_asked_about_no_calls() {
    let root = app("plugins-unwatched", &counting("0.0"));
    let lib = LIB.replace("watch = [\"Pairs.tally\", \"*.boom\"]\n", "");
    fs::write(root.join("lib/flick.toml"), lib).expect("write");
    let checked = flick(&root, &["check"]);
    assert!(checked.status.success(), "{checked:?}");
    assert!(
        !trace(&root).iter().any(|l| l.starts_with("check-calls")),
        "{:?}",
        trace(&root)
    );
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_reference_to_a_watched_function_is_a_place_but_no_call() {
    let main = "module App.Main exposing (main, counter)\n\nimport Pairs exposing (tally)\n\ncounter : Float -> Float\nlet counter = tally\n\nmain : Unit ->{; AppError} Unit\nlet main () = ()\n";
    let root = app("plugins-calls-reference", main);
    let checked = flick(&root, &["check"]);
    // the plugin is told where the name stands, and has no call to check
    assert!(checked.status.success(), "{checked:?}");
    assert!(
        trace(&root).iter().any(|l| l == "check-calls pairs 1"),
        "{:?}",
        trace(&root)
    );
}

#[test]
#[ignore = "needs prebuilt guest plugin fixtures: run `just wasm-plugins`"]
fn a_plugin_that_fails_on_the_calls_is_reported_with_its_package() {
    let main = "module App.Main exposing (main, boomed)\n\nimport Pairs exposing (boom)\nimport Host\nimport Platform\n\nboomed : Float\nlet boomed = boom 1.0\n\nmain : Unit ->{Host.Console; AppError} Unit\nlet main () = Platform.stdout_line (show boomed)\n";
    let root = app("plugins-calls-fail", main);
    let checked = flick(&root, &["check"]);
    let stderr = String::from_utf8_lossy(&checked.stderr);
    assert!(!checked.status.success(), "{stderr}");
    assert!(stderr.contains("FLICK-P036"), "{stderr}");
    assert!(stderr.contains("plugin `pairs` failed"), "{stderr}");
}
