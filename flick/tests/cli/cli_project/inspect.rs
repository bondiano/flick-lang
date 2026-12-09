use super::*;
use flick_core::iface;
use std::fs;

#[test]
fn inspect_prints_each_representation() {
    let dir = project(
        "cli_inspect",
        &[("flick.toml", STD_LIB), ("src/Lib/Api.fl", API)],
    );
    for (args, expected) in [
        (&["inspect", "Lib.Api", "--emit", "ast"][..], "SourceFile"),
        (
            &["inspect", "Lib.Api", "--emit", "typed-ir"],
            "module Lib.Api",
        ),
        (
            &["inspect", "Lib.Api", "--emit", "output"],
            "export const measure",
        ),
        (
            &["inspect", "Lib.Api", "--emit", "output", "--typescript"],
            "export const measure",
        ),
        (
            &["inspect", "Lib.Api", "--emit", "iface"],
            "\"module\": \"Lib.Api\"",
        ),
        (&["inspect", "Lib.Api", "--emit", "mapping"], "\"mappings\""),
    ] {
        let out = flick_in(&dir, args);
        assert_eq!(code(&out), Some(0), "{args:?}: {out:?}");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(text.contains(expected), "{args:?}: `{expected}` in\n{text}");
    }
    assert_eq!(
        code(&flick_in(
            &dir,
            &["inspect", "Lib.Nope", "--emit", "output"]
        )),
        Some(2)
    );
}

#[test]
fn inspect_and_build_do_not_publish_a_broken_interface() {
    let broken = "module Lib.Api exposing (value)\nvalue : Int\nlet value = missingValue\n";
    let dir = project(
        "cli_inspect_broken_interface",
        &[("flick.toml", LIB), ("src/Lib/Api.fl", broken)],
    );
    for args in [&["inspect", "Lib.Api", "--emit", "iface"][..], &["build"]] {
        let out = flick_in(&dir, args);
        assert_ne!(code(&out), Some(0), "{args:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{args:?}: {out:?}");
        let errors = String::from_utf8_lossy(&out.stderr);
        assert!(
            errors.contains("FLICK-T001") && errors.contains("missingValue"),
            "{errors}"
        );
        assert!(!dir.join("dist/Lib/Api.iface").exists());
    }
}

#[test]
fn inspect_writes_a_readable_builtin_interface() {
    let dir = project(
        "cli_inspect_builtin_interface",
        &[("flick.toml", STD_LIB), ("src/Lib/Api.fl", API)],
    );
    let output = flick_in(&dir, &["inspect", "Prelude", "--emit", "iface"]);
    assert_eq!(code(&output), Some(0), "{output:?}");
    let interface = iface::read(&output.stdout, "Prelude").expect("valid builtin");
    assert!(!interface.exports.is_empty());
}

#[test]
fn inspect_output_release_matches_build_release() {
    let source = concat!(
        "module App.Main exposing (main, helper)\n\n",
        "import Host\nimport Platform\n\n",
        "helper : Int -> Int\n",
        "let helper x = Option.with_default 0 (Some (x + 1))\n\n",
        "main : Unit ->{Host.Console; AppError} Unit\n",
        "let main () = Platform.stdout_line (show (helper 41))\n",
    );
    let dir = project(
        "cli_inspect_release_output",
        &[("flick.toml", APP), ("src/App/Main.fl", source)],
    );
    let built = flick_in(&dir, &["build", "--profile", "release"]);
    assert_eq!(code(&built), Some(0), "{built:?}");
    let expected = fs::read_to_string(dir.join("dist/App/Main.js")).expect("built Main.js");

    let inspected = flick_in(
        &dir,
        &[
            "inspect",
            "App.Main",
            "--emit",
            "output",
            "--profile",
            "release",
        ],
    );
    assert_eq!(code(&inspected), Some(0), "{inspected:?}");
    assert_eq!(String::from_utf8_lossy(&inspected.stdout), expected);

    let debug_inspected = flick_in(
        &dir,
        &[
            "inspect",
            "App.Main",
            "--emit",
            "output",
            "--profile",
            "debug",
        ],
    );
    assert_eq!(code(&debug_inspected), Some(0), "{debug_inspected:?}");
    assert_ne!(String::from_utf8_lossy(&debug_inspected.stdout), expected);
}
