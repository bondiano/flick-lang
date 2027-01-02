use super::Session;
use serde_json::Value;

/// Registers a package of the checkout as the page does, with `plugin` in the
/// process instead of its component.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn populate_test_package(
    virtual_pkgs: &mut crate::VirtualPackages,
    package: &str,
    plugin: impl flick_plugin::Plugin + Send + Sync + 'static,
) {
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::Path;
    use std::sync::Arc;

    use flick_core::plugin::Native;

    fn collect(root: &Path, dir: &Path) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        for entry in fs::read_dir(dir).expect("read the sources of a package") {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                out.extend(collect(root, &path));
            } else if path.extension().and_then(|e| e.to_str()) == Some("fl") {
                let rel = path
                    .strip_prefix(root)
                    .expect("relative")
                    .to_string_lossy()
                    .replace('\\', "/");
                out.insert(rel, fs::read_to_string(&path).expect("read .fl"));
            }
        }
        out
    }

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../packages/{package}/src"));
    virtual_pkgs.register_package(package, collect(&root, &root));
    virtual_pkgs.register_plugin(package, Arc::new(Native::new(package, plugin)));
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn populate_test_ui(virtual_pkgs: &mut crate::VirtualPackages) {
    populate_test_package(virtual_pkgs, "ui", flick_plugin_ui::UiPlugin);
}

#[test]
fn playground_compiles_and_queries_an_inline_module() {
    let source = "module Main exposing (main)\n\nimport Host\nimport Platform\nmodule Child exposing (answer) =\n  let answer = 42\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show Child.answer)\n";
    let mut session = Session::new();
    let diagnostics: Value = serde_json::from_str(&session.update(source)).expect("JSON");
    assert_eq!(diagnostics, serde_json::json!([]));
    let built: Value = serde_json::from_str(&session.emit("debug")).expect("JSON");
    assert!(
        built["js"]
            .as_str()
            .is_some_and(|js| js.contains("Child$answer")),
        "{built}"
    );
    let at = u32::try_from(source.find("Child.answer").expect("use") + 6).expect("offset");
    let hover: Value = serde_json::from_str(&session.hover(at)).expect("JSON");
    assert!(
        hover["text"]
            .as_str()
            .is_some_and(|text| text.contains("Int")),
        "{hover}"
    );
}

#[test]
fn a_playground_program_runs_on_flicks_own_runtime() {
    let mut session = Session::new();
    session.update("module Main exposing (main)\n\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line \"hi\"\n");
    let built: Value = serde_json::from_str(&session.emit("debug")).expect("JSON");
    let runner = built["files"]["flick-main.js"].as_str().expect("a runner");
    assert!(
        runner.contains("from \"@flick-lang/runtime/rt/entry\""),
        "{runner}"
    );
    assert!(
        !runner.contains("from \"@flick-lang/runtime/rt\""),
        "{runner}"
    );
    assert!(!runner.contains("@flick-lang/effect-ts"), "{runner}");
}

#[test]
fn playground_checks_constant_preconditions_across_edits() {
    let source = r"module Main exposing (..)

import Host
import Platform

// 💰
withdraw : Int -> Int -> Int
let withdraw balance amount where require (0 <= amount && amount <= balance) =
  balance - amount

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (withdraw 1000 350))
";
    let mut session = Session::new();
    assert_eq!(session.update(source), "[]");

    let call = "withdraw (-1000) 150505";
    let invalid = source.replace("withdraw 1000 350", call);
    let diagnostics: Value = serde_json::from_str(&session.update(&invalid)).expect("JSON");
    let assert_span = |location: &Value, text: &str| {
        let start = invalid
            .split_once(text)
            .expect("span")
            .0
            .encode_utf16()
            .count();
        assert_eq!(location["from"], start, "{diagnostics}");
        assert_eq!(
            location["to"],
            start + text.encode_utf16().count(),
            "{diagnostics}"
        );
    };
    let error = &diagnostics[0];
    assert_eq!(error["code"], "FLICK-T148", "{diagnostics}");
    assert_eq!(error["severity"], "error");
    let message = error["message"].as_str().expect("message");
    assert!(message.contains("balance = -1000"), "{message}");
    assert!(message.contains("amount = 150505"), "{message}");
    assert_span(error, call);
    assert_span(
        &error["related"][0],
        "require (0 <= amount && amount <= balance)",
    );

    assert_eq!(
        session.update(&invalid.replace(call, "withdraw 1000 (500 + 500)")),
        "[]"
    );
    let dynamic = source.replace("withdraw 1000 350", "spend 350")
        + "\nspend : Int -> Int\nlet spend amount = withdraw 1000 amount\n";
    assert_eq!(session.update(&dynamic), "[]");
}

#[test]
fn callback_note_tracks_utf16_positions_across_edits() {
    let source = "module Main exposing (..)\n\n// 🌙\nlabels : List Int -> List Int\nlet labels xs = xs |> List.map (fun _ -> \"ошибка🌙\")\n";
    let literal = "\"ошибка🌙\"";
    let mut session = Session::new();
    for text in [source.to_owned(), source.replace("🌙\n", "text\n")] {
        let diagnostics: Value = serde_json::from_str(&session.update(&text)).expect("JSON");
        let error = &diagnostics[0];
        assert_eq!(error["code"], "FLICK-T003", "{diagnostics}");
        let start = text
            .split_once(literal)
            .expect("literal")
            .0
            .encode_utf16()
            .count();
        let note = &error["related"][0];
        assert_eq!(note["path"], "Main.fl");
        assert_eq!(note["from"], start);
        assert_eq!(note["to"], start + literal.encode_utf16().count());

        let repaired = text.replace(literal, "42");
        let clean: Value = serde_json::from_str(&session.update(&repaired)).expect("JSON");
        assert_eq!(clean, serde_json::json!([]));
    }
}

#[test]
fn playground_handles_defer_and_errdefer_hover_emit_and_utf16_updates() {
    let mut session = Session::new();
    let src1 = "module Main exposing (main)\n\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () =\n  let _ = \"😀\"\n  scope outer {\n    defer { Platform.stdout_line \"d\" }\n    errdefer { Platform.stdout_line \"e\" }\n  }\n";
    let diags: Value = serde_json::from_str(&session.update(src1)).expect("JSON");
    assert_eq!(diags, serde_json::json!([]));
    let built: Value = serde_json::from_str(&session.emit("debug")).expect("JSON");
    assert!(built["js"].is_string(), "{built}");

    // UTF-16 offset of `defer` after surrogate pair `😀` on earlier line
    let defer_byte = src1.find("defer {").expect("defer");
    let defer_u16 = u32::try_from(src1[..defer_byte].encode_utf16().count()).expect("u16");
    let hover1: Value = serde_json::from_str(&session.hover(defer_u16 + 1)).expect("JSON");
    assert!(
        hover1["text"]
            .as_str()
            .is_some_and(|t| t.contains("`scope outer`") && t.contains("line 8, column 3")),
        "{hover1}"
    );

    // Stale-edit check: wrapping in an inner scope immediately refreshes owner hover
    let src2 = "module Main exposing (main)\n\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () =\n  scope outer {\n    scope inner {\n      errdefer { Platform.stdout_line \"e\" }\n    }\n  }\n";
    let diags2: Value = serde_json::from_str(&session.update(src2)).expect("JSON");
    assert_eq!(diags2, serde_json::json!([]));
    let err_byte = src2.find("errdefer {").expect("errdefer");
    let err_u16 = u32::try_from(src2[..err_byte].encode_utf16().count()).expect("u16");
    let hover2: Value = serde_json::from_str(&session.hover(err_u16 + 2)).expect("JSON");
    assert!(
        hover2["text"]
            .as_str()
            .is_some_and(|t| t.contains("`scope inner`") && t.contains("body fails")),
        "{hover2}"
    );
}

#[test]
fn playground_handles_orelse_hover_completion_and_emit_with_utf16() {
    let source = "module Main exposing (main)\n\nimport Host\nimport Platform\n\npick : Option String -> String\nlet pick x =\n  let _ = \"Привет 🚀\"\n  x orelse \"мир\"\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (pick None)\n";
    let mut session = Session::new();
    let diagnostics: Value = serde_json::from_str(&session.update(source)).expect("JSON");
    assert_eq!(diagnostics, serde_json::json!([]));
    let orelse_byte = source.find("orelse").expect("orelse");
    let orelse_utf16 = u32::try_from(source[..orelse_byte].encode_utf16().count()).expect("utf16");
    let hover: Value = serde_json::from_str(&session.hover(orelse_utf16 + 1)).expect("JSON");
    assert_eq!(hover["from"], serde_json::json!(orelse_utf16));
    assert_eq!(hover["to"], serde_json::json!(orelse_utf16 + 6));
    assert!(
        hover["text"]
            .as_str()
            .is_some_and(|text| text.contains("option orelse fallback : String")),
        "{hover}"
    );
    let built: Value = serde_json::from_str(&session.emit("debug")).expect("JSON");
    assert!(built["js"].as_str().is_some(), "{built}");

    let partial = "module Main exposing (pick)\n\nfallback_name : String\nlet fallback_name = \"ok\"\n\npick : Option String -> String\nlet pick x = x orelse \n";
    let _ = session.update(partial);
    let cursor =
        u32::try_from(partial.trim_end_matches('\n').encode_utf16().count()).expect("cursor");
    let items: Value = serde_json::from_str(&session.complete(cursor, false)).expect("JSON");
    assert!(
        items
            .as_array()
            .is_some_and(|arr| arr.iter().any(|it| it["label"] == "fallback_name")),
        "{items}"
    );
}

#[test]
fn playground_types_hovers_and_emits_a_numbered_section() {
    let source = "module Main exposing (main)\n\nimport Host\nimport Platform\nlater : Int -> Int -> Int\nlet later = (_2 - _1)\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (later 3 10))\n";
    let mut session = Session::new();
    let diagnostics: Value = serde_json::from_str(&session.update(source)).expect("JSON");
    assert_eq!(diagnostics, serde_json::json!([]));
    let at = u32::try_from(source.find("_2").expect("a placeholder")).expect("offset");
    let hover: Value = serde_json::from_str(&session.hover(at)).expect("JSON");
    assert!(
        hover["text"]
            .as_str()
            .is_some_and(|text| text.contains("_2 : Int")),
        "{hover}"
    );
    let built: Value = serde_json::from_str(&session.emit("debug")).expect("JSON");
    // the section is an ordinary curried function, no wrapper of its own
    let js = built["js"].as_str().expect("JavaScript");
    assert!(js.contains("later(3)(10)"), "{js}");
}

/// The playground's format writes the canonical function forms the
/// session's analysis verifies, then the layout, as `flick fmt` does.
#[test]
fn playground_format_writes_canonical_function_forms() {
    let mut session = Session::new();
    let source = "module Demo exposing (run)\n\nbump : List Int -> List Int\nlet bump xs = List.map (fun x ->   x + 1) xs\n\nrun : List Int -> List Int\nlet run xs = bump xs\n";
    let reply: Value = serde_json::from_str(&session.format(source)).expect("json");
    // the section first, then the private declaration that now only forwards
    assert_eq!(
        reply["text"],
        source.replace(
            "let bump xs = List.map (fun x ->   x + 1) xs",
            "let bump = List.map (+ 1) _"
        ),
        "{reply}"
    );
    let laid_out: Value = serde_json::from_str(&super::format::format(source)).expect("json");
    assert_eq!(
        laid_out["text"],
        source.replace("(fun x ->   x + 1)", "(fun x -> x + 1)")
    );
}

#[test]
fn playground_checks_inline_hints_as_the_cli_does() {
    let mut session = Session::new();
    let ok = "module Main exposing (square)\n\n@inline always\nsquare : Int -> Int\nlet square x = x * x\n";
    let diags: Value = serde_json::from_str(&session.update(ok)).expect("JSON");
    assert_eq!(diags, serde_json::json!([]));
    let bad = "module Main exposing (twice, square, limit)\n\n@inline sometimes\ntwice : Int -> Int\nlet twice x = x + x\n\n@inline\nsquare : Int -> Int\n@inline never\nlet square x = x * x\n\n@inline\nlimit : Int\nlet limit = 10\n";
    let diags: Value = serde_json::from_str(&session.update(bad)).expect("JSON");
    let codes: Vec<&str> = diags
        .as_array()
        .expect("diagnostics")
        .iter()
        .filter_map(|d| d["code"].as_str())
        .collect();
    assert_eq!(codes, ["FLICK-S032", "FLICK-T112", "FLICK-T113"], "{diags}");
}

#[test]
fn playground_rebuilds_release_js_after_inline_hint_and_body_edits() {
    let render = |hint: &str, delta: i32| {
        let attr = if hint.is_empty() {
            String::new()
        } else {
            format!("{hint}\n")
        };
        format!(
            "module Main exposing (other, known)\n\n\
             {attr}inc : Int -> Int\n\
             let inc = (+ {delta})\n\n\
             other : Int -> Int\n\
             let other x = inc x\n\n\
             known : Int\n\
             let known = inc 41\n"
        )
    };
    let mut warm = Session::new();
    let steps = [
        ("", 1, true, "42"),
        ("@inline always", 1, true, "42"),
        ("@inline never", 1, false, "42"),
        ("", 1, true, "42"),
        ("@inline", 2, true, "43"),
        ("@inline never", 2, false, "43"),
    ];
    for (idx, (hint, delta, expect_inlined, expect_known)) in steps.into_iter().enumerate() {
        let src = render(hint, delta);
        let diags: Value = serde_json::from_str(&warm.update(&src)).expect("JSON");
        assert_eq!(diags, serde_json::json!([]), "step {idx}: {diags}");
        let warm_out: Value = serde_json::from_str(&warm.emit("release")).expect("warm emit");
        let mut cold = Session::new();
        cold.update(&src);
        let cold_out: Value = serde_json::from_str(&cold.emit("release")).expect("cold emit");
        assert_eq!(warm_out, cold_out, "step {idx}: warm playground vs cold");
        let js = warm_out["js"].as_str().expect("js output");
        assert_eq!(!js.contains("inc(x)"), expect_inlined, "step {idx}:\n{js}");
        assert!(
            js.contains(&format!("export const known = {expect_known};")),
            "step {idx}:\n{js}"
        );
    }
}

#[test]
fn playground_rebuilds_after_optimize_mode_edits() {
    let mut session = Session::new();
    for mode in ["speed", "size", "none", "speed"] {
        let source = format!(
            "module Main exposing (result)\n\n@inline\nmix : Int -> Int\nlet mix x = x * 3 + x * 5 + x * 7\n\n@optimize({mode})\nresult : Int -> Int\nlet result x = mix x + 1\n"
        );
        let diags: Value = serde_json::from_str(&session.update(&source)).expect("JSON");
        assert_eq!(diags, serde_json::json!([]));
        for profile in ["debug", "release"] {
            let out: Value = serde_json::from_str(&session.emit(profile)).expect("emit");
            let js = out["js"].as_str().expect("js output");
            assert_eq!(
                js.contains("mix(x)"),
                profile == "debug" || mode != "speed",
                "{mode} {profile}: {js}"
            );
        }
    }
}
