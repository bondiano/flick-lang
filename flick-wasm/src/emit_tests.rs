//! A persistent compiler-worker session must agree with a fresh cold run,
//! including across invalid revisions and profile changes.

use std::sync::{Arc, Weak};

use serde_json::Value;

use crate::{Session, path};

const SOURCE: &str = "module Main exposing (answer, main)\n\nimport Host\nimport Platform\n// привет 😀\nanswer : String\nlet answer = \"first\"\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line answer\n";

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("JSON")
}

#[test]
fn suite_entry_is_available_without_main_and_disappears_after_edit() {
    let mut session = Session::new();
    let suite = "module Main\n\nimport Test exposing (expect, to)\n\nsuite \"math\" {\n  test \"sum\" { expect (1 + 1) |> to.equal 2 }\n}\n";
    assert!(
        !session.update(suite).contains("\"error\""),
        "the suite fixture checks"
    );
    for profile in ["debug", "release"] {
        let emitted = json(&session.emit(profile));
        assert_eq!(
            emitted["tests"],
            serde_json::json!({"module": "Main", "entry": "Main.js"})
        );
        assert!(emitted["entry"].is_null());
        assert!(
            emitted["files"]["Main.js"]
                .as_str()
                .expect("module")
                .contains("export const tests")
        );
    }
    session.update(SOURCE);
    assert!(json(&session.emit("debug"))["tests"].is_null());
    session.update("module Main\nlet broken = missing\n");
    assert!(json(&session.emit("debug"))["tests"].is_null());
}

#[test]
fn emission_matches_cold_after_edits_errors_and_fixes() {
    let edited = SOURCE.replace("first", "second 😀");
    let invalid = edited.replace("\"second 😀\"", "42");
    let fixed = SOURCE.replace("first", "fixed 🎉");
    let mut session = Session::new();
    for source in [SOURCE, &edited, &invalid, &fixed] {
        session.update(source);
        let mut cold = Session::new();
        let checked = json(&cold.update(source));
        for profile in ["debug", "release"] {
            let actual = json(&session.emit(profile));
            assert_eq!(actual, json(&cold.emit(profile)), "{profile}: {source}");
            assert_eq!(
                json(&session.emit_declarations(profile)),
                json(&cold.emit_declarations(profile)),
                "declarations, {profile}: {source}"
            );
            assert_eq!(actual["diagnostics"], checked);
            if source == invalid {
                for field in ["js", "dts", "files", "entry"] {
                    assert!(actual[field].is_null(), "no stale {field}: {actual}");
                }
                let event = actual["diagnostics"]
                    .as_array()
                    .expect("diagnostics")
                    .iter()
                    .find(|event| event["severity"] == "error")
                    .expect("the invalid revision has an error");
                let start = source.find("42").expect("bad value");
                let start = source[..start].encode_utf16().count();
                assert_eq!(event["from"], start);
                assert_eq!(event["to"], start + 2);
            } else {
                assert!(actual["js"].is_string());
                assert_eq!(actual["entry"], "flick-main.js");
            }
        }
        // An unchanged update/query after Run belongs to the just-built
        // revision, including its non-BMP prefix and fixed diagnostics.
        assert_eq!(json(&session.update(source)), checked);
        let at = source.rfind("answer").expect("use");
        let at = u32::try_from(source[..at].encode_utf16().count()).expect("offset");
        assert_eq!(json(&session.hover(at)), json(&cold.hover(at)));
        assert_eq!(
            json(&session.complete(at, false)),
            json(&cold.complete(at, false))
        );
    }
}

#[test]
fn emission_drops_removed_exports_and_runners() {
    let library = "module Renamed exposing (answer)\nanswer : Int\nlet answer = 7\n";
    let mut session = Session::new();
    session.update(SOURCE);
    assert!(json(&session.emit("debug"))["files"]["Main.js"].is_string());
    session.update(library);
    let mut cold = Session::new();
    cold.update(library);
    for profile in ["debug", "release"] {
        let actual = json(&session.emit(profile));
        assert_eq!(actual, json(&cold.emit(profile)));
        assert!(actual["entry"].is_null());
        assert!(actual["files"]["Main.js"].is_null());
        assert!(actual["files"]["Renamed.js"].is_string());
    }
}

#[test]
fn empty_source_never_reuses_an_earlier_program() {
    let mut session = Session::new();
    for source in ["", SOURCE, "", "module Main exposing (\n", "", SOURCE] {
        session.update(source);
        let mut cold = Session::new();
        cold.update(source);
        for profile in ["debug", "release"] {
            assert_eq!(json(&session.emit(profile)), json(&cold.emit(profile)));
        }
    }
}

#[test]
fn a_changed_check_releases_the_previous_emitted_revision() {
    let mut session = Session::new();
    session.update(SOURCE);
    assert!(json(&session.emit("debug"))["js"].is_string());
    let old = {
        let emitted = session.emitted.borrow();
        Arc::downgrade(
            &emitted
                .as_ref()
                .expect("emitted")
                .analysis
                .module("Main")
                .expect("Main")
                .typing,
        )
    };
    let invalid = SOURCE.replace("\"first\"", "42");
    assert!(
        json(&session.update(&invalid))
            .as_array()
            .expect("diagnostics")
            .iter()
            .any(|d| d["severity"] == "error")
    );
    assert!(
        old.upgrade().is_none(),
        "a changed check releases the old emitted analysis before another Run"
    );
    assert!(session.emitted.borrow().is_none());
}

#[test]
fn checks_remain_lazy_and_profiles_share_the_emitted_revision() {
    let mut session = Session::new();
    session.update(SOURCE);
    assert!(session.emitted.borrow().is_none());
    assert!(session.analysis.compilation.modules.is_empty());

    assert!(json(&session.emit("debug"))["js"].is_string());
    let typing = {
        let emitted = session.emitted.borrow();
        let analysis = &emitted.as_ref().expect("emitted").analysis;
        assert!(
            analysis
                .compilation
                .modules
                .iter()
                .any(|m| m.path == path())
        );
        Arc::downgrade(&analysis.module("Main").expect("Main").typing)
    };
    for profile in ["debug", "release", "debug"] {
        // Queries for the same revision must not invalidate its emitted IR.
        session.update(SOURCE);
        assert!(json(&session.emit(profile))["js"].is_string());
        let emitted = session.emitted.borrow();
        assert!(Weak::ptr_eq(
            &typing,
            &Arc::downgrade(
                &emitted
                    .as_ref()
                    .expect("emitted")
                    .analysis
                    .module("Main")
                    .expect("Main")
                    .typing
            )
        ));
    }

    session.update(&SOURCE.replace("first", "changed"));
    assert!(typing.upgrade().is_none());
    assert!(session.emitted.borrow().is_none());
    assert!(session.analysis.compilation.modules.is_empty());
}

fn assert_reachable_emit_case(
    session: &mut Session,
    name: &str,
    source: &str,
    expected_file: &str,
    excluded_file: &str,
) {
    let diags = json(&session.update(source));
    assert_eq!(diags, serde_json::json!([]), "{name}: {diags}");
    for profile in ["debug", "release"] {
        let emitted = json(&session.emit(profile));
        assert_eq!(
            emitted["diagnostics"],
            serde_json::json!([]),
            "{name}/{profile}"
        );
        assert!(emitted["declarations"].is_null(), "{name}/{profile}");
        let files = emitted["files"].as_object().expect("files");
        assert!(
            files.contains_key("Main.js"),
            "{name}/{profile}: missing Main.js"
        );
        if profile == "debug" {
            assert!(
                files.contains_key(expected_file),
                "{name}/{profile}: expected reachable `{expected_file}`, got {:?}",
                files.keys().collect::<Vec<_>>()
            );
        } else {
            let main_js = files["Main.js"].as_str().expect("Main.js source");
            for line in main_js.lines() {
                if let Some(rest) = line.split("\"./_flick/").nth(1)
                    && let Some(rel) = rest.split('"').next()
                {
                    let key = format!("_flick/{rel}");
                    assert!(
                        files.contains_key(&key),
                        "{name}/{profile}: Main.js imports `{key}` missing from {:?}",
                        files.keys().collect::<Vec<_>>()
                    );
                }
            }
        }
        assert!(
            !files.contains_key(excluded_file),
            "{name}/{profile}: unrelated `{excluded_file}` should not be emitted"
        );
        assert!(
            !files.contains_key("_flick/Fln.js") && !files.contains_key("_flick/Sql.js"),
            "{name}/{profile}: unrelated stdlib modules should not be emitted"
        );
    }
    // Edit through a type error and ensure no stale artifacts survive.
    let broken = "module Main exposing (x)\nx : Int\nlet x = \"wrong\"\n";
    let broken_diags = json(&session.update(broken));
    assert!(
        broken_diags
            .as_array()
            .expect("diags")
            .iter()
            .any(|d| d["severity"] == "error"),
        "{name}: expected type error"
    );
    let broken_emit = json(&session.emit("debug"));
    assert!(
        broken_emit["files"].is_null(),
        "{name}: stale files on error"
    );
}

#[test]
fn reachable_builtins_cover_stdlib_imports_and_update_across_edits() {
    let cases = [
        (
            "list_option",
            "module Main exposing (main, first_inc)\nimport List\nimport Option\nimport Host\nimport Platform\nfirst_inc : List Int -> Int\nlet first_inc xs = Option.with_default 0 (List.head (List.map (+ 1) xs))\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (first_inc [1, 2]))\n",
            "_flick/Option.js",
            "_flick/Json.js",
        ),
        (
            "json",
            "module Main exposing (main, ok_json)\nimport Json\nimport Host\nimport Platform\nok_json : String -> Bool\nlet ok_json text =\n  match Json.parse text with\n  | Ok _ -> true\n  | Err _ -> false\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (ok_json \"42\"))\n",
            "_flick/Json.js",
            "_flick/Ui.js",
        ),
        (
            "ui",
            "module Main exposing (greeting)\nimport Ui exposing (Ui)\ngreeting : Ui\nlet greeting = Ui.text \"hello\"\n",
            "Ui.js",
            "_flick/Json.js",
        ),
        (
            "effect",
            "module Main exposing (main)\nimport Effect\nimport Host\nimport Platform\nmain : Unit ->{Async, Host.Console} Unit\nlet main () =\n  Effect.yield_now ()\n  Platform.stdout_line \"ok\"\n",
            "_flick/Effect/Core.js",
            "_flick/Json.js",
        ),
    ];
    let mut session = Session::new();
    session.register_test_ui();
    session.select_packages(vec!["std".to_owned(), "ui".to_owned()]);
    for (name, source, expected_file, excluded_file) in cases {
        assert_reachable_emit_case(&mut session, name, source, expected_file, excluded_file);
    }
    // Re-export declarations stay available on demand without emitting all 262 builtins.
    let reexport = "module Main exposing (main, map)\nimport List exposing (map)\nimport Host\nimport Platform\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (List.length (map (+ 1) [1, 2])))\n";
    assert_eq!(json(&session.update(reexport)), serde_json::json!([]));
    let decls = json(&session.emit_declarations("debug"));
    assert_eq!(decls["declaration_entry"], "Main.d.ts");
    assert!(
        decls["dts"]
            .as_str()
            .is_some_and(|d| d.contains("export { map }")),
        "{decls}"
    );
    let decl_map = decls["declarations"].as_object().expect("declarations");
    assert!(
        decl_map.contains_key("_flick/List.d.ts"),
        "re-exported List.d.ts missing: {:?}",
        decl_map.keys().collect::<Vec<_>>()
    );
    assert!(
        !decl_map.contains_key("_flick/Fln.d.ts"),
        "unrelated Fln.d.ts should not be emitted"
    );
}

#[test]
fn a_pure_function_that_handles_its_own_failure_emits() {
    // the handler's frame is local storage, which the request must declare as the CLI does
    let source = "module Main exposing (main, total)\n\nimport Host\nimport Platform\n\ntype error Invalid = Invalid String\n\nparse : String ->{; Invalid} Int\nlet parse text =\n  match Int.parse text with\n  | Some n -> n\n  | None -> Fail.fail (Invalid text)\n\ntotal : String -> Int\nlet total text =\n  try parse text with\n  | Invalid _ -> -1\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line (show (total \"x\"))\n";
    let mut session = Session::new();
    session.update(source);
    let emitted = json(&session.emit("debug"));
    assert_eq!(
        emitted["diagnostics"],
        Value::Array(Vec::new()),
        "{emitted}"
    );
    assert!(emitted["files"]["Main.js"].is_string(), "{emitted}");
}
