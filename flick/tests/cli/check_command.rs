use crate::common;

use std::fs;
use std::path::Path;

use common::flick;

#[test]
fn check_exit_codes_and_json_stream() {
    let ok = flick(&["check", "tests/check/pass/bootstrap/hello.fl"]);
    assert_eq!(ok.status.code(), Some(0));
    assert!(ok.stderr.is_empty() && ok.stdout.is_empty());

    let out = flick(&[
        "check",
        "--diagnostics",
        "json",
        "tests/check/fail/syntax/other_languages.fl",
        "missing.fl",
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty(), "diagnostics never go to stdout");
    let stderr = String::from_utf8(out.stderr).expect("utf-8 stderr");
    let codes: Vec<String> = stderr
        .lines()
        .map(|line| {
            let v: serde_json::Value = serde_json::from_str(line).expect("NDJSON line");
            assert_eq!(v["schema-version"], 1);
            assert_eq!(v["type"], "diagnostic");
            v["code"].as_str().expect("code").to_owned()
        })
        .collect();
    assert_eq!(
        codes,
        [
            "FLICK-S010",
            "FLICK-S010",
            "FLICK-T001",
            "FLICK-R013",
            "FLICK-S010",
            "FLICK-S010",
            "FLICK-S010",
            "FLICK-P001"
        ]
    );
}

#[test]
fn color_flag_controls_ansi() {
    let path = "tests/check/fail/syntax/recovery.fl";
    let always = flick(&["check", "--color", "always", path]).stderr;
    let never = flick(&["check", "--color", "never", path]).stderr;
    // piped stderr is not a terminal, so `auto` means no color
    let auto = flick(&["check", path]).stderr;
    assert!(always.contains(&0x1b));
    assert!(!never.contains(&0x1b));
    assert_eq!(auto, never);
}

#[test]
fn fix_removes_annotations_the_values_already_have() {
    let text = r#"module App.Kinds exposing (..)

import Ref

type Kind = A | B

let kinds : List Kind = [A, B]

let none : List Kind = []

type alias Id = String

let id : Id = "x"

type Callback = Callback (Unit -> Float)

let free : Callback^{} = Callback (fun () -> 1)

widen : forall c. Unit -> Callback^c
let widen () =
  let value : Callback^c = free
  value

make_cell : Unit ->{Alloc} Ref (Option (Callback^{}))
let make_cell () =
  let cell : Ref (Option (Callback^{})) = Ref.make None
  cell
"#;
    let dir = common::project(
        "check_fix",
        &[
            (
                "flick.toml",
                concat!(
                    "schema-version = 1\n[project]\nkind = \"lib\"\n\n",
                    crate::std_without_prelude!()
                ),
            ),
            ("src/App/Kinds.fl", text),
        ],
    );
    let out = common::flick_in(&dir, &["check", "--fix"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stderr.is_empty(), "nothing left to report: {out:?}");
    let fixed = fs::read_to_string(dir.join("src/App/Kinds.fl")).expect("source");
    assert_eq!(fixed, text.replace("kinds : List Kind =", "kinds ="));
}

#[test]
fn fix_rewrites_the_flick_blocks_of_a_markdown_page() {
    let page = r#"---
title: Kinds
---

Prose with two trailing spaces  
and `let kinds : List Kind = [A, B]` inline.

```flick
# type Kind = A | B
#
let kinds : List Kind = [A, B]
```

```flick
# firsts : Option Float -> Option Float
let firsts o =
  do {
    y <- o
    pure y
  }
# let more = 1
```

```flick ignore
let kinds : List Kind = [A, B]
```

```flick keep
# type Kind = A | B
let kinds : List Kind = [A, B]
```

```flick fail
# type Kind = A | B
let kinds : List Kind = [A, B]
let wrong : Int = "no"
```

```flick
# let shown = 1
let wrong : Int = "no"
```
"#;
    let dir = common::project("check_fix_page", &[("page.md", page)]);
    let run = || common::flick_in(&dir, &["check", "--fix", "--color", "never", "page.md"]);
    let out = run();
    let fixed = fs::read_to_string(dir.join("page.md")).expect("page");
    // only the default blocks change, and the line count with them; `keep`
    // is checked but left as written
    let expected = page
        .replace("#\nlet kinds : List Kind =", "#\nlet kinds =")
        .replace(
            "let firsts o =\n  do {\n    y <- o\n    pure y\n  }\n",
            "let firsts = identity\n",
        );
    assert_eq!(fixed, expected, "{out:?}");
    // the error left in the last block, at its line and column of the page
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8(out.stderr).expect("utf-8 stderr");
    let at = fixed.rfind("let wrong").expect("the line");
    let line = 1 + fixed[..at].matches('\n').count();
    assert!(
        stderr.contains(&format!("--> page.md:{line}:19")),
        "{stderr}"
    );
    assert_eq!(stderr.matches("error[").count(), 1, "{stderr}");
    // a second run has nothing left to fix
    let again = run();
    assert_eq!(
        fs::read_to_string(dir.join("page.md")).expect("page"),
        fixed
    );
    assert_eq!(String::from_utf8(again.stderr).expect("utf-8"), stderr);
}

#[test]
fn fix_only_applies_the_fixes_of_the_codes_given() {
    let text = "module App.Waits exposing (..)\n\n\
                sleep : Float ->{} Unit\n\
                foreign async sleep from \"./timers.mjs\" \"sleep\"\n\n\
                nap : Unit ->{} Unit\n\
                let nap () = sleep 1\n";
    let files = [
        (
            "flick.toml",
            "schema-version = 1\n[project]\nkind = \"lib\"\n",
        ),
        ("src/App/Waits.fl", text),
    ];
    let dir = common::project("check_fix_only", &files);
    let out = common::flick_in(&dir, &["check", "--fix", "--only", "F001"]);
    assert_eq!(
        out.status.code(),
        Some(1),
        "`nap` still lacks `Async`: {out:?}"
    );
    let fixed = fs::read_to_string(dir.join("src/App/Waits.fl")).expect("source");
    // the word of before goes, and the promise's row says `Async`
    let row = "sleep : Float ->{Async} Unit";
    let fixed_text = (text.replace("sleep : Float ->{} Unit", row))
        .replace("foreign async sleep", "foreign sleep");
    assert_eq!(fixed, fixed_text);

    // the fix of every code reaches the caller, one pass after the other
    let out = common::flick_in(&dir, &["check", "--fix"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let fixed = fs::read_to_string(dir.join("src/App/Waits.fl")).expect("source");
    assert!(fixed.contains("nap : Unit ->{Async} Unit"), "{fixed}");
}

#[test]
fn fix_moves_a_let_above_the_children_of_a_ui_block_where_nothing_changes() {
    let text = r#"module App.Page exposing (..)

import Ui exposing (Ui, plugin ui)

late : Float -> Ui
let late n = ui {
  heading (text "count")
  let shown = show n
  paragraph (text shown)
}

label : String
let label = "outer"

// above `text label` it would hide the top-level `label` from that line
hidden : Ui
let hidden = ui {
  text label
  let label = "inner"
  text label
}
"#;
    let files = [
        (
            "flick.toml",
            concat!(
                "schema-version = 1\n[project]\nkind = \"lib\"\n",
                crate::official_packages!()
            ),
        ),
        ("src/App/Page.fl", text),
    ];
    let dir = common::project("check_fix_siblings", &files);
    let out = common::flick_in(&dir, &["check", "--fix", "--only", "T085"]);
    assert_eq!(out.status.code(), Some(1), "one `let` stays: {out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("FLICK-T085"));
    let fixed = fs::read_to_string(dir.join("src/App/Page.fl")).expect("source");
    let moved = "  let shown = show n\n  heading (text \"count\")\n";
    let late = "  heading (text \"count\")\n  let shown = show n\n";
    assert_eq!(fixed, text.replace(late, moved));
}

#[test]
fn code_after_the_body_of_a_one_line_ui_block_is_refused_not_dropped() {
    let text = "module App.Page exposing (..)\n\nimport Ui exposing (Ui, plugin ui)\n\njunk : Ui\nlet junk = ui { text \"a\" = \"b\" }\n";
    let files = [
        (
            "flick.toml",
            concat!(
                "schema-version = 1\n[project]\nkind = \"lib\"\n",
                crate::official_packages!()
            ),
        ),
        ("src/App/Page.fl", text),
    ];
    let dir = common::project("check_one_line_ui", &files);
    let out = common::flick_in(&dir, &["check", "--color", "never"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("ui/U010"), "{stderr}");
    assert!(
        stderr.contains("expected the end of `ui` after its body"),
        "{stderr}"
    );
}

#[test]
fn fix_writes_the_children_of_a_root_fragment_as_the_lines_of_its_ui_block() {
    let text = r#"module App.Page exposing (..)

import Ui exposing (Ui, plugin ui)

under : Ui
let under = ui {
  let shown = "x"
  fragment
    heading (text shown)
    // a comment stays
    paragraph
      text "one"
      text "two"
}

inline : Ui
let inline = ui {
  fragment (text "a") (heading (text "b"))
}

one_line : Ui
let one_line = ui { fragment (text "a") (text "b") }

// one child and one list are left as they are
single : Ui
let single = ui { fragment (text "a") }

listed : List Ui -> Ui
let listed rows = ui { fragment rows }
"#;
    let files = [
        (
            "flick.toml",
            concat!(
                "schema-version = 1\n[project]\nkind = \"lib\"\n",
                crate::official_packages!()
            ),
        ),
        ("src/App/Page.fl", text),
    ];
    let dir = common::project("check_fix_fragment", &files);
    let out = common::flick_in(&dir, &["check", "--fix", "--only", "T086"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stderr.is_empty(), "nothing left to report: {out:?}");
    let fixed = fs::read_to_string(dir.join("src/App/Page.fl")).expect("source");
    let under = "  fragment\n    heading (text shown)\n    // a comment stays\n    paragraph\n      text \"one\"\n      text \"two\"\n";
    let lines = "  heading (text shown)\n  // a comment stays\n  paragraph\n    text \"one\"\n    text \"two\"\n";
    let want = (text.replace(under, lines))
        .replace(
            "  fragment (text \"a\") (heading (text \"b\"))\n",
            "  text \"a\"\n  heading (text \"b\")\n",
        )
        .replace(
            "ui { fragment (text \"a\") (text \"b\") }",
            "ui { text \"a\"; text \"b\" }",
        );
    assert_eq!(fixed, want);
}

#[test]
fn check_validates_standalone_fln_files() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check_fln");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("tmp dir");
    let good = dir.join("good.fln");
    let bad = dir.join("bad.fln");
    fs::write(
        &good,
        "// ok\nApp.Config { host = \"localhost\"; port = 8080u16; ratio = 1.5f32 }\n",
    )
    .expect("write good");
    fs::write(&bad, "{\n  a = 1\n  b = [\n}\n").expect("write bad");

    let ok = flick(&["check", good.to_str().expect("utf-8")]);
    assert_eq!(ok.status.code(), Some(0), "{ok:?}");
    assert!(ok.stderr.is_empty());

    let fail = flick(&["check", "--color", "never", bad.to_str().expect("utf-8")]);
    assert_eq!(fail.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&fail.stderr);
    assert!(
        stderr.contains("FLICK-S007") && stderr.contains("bad.fln:"),
        "{stderr}"
    );
}

#[test]
fn t051_fix_does_not_eagerly_evaluate_field_receiver_fallback() {
    let text = r#"module App.Main exposing (main)

import Host
import Platform
import Ref

fallback : Ref Int ->{State} { value : Int }
let fallback calls =
  Ref.update calls (+ 1)
  { value = 2 }

pick : Ref Int -> Option Int ->{State} Int
let pick calls opt =
  match opt with
  | Some x -> x
  | None -> (fallback calls).value

main : Unit ->{State, Host.Console} Unit
let main () =
  let calls = Ref.make 0
  let a = pick calls (Some 1)
  let after_some = Ref.get calls
  let b = pick calls None
  let after_none = Ref.get calls
  Platform.stdout_line (show a ++ "," ++ show after_some ++ "," ++ show b ++ "," ++ show after_none)
"#;
    let files = [("flick.toml", common::APP), ("src/App/Main.fl", text)];
    let dir = common::project("check_fix_t051_lazy_fallback", &files);
    let fixed_out = common::flick_in(&dir, &["check", "--fix", "--only", "T051"]);
    assert_eq!(fixed_out.status.code(), Some(0), "{fixed_out:?}");
    let after = fs::read_to_string(dir.join("src/App/Main.fl")).expect("source");
    assert_eq!(
        after, text,
        "T051 must not rewrite `(fallback calls).value` to eager `Option.with_default`"
    );

    let run = common::flick_in(&dir, &["run", "--target", "vm"]);
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "1,0,2,1\n",
        "fallback must run 0 times on Some and 1 time on None"
    );
}

#[test]
fn let_assert_is_rejected_by_default_and_rechecked_after_manifest_edits() {
    let source = "module App.Main exposing (first)\nfirst : List Int -> Int\nlet first xs =\n  let assert [x, ..._] = xs\n  x\n";
    let manifest = "schema-version = 1\n[project]\nkind = \"lib\"\n";
    let dir = common::project(
        "check_let_assert",
        &[("flick.toml", manifest), ("src/App/Main.fl", source)],
    );
    for (lint, allowed) in [
        ("", false),
        ("[lint]\nno-let-assert = false\n", true),
        ("[lint]\n", false),
    ] {
        fs::write(dir.join("flick.toml"), format!("{manifest}{lint}")).expect("manifest");
        let out = common::flick_in(&dir, &["check"]);
        assert_eq!(out.status.success(), allowed, "{out:?}");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr).contains("FLICK-T027"),
            !allowed,
            "{out:?}"
        );
    }
}

#[test]
fn t047_fix_does_not_short_circuit_partial_filter_predicate() {
    let text = r#"module App.Main exposing (main)

import Host
import Platform

only_first : Option Int -> Bool
let only_first item =
  let assert Some n = item as "missing"
  n == 1

first : List (Option Int) -> Option (Option Int)
let first items = List.head (List.filter only_first items)

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (show (first [Some 1, None]))
"#;
    let manifest = format!("{}\n[lint]\nno-let-assert = false\n", common::APP);
    let files = [("flick.toml", manifest.as_str()), ("src/App/Main.fl", text)];
    let dir = common::project("check_fix_t047_partial_pred", &files);
    let fixed_out = common::flick_in(&dir, &["check", "--fix", "--only", "T047"]);
    assert_eq!(fixed_out.status.code(), Some(0), "{fixed_out:?}");
    let stderr = String::from_utf8_lossy(&fixed_out.stderr);
    assert!(
        stderr.contains("FLICK-T047"),
        "T047 warning should still be reported: {stderr}"
    );
    let after = fs::read_to_string(dir.join("src/App/Main.fl")).expect("source");
    assert_eq!(
        after, text,
        "T047 must not auto-rewrite `List.head (List.filter only_first items)`"
    );

    let run = common::flick_in(&dir, &["run", "--target", "vm"]);
    assert!(
        !run.status.success(),
        "running `first [Some 1, None]` must still abort on `None`: {run:?}"
    );
    let run_err = String::from_utf8_lossy(&run.stderr);
    assert!(
        run_err.contains("missing"),
        "expected assertion message `missing`, got: {run_err}"
    );
}

#[test]
fn t051_fix_parenthesizes_application_scrutinee_and_rechecks_cleanly() {
    let text = "\
module Identity exposing (pick)

import Option

get_value : Int -> Option Int
let get_value n = Some (n + 1)

pick : Int -> Int
let pick n =
  match get_value n with
  | Some x -> x
  | None -> 0
";
    let want = "\
module Identity exposing (pick)

import Option

get_value : Int -> Option Int
let get_value n = Some (n + 1)

pick : Int -> Int
let pick n =
  Option.with_default 0 (get_value n)
";
    let files = [
        (
            "flick.toml",
            concat!(
                "schema-version = 1\n[project]\nkind = \"lib\"\n\n",
                crate::std_without_prelude!()
            ),
        ),
        ("src/Identity.fl", text),
    ];
    let dir = common::project("check_fix_t051_app_scrutinee", &files);
    let fixed_out = common::flick_in(&dir, &["check", "--fix", "--only", "T051"]);
    assert_eq!(fixed_out.status.code(), Some(0), "{fixed_out:?}");
    let after = fs::read_to_string(dir.join("src/Identity.fl")).expect("source");
    assert_eq!(after, want);

    let recheck = common::flick_in(&dir, &["check", "--color", "never"]);
    assert_eq!(recheck.status.code(), Some(0), "{recheck:?}");
    assert!(
        recheck.stderr.is_empty(),
        "recheck after T051 fix must emit zero diagnostics: {}",
        String::from_utf8_lossy(&recheck.stderr)
    );
}

/// The fix of `T051` writes `Option.with_default`, a function of `std`: a
/// project of the language alone, which cannot call it, keeps its `match`.
#[test]
fn t051_needs_the_option_module_of_std() {
    let text = "\
module Pick exposing (pick)

pick : Option Int -> Int
let pick o =
  match o with
  | Some x -> x
  | None -> 0
";
    let files = [
        (
            "flick.toml",
            "schema-version = 1\n[project]\nkind = \"lib\"\n",
        ),
        ("src/Pick.fl", text),
    ];
    let dir = common::project("check_t051_language_only", &files);
    let out = common::flick_in(&dir, &["check", "--color", "never"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains("T051"), "{stderr}");
}

#[test]
fn t097_fix_keeps_parentheses_around_numbered_placeholder_argument() {
    let text = "\
module App.Main exposing (count)

import List

count : List Int -> List Int -> Int
let count allowed xs = List.length (List.filter (List.contains _1 allowed) xs) + 1
";
    let want = "\
module App.Main exposing (count)

import List

count : List Int -> List Int -> Int
let count allowed xs = List.length (List.filter (List.contains _ allowed) xs) + 1
";
    let files = [
        (
            "flick.toml",
            concat!(
                "schema-version = 1\n[project]\nkind = \"lib\"\n\n",
                crate::std_without_prelude!()
            ),
        ),
        ("src/App/Main.fl", text),
    ];
    let dir = common::project("check_fix_t097_section_arg_parens", &files);
    let fixed_out = common::flick_in(&dir, &["check", "--fix"]);
    assert_eq!(fixed_out.status.code(), Some(0), "{fixed_out:?}");
    let after = fs::read_to_string(dir.join("src/App/Main.fl")).expect("source");
    assert_eq!(after, want);

    let recheck = common::flick_in(&dir, &["check", "--color", "never"]);
    assert_eq!(recheck.status.code(), Some(0), "{recheck:?}");
    assert!(
        recheck.stderr.is_empty(),
        "recheck after T097 fix must emit zero diagnostics: {}",
        String::from_utf8_lossy(&recheck.stderr)
    );
}

#[test]
fn invalid_utf8_file_reports_s001_without_panicking() {
    let dir = common::project(
        "check_invalid_utf8_s001",
        &[(
            "flick.toml",
            "schema-version = 1\n[project]\nkind = \"lib\"\n",
        )],
    );
    fs::create_dir_all(dir.join("src")).expect("src dir");
    fs::write(dir.join("src/Bad.fl"), b"\xc3").expect("write invalid UTF-8");

    let human = common::flick_in(&dir, &["check", "--color", "never"]);
    assert_eq!(human.status.code(), Some(1), "{human:?}");
    let stderr = String::from_utf8_lossy(&human.stderr);
    assert!(stderr.contains("FLICK-S001"), "{stderr}");

    let json = common::flick_in(&dir, &["check", "--diagnostics", "json"]);
    assert_eq!(json.status.code(), Some(1), "{json:?}");
    let json_err = String::from_utf8_lossy(&json.stderr);
    assert!(
        json_err.contains("\"code\":\"FLICK-S001\"")
            && json_err.contains("\"range\":{\"start\":0,\"end\":3}"),
        "{json_err}"
    );
}

mod recursion;
