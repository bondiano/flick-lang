use std::cmp::Reverse;

use super::*;

const IMPLICIT_MUT_OK: &str = "\
module App.Main exposing (main)

import Host
import Platform

type alias Counter = { mut value : Int }
type error Full = Full Int

counter : Int ->{mut s} Local s Counter
let counter value = { value }

increment : Local s Counter ->{mut s} Unit
let increment c = c.value = c.value + 1

bump : Local s Counter ->{mut s; Full} Unit
let bump c = if c.value >= 3 then Fail.fail (Full c.value) else c.value = c.value + 1

answer : Unit -> Int
let answer () =
  let c = counter 41
  increment c
  c.value

local_total : Int -> Int
let local_total n =
  let fresh () =
    let c = counter n
    increment c
    c.value
  fresh () + fresh ()

capped : Int -> Int
let capped start =
  let c = counter start
  try bump c with
  | Full n -> c.value = n * 10
  c.value

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (answer ()))
  Platform.stdout_line (show (local_total 1))
  Platform.stdout_line (show (capped 0))
  Platform.stdout_line (show (capped 3))
";

const IMPLICIT_MUT_DECLINED: &str = "\
module App.Declined exposing (..)

import Ref

type alias Counter = { mut value : Int }

counter : Int ->{mut s} Local s Counter
let counter value = { value }

make_reader : Unit -> (Unit -> Int)
let make_reader () =
  let c = counter 0
  fun () -> c.value

peek : Ref Int -> Int
let peek r =
  let c = counter 0
  c.value = Ref.get r
  c.value

empty_braces : Unit ->{} Int
let empty_braces () =
  let c = counter 1
  c.value
";

fn apply_all_edits(text: &str, action: &Value, file: &Path) -> String {
    let edits = action["edit"]["changes"][uri(file)]
        .as_array()
        .expect("change edits");
    let mut ranges: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|edit| {
            (
                byte_offset(text, &edit["range"]["start"]),
                byte_offset(text, &edit["range"]["end"]),
                edit["newText"].as_str().expect("newText"),
            )
        })
        .collect();
    ranges.sort_by_key(|a| Reverse((a.0, a.1)));
    let mut out = text.to_owned();
    for (start, end, replacement) in ranges {
        out.replace_range(start..end, replacement);
    }
    out
}

#[test]
fn e001_mut_block_safe_fix_applies_via_lsp_and_cli() {
    check_fixed_program("lsp_e001_mut_fix", "vm");
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn e001_mut_block_safe_fix_runs_on_js() {
    check_fixed_program("lsp_e001_mut_fix_js", "js");
}

fn check_fixed_program(name: &str, target: &str) {
    let dir = project(
        name,
        &[("flick.toml", LIB), ("src/App/Main.fl", IMPLICIT_MUT_OK)],
    );
    let file = dir.join("src/App/Main.fl");
    let document = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    lsp.notify(
        "textDocument/didOpen",
        &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": IMPLICIT_MUT_OK } }),
    );
    let diagnostics = lsp.diagnostics(&uri(&file));
    let answer_diag = diagnostics
        .iter()
        .find(|d| d["code"] == "FLICK-E001")
        .unwrap_or_else(|| panic!("expected FLICK-E001: {diagnostics:?}"));
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": document, "range": answer_diag["range"], "context": { "diagnostics": [answer_diag] } }),
    );
    let quick = actions["result"]
        .as_array()
        .expect("actions")
        .iter()
        .find(|a| a["title"] == "wrap the body of `answer` in a `mut` block")
        .unwrap_or_else(|| panic!("expected safe mut-block quickfix: {actions:?}"));
    assert_eq!(quick["kind"], "quickfix");
    assert_eq!(quick["isPreferred"], true);
    let lsp_fixed_answer = apply_all_edits(IMPLICIT_MUT_OK, quick, &file);
    assert!(
        lsp_fixed_answer
            .contains("let answer () = mut {\n  let c = counter 41\n  increment c\n  c.value\n}"),
        "{lsp_fixed_answer}"
    );

    // `flick check --fix` rewrites all three accepted functions cleanly.
    let fixed = flick_in(&dir, &["check", "--fix"]);
    assert!(fixed.status.success(), "{fixed:?}");
    let on_disk = fs::read_to_string(&file).expect("read");
    assert!(
        on_disk.contains("let answer () = mut {\n  let c = counter 41"),
        "{on_disk}"
    );
    assert!(
        on_disk.contains("let local_total n = mut {\n  let fresh () ="),
        "{on_disk}"
    );
    assert!(
        on_disk.contains("let capped start = mut {\n  let c = counter start"),
        "{on_disk}"
    );
    let recheck = flick_in(&dir, &["check"]);
    assert!(recheck.status.success(), "{recheck:?}");
    let run = flick_in(
        &dir,
        &[
            "run",
            "--offline",
            "--target",
            target,
            "--entry",
            "App.Main",
        ],
    );
    assert!(run.status.success(), "{run:?}");
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        "42\n4\n1\n30\n",
        "fixed program must print the same output as explicit mut blocks"
    );
}

#[test]
fn e001_mut_block_safe_fix_declines_unsound_and_empty_brace_cases() {
    let dir = project(
        "lsp_e001_mut_declined",
        &[
            ("flick.toml", LIB),
            ("src/App/Declined.fl", IMPLICIT_MUT_DECLINED),
        ],
    );
    let file = dir.join("src/App/Declined.fl");
    let document = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    lsp.notify(
        "textDocument/didOpen",
        &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": IMPLICIT_MUT_DECLINED } }),
    );
    let diagnostics = lsp.diagnostics(&uri(&file));
    assert!(!diagnostics.is_empty(), "expected E001 diagnostics");
    for diag in &diagnostics {
        let actions = lsp.request(
            "textDocument/codeAction",
            &json!({ "textDocument": document, "range": diag["range"], "context": { "diagnostics": [diag] } }),
        );
        let has_mut_wrap = actions["result"].as_array().into_iter().flatten().any(|a| {
            a["title"]
                .as_str()
                .is_some_and(|t| t.contains("`mut` block"))
        });
        assert!(
            !has_mut_wrap,
            "unexpected mut-block quickfix for declined diagnostic {diag:?}: {actions:?}"
        );
    }

    let fixed = flick_in(&dir, &["check", "--fix"]);
    assert!(!fixed.status.success(), "declined cases must keep failing");
    let on_disk = fs::read_to_string(&file).expect("read");
    assert!(
        !on_disk.contains("mut {"),
        "declined cases must never wrap a body in `mut {{ ... }}`:\n{on_disk}"
    );
}
