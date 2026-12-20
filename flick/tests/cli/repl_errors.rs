//! CLI integration and snapshot tests for issue #1009:
//! input-mapped REPL diagnostics (`<repl:N>`), multi-phrase labels, typed holes,
//! `:fix` / `:fix!`, and `NO_COLOR` / `--color always` rendering.

use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn run_repl_with(args: &[&str], env: &[(&str, &str)], input: &str) -> Output {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
    cmd.args(args)
        .current_dir(&repo)
        .env("PATH", "")
        .env_remove("NO_COLOR")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (k, v) in env {
        cmd.env(k, v);
    }
    let mut child = cmd.spawn().expect("spawn flick repl");
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(input.as_bytes())
            .expect("write repl script");
    }
    child.wait_with_output().expect("wait flick repl")
}

/// Criteria 1 & 5: `1 + "a"` renders a snippet of the typed line under `<repl:1>`
/// with diagnostic code and arrow under `"a"` (never `Repl.P1`), and both
/// `NO_COLOR=1` and `--color always` outputs are snapshot-tested.
#[test]
fn repl_error_renders_typed_snippet_with_color_and_no_color_snapshots() {
    let script = "1 + \"a\"\n:quit\n";

    let plain = run_repl_with(&["repl"], &[("NO_COLOR", "1")], script);
    assert_eq!(plain.status.code(), Some(1), "stderr={}", stderr(&plain));
    let plain_err = stderr(&plain);
    assert!(
        !plain_err.contains('\x1b'),
        "NO_COLOR=1 output must have zero ANSI escapes:\n{plain_err:?}"
    );
    assert!(plain_err.contains("<repl:1>"), "{plain_err}");
    assert!(plain_err.contains("FLICK-T003"), "{plain_err}");
    assert!(plain_err.contains("1 + \"a\""), "{plain_err}");
    assert!(
        !plain_err.contains("Repl.P1") && !plain_err.contains("Repl/P1"),
        "generated module leaked:\n{plain_err}"
    );
    insta::assert_snapshot!("repl_error_no_color", plain_err);

    let colored = run_repl_with(&["--color", "always", "repl"], &[], script);
    assert_eq!(
        colored.status.code(),
        Some(1),
        "stderr={}",
        stderr(&colored)
    );
    let colored_err = stderr(&colored);
    assert!(
        colored_err.contains('\x1b'),
        "`--color always` must emit ANSI escapes:\n{colored_err:?}"
    );
    assert!(colored_err.contains("<repl:1>"), "{colored_err}");
    assert!(colored_err.contains("FLICK-T003"), "{colored_err}");
    insta::assert_snapshot!("repl_error_colored", colored_err);
}

/// Criterion 2: Calling a function defined in phrase 3 with the wrong argument
/// type in phrase 4 shows BOTH `<repl:4>` and `<repl:3>`.
#[test]
fn repl_multi_phrase_error_shows_call_and_earlier_definition_label() {
    let script = "\
let a = 1
let b = 2
let f = (+ 1)
f \"hello\"
:quit
";
    let out = run_repl_with(&["repl"], &[("NO_COLOR", "1")], script);
    assert_eq!(out.status.code(), Some(1), "stderr={}", stderr(&out));
    let err = stderr(&out);
    assert!(err.contains("<repl:4>"), "missing <repl:4>:\n{err}");
    assert!(err.contains("<repl:3>"), "missing <repl:3>:\n{err}");
    assert!(err.contains("f \"hello\""), "missing call:\n{err}");
    assert!(err.contains("let f = (+ 1)"), "missing def:\n{err}");
    assert!(
        !err.contains("Repl.P3") && !err.contains("Repl/P3") && !err.contains("Repl/P4"),
        "generated module leaked:\n{err}"
    );
    insta::assert_snapshot!("repl_multi_phrase_error", err);
}

/// Criterion 3: `List.map _ [1, 2]` reports `found hole : Int -> <var>`, lists
/// fitting functions from the session ranked locals > session > open imports,
/// and NEVER evaluates the phrase.
#[test]
fn repl_typed_hole_reports_type_fits_and_never_evaluates() {
    let script = "\
let double = (* 2)
let greet = (\"hi \" ++)
List.map _ [1, 2]
fun (local_inc : Int -> Int) -> List.map _ [1, 2]
:quit
";
    let out = run_repl_with(&["repl", "--keep-going"], &[("NO_COLOR", "1")], script);
    assert_eq!(out.status.code(), Some(1), "stderr={}", stderr(&out));
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        out_text.trim().is_empty(),
        "phrases containing holes must never evaluate or print a value:\nstdout={out_text}"
    );
    assert!(
        err_text.contains("FLICK-T024") && err_text.contains("found hole : Int -> "),
        "expected hole diagnostic with `Int -> <var>`:\n{err_text}"
    );
    assert!(
        err_text.contains("double : Int -> Int"),
        "expected session fit `double`:\n{err_text}"
    );
    assert!(
        !err_text.contains("greet :"),
        "non-fitting `greet` must not appear:\n{err_text}"
    );
    let local_idx = err_text
        .find("local_inc : Int -> Int")
        .unwrap_or_else(|| panic!("expected local fit `local_inc`:\n{err_text}"));
    let double_after_local = err_text[local_idx..]
        .find("double : Int -> Int")
        .unwrap_or_else(|| panic!("expected session fit `double` after `local_inc`:\n{err_text}"));
    assert!(double_after_local > 0);
}

/// Criterion 4: `:fix` shows a readable diff and resubmits on `y` (cancels on
/// `n`), `:fix!` applies safe fixes immediately, and unsafe-only fixes are
/// listed clearly without ever being auto-applied.
#[test]
fn repl_fix_and_fix_bang_apply_safe_fixes_and_refuse_unsafe() {
    // The braces are ambiguous only with a `let mut a` in scope.
    let bad = "if true then { let mut a = 0; ignore a; if true then { a = 1 } else ({ a = 2 }) } else ({ a = 3 })";
    let fixed = "if true then { let mut a = 0; ignore a; if true then ({ a = 1 }) else ({ a = 2 }) } else ({ a = 3 })";
    let other = bad.replacen("if true then { a", "if false then { a", 1);
    let script = format!(
        "{bad}\n:fix\nn\n:fix\ny\n{other}\n:fix!\nlet total = 10\ntotl + 1\n:fix\n:fix!\n:quit\n"
    );
    let out = run_repl_with(&["repl", "--keep-going"], &[("NO_COLOR", "1")], &script);
    assert_eq!(out.status.code(), Some(1), "stderr={}", stderr(&out));
    let out_text = stdout(&out);
    let err_text = stderr(&out);

    // Diff shown for `:fix` and `:fix!`.
    assert!(
        out_text.contains(&format!("- {bad}")) && out_text.contains(&format!("+ {fixed}")),
        "expected readable diff for `:fix`:\n{out_text}"
    );
    // Cancelling `:fix` with `n` prints cancellation notice.
    assert!(
        err_text.contains("fix cancelled"),
        "expected `fix cancelled` on `n`:\n{err_text}"
    );
    // Confirming `:fix` with `y` resubmitted and succeeded.
    assert!(
        out_text.contains("{ a = 1 } : { a : Int }"),
        "expected confirmed `:fix` to evaluate `{{ a = 1 }}`:\n{out_text}"
    );
    // `:fix!` resubmitted immediately and succeeded.
    assert!(
        out_text.contains("{ a = 2 } : { a : Int }"),
        "expected `:fix!` to evaluate `{{ a = 2 }}`:\n{out_text}"
    );
    // Unsafe-only fix (`totl` -> `total`) is listed and NEVER auto-applied.
    assert_eq!(
        err_text.matches("no safe fixes available").count(),
        2,
        "expected both `:fix` and `:fix!` to refuse unsafe-only fix:\n{err_text}"
    );
    assert!(
        err_text.contains("unsafe fixes (not applied):")
            && err_text.contains("did you mean `total`?"),
        "expected unsafe fix listed clearly:\n{err_text}"
    );
    assert!(
        !out_text.contains("11 : Int"),
        "unsafe fix must NEVER be auto-applied or evaluated:\n{out_text}"
    );
}

#[test]
fn repl_diagnostics_json_emits_ndjson_diagnostics_for_type_and_runtime_errors() {
    let out = run_repl_with(
        &["--diagnostics", "json", "repl", "--eval", r#"1 + "a""#],
        &[("NO_COLOR", "1")],
        "",
    );
    assert_eq!(out.status.code(), Some(1), "stderr={}", stderr(&out));
    let err = stderr(&out);
    let lines: Vec<&str> = err.lines().filter(|l| !l.trim().is_empty()).collect();
    assert!(!lines.is_empty(), "expected NDJSON diagnostic on stderr");
    let first: serde_json::Value =
        serde_json::from_str(lines[0]).unwrap_or_else(|e| panic!("invalid JSON: {e}\n{err}"));
    assert_eq!(first["schema-version"], 1);
    assert_eq!(first["type"], "diagnostic");
    assert_eq!(first["code"], "FLICK-T003");
    assert_eq!(first["severity"], "error");
    assert_eq!(first["path"], "<repl:1>");
    assert_eq!(first["range"]["start"], 4);
    assert_eq!(first["range"]["end"], 7);
    assert!(
        first["message"].as_str().is_some_and(|m| !m.is_empty()),
        "expected non-empty message: {first}"
    );

    // Command errors also emit valid NDJSON diagnostics.
    let cmd_out = run_repl_with(
        &["--diagnostics", "json", "repl", "--eval", ":bogus"],
        &[("NO_COLOR", "1")],
        "",
    );
    assert_eq!(cmd_out.status.code(), Some(1));
    let cmd_err = stderr(&cmd_out);
    let cmd_json: serde_json::Value = serde_json::from_str(cmd_err.trim())
        .unwrap_or_else(|e| panic!("invalid JSON for command error: {e}\n{cmd_err}"));
    assert_eq!(cmd_json["schema-version"], 1);
    assert_eq!(cmd_json["type"], "diagnostic");
    assert_eq!(cmd_json["severity"], "error");
    assert!(
        cmd_json["message"]
            .as_str()
            .is_some_and(|m| m.contains("unknown command")),
        "{cmd_json}"
    );

    // Unhandled effect runtime errors also emit valid NDJSON diagnostics.
    let eff_out = run_repl_with(
        &[
            "--diagnostics",
            "json",
            "repl",
            "--eval",
            "effect Ask = ask : Unit ->{} Int",
            "--eval",
            "Ask.ask ()",
        ],
        &[("NO_COLOR", "1")],
        "",
    );
    assert_eq!(eff_out.status.code(), Some(1));
    let eff_err = stderr(&eff_out);
    let eff_json: serde_json::Value = serde_json::from_str(eff_err.trim())
        .unwrap_or_else(|e| panic!("invalid JSON for unhandled effect: {e}\n{eff_err}"));
    assert_eq!(eff_json["schema-version"], 1);
    assert_eq!(eff_json["type"], "diagnostic");
    assert_eq!(eff_json["severity"], "error");
    assert!(
        eff_json["message"]
            .as_str()
            .is_some_and(|m| m.contains("unhandled effect")),
        "{eff_json}"
    );
}
