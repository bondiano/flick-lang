use super::{run_repl_piped, run_repl_piped_args, stderr, stdout};

#[test]
fn repl_code_views_fold_prelude_and_all_shows_full_module() {
    let folded_out = run_repl_piped(":js List.map (fun x -> x + 1) [1, 2]\n:quit\n");
    assert!(
        folded_out.status.success(),
        "folded :js failed:\nstdout={}\nstderr={}",
        stdout(&folded_out),
        stderr(&folded_out)
    );
    let folded_text = stdout(&folded_out);
    assert!(
        !folded_text.contains('\x1b'),
        "piped :js must emit zero ANSI escapes:\n{folded_text}"
    );
    assert!(
        folded_text.contains("lines of session code"),
        "expected folded session prelude marker in :js output:\n{folded_text}"
    );
    assert!(
        !folded_text.contains("import "),
        "folded :js output should hide prelude imports:\n{folded_text}"
    );

    let full_out = run_repl_piped(":js --all List.map (fun x -> x + 1) [1, 2]\n:quit\n");
    assert!(
        full_out.status.success(),
        ":js --all failed:\nstdout={}\nstderr={}",
        stdout(&full_out),
        stderr(&full_out)
    );
    let full_text = stdout(&full_out);
    assert!(
        !full_text.contains("lines of session code"),
        "--all must not fold session code:\n{full_text}"
    );
    assert!(
        full_text.contains("import "),
        "--all must include full module imports:\n{full_text}"
    );
}

#[test]
fn repl_code_views_eval_pipe_has_zero_ansi_and_all_targets_emit() {
    let eval_out = run_repl_piped_args(&["--eval", ":js 1 + 1"], "");
    assert!(
        eval_out.status.success(),
        "--eval :js failed:\nstdout={}\nstderr={}",
        stdout(&eval_out),
        stderr(&eval_out)
    );
    let eval_text = stdout(&eval_out);
    assert!(
        !eval_text.contains('\x1b'),
        "piped --eval :js must contain zero ANSI escapes:\n{eval_text}"
    );
    assert!(
        eval_text.contains("it"),
        "expected generated binding in :js 1 + 1:\n{eval_text}"
    );

    let all_views_script = "\
:go 1 + 1
:lua 1 + 1
:ir 1 + 1
:ir --opt 1 + 1
:bc List.map (fun x -> x + 1) [1, 2]
:js --release 1 + 1
:help
:quit
";
    let all_out = run_repl_piped(all_views_script);
    assert!(
        all_out.status.success(),
        "code views script failed:\nstdout={}\nstderr={}",
        stdout(&all_out),
        stderr(&all_out)
    );
    assert!(
        stderr(&all_out).is_empty(),
        "unexpected stderr:\n{}",
        stderr(&all_out)
    );
    let text = stdout(&all_out);
    assert!(!text.contains('\x1b'));
    assert!(
        text.contains("module Repl.View"),
        "missing :ir output:\n{text}"
    );
    assert!(
        text.contains("[fused:"),
        "missing fused marker in :bc:\n{text}"
    );
    assert!(
        text.contains("[native-region:"),
        "missing native-region marker in :bc:\n{text}"
    );
    assert!(text.contains(":js "), "missing :js in :help:\n{text}");
    assert!(text.contains(":go "), "missing :go in :help:\n{text}");
    assert!(text.contains(":lua "), "missing :lua in :help:\n{text}");
    assert!(text.contains(":ir "), "missing :ir in :help:\n{text}");
    assert!(text.contains(":bc "), "missing :bc in :help:\n{text}");
}

#[test]
fn repl_lua_unsupported_phrase_reports_clean_target_diagnostic() {
    // Lazy sequence generation remains outside the Lua target's supported subset.
    let script = "\
:lua for x <- [1, 2, 3] yield x + 1
40 + 2
:quit
";
    let out = run_repl_piped_args(&["--keep-going"], script);
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        out_text.contains("42 : Int"),
        "session must stay alive after :lua target diagnostic:\nstdout={out_text}\nstderr={err_text}"
    );
    assert!(
        !err_text.is_empty(),
        "expected clean target diagnostic on stderr for unsupported Lua phrase:\nstdout={out_text}"
    );
    assert!(
        err_text.contains("FLICK-P012") && err_text.contains("generator"),
        "expected Lua target diagnostic on stderr, got:\n{err_text}"
    );
}
