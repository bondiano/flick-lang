//! CLI integration tests for `:time`, `:alloc`, and `:profile` (`#1020`).

use std::path::Path;
use std::process::Command;
use std::{env, fs, process};

use super::{stderr, stdout};

#[test]
fn repl_time_alloc_and_profile_commands_work_end_to_end_on_vm() {
    let folded_path = env::temp_dir().join(format!("flick-repl-profile-{}.folded", process::id()));
    let _ = fs::remove_file(&folded_path);
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--eval",
            "fib : Int -> Int\nlet rec fib n =\n  if n <= 1 then n else fib (n - 1) + fib (n - 2)",
            "--eval",
            ":time fib 12",
            "--eval",
            ":time --runs 5 fib 12",
            "--eval",
            ":alloc --check-leaks List.map (fun x -> x + 1) (List.range 0 100)",
            "--eval",
            &format!(
                ":profile --interval 16 --folded {} fib 14",
                folded_path.display()
            ),
        ])
        .current_dir(&repo)
        .env("PATH", "")
        .output()
        .expect("run flick repl");

    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        out.status.success(),
        "expected exit 0\nstdout:\n{out_text}\nstderr:\n{err_text}"
    );
    assert!(
        out_text.contains("wall:")
            && out_text.contains("dispatches:")
            && out_text.contains("frames:")
            && out_text.contains("native regions: 0"),
        "expected VM :time counts:\n{out_text}"
    );
    assert!(
        out_text.contains("runs: 5 | median:") && out_text.contains("IQR:"),
        "expected :time --runs 5 median & IQR:\n{out_text}"
    );
    assert!(
        out_text.contains("allocations:")
            && out_text.contains("frees:")
            && out_text.contains("reuse (FBIP):")
            && out_text.contains("RC inc:")
            && out_text.contains("RC dec:")
            && out_text.contains("peak live:")
            && out_text.contains("leaks: 0 (ok)"),
        "expected exact :alloc summary with leak check:\n{out_text}"
    );
    assert!(
        out_text.contains("self%")
            && out_text.contains("total%")
            && out_text.contains("Repl.P1.fib (<repl:1>:"),
        "expected source-mapped :profile table naming Repl.P1.fib:\n{out_text}"
    );
    let folded = fs::read_to_string(&folded_path).expect("read folded output");
    let _ = fs::remove_file(&folded_path);
    assert!(
        folded.lines().any(|l| l.contains("Repl.P1.fib (<repl:1>:")),
        "expected non-empty folded stack file:\n{folded}"
    );
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn repl_time_runs_10_on_js_reports_median_iqr_and_alloc_profile_report_not_available() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--keep-going",
            "--eval",
            ":backend js",
            "--eval",
            ":time --runs 10 1 + 2",
            "--eval",
            ":alloc 1 + 2",
            "--eval",
            ":profile 1 + 2",
        ])
        .current_dir(&repo)
        .output()
        .expect("run flick repl on js");

    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        out_text.contains("runs: 10 | median:")
            && out_text.contains("IQR:")
            && out_text.contains("(backend: js)"),
        "expected :time --runs 10 median & IQR on js:\nstdout:\n{out_text}\nstderr:\n{err_text}"
    );
    assert_eq!(
        err_text.matches("not available on js").count(),
        2,
        "expected `not available on js` for both :alloc and :profile:\nstderr:\n{err_text}"
    );
}
