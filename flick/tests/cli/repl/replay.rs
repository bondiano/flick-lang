//! CLI tests for `flick repl --replay` and transcript `:load` (`#1533`).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use super::{run_repl_piped_args, stderr, stdout};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cli/repl/replay/two_module_reload.flrepl")
}

fn write_tmp(name: &str, text: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let path = env::temp_dir().join(format!("flick-cli-replay-{}-{n}-{name}", process::id()));
    fs::write(&path, text).expect("write transcript");
    path
}

fn replay(path: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--replay"])
        .arg(path)
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join(".."))
        .env("PATH", "")
        .stdin(Stdio::null())
        .output()
        .expect("run flick repl --replay")
}

#[test]
fn two_module_fixture_replays_live_and_fresh_results_the_same_way_twice() {
    let first = replay(&fixture());
    let out = stdout(&first);
    let err = stderr(&first);
    assert!(
        first.status.success(),
        "fixture replay failed: {:?}\nstdout:\n{out}\nstderr:\n{err}",
        first.status
    );
    // Initial, live after `:reload`, and fresh after `:restart`, in order.
    let initial = out.find("(42, 42) : (Int, Int)").expect("initial result");
    let live = out.find("(42, 63) : (Int, Int)").expect("live result");
    let fresh = out.find("(63, 63) : (Int, Int)").expect("fresh result");
    assert!(initial < live && live < fresh, "{out}");
    assert!(out.contains("reloaded App.Calc (rev 2, 1 definition hot-swapped)"));
    assert!(out.ends_with("every expectation met\n"), "{out}");
    assert!(err.contains("error[FLICK-T003]"), "{err}");
    assert!(!out.contains('\x1b') && !err.contains('\x1b'));

    let second = replay(&fixture());
    assert!(second.status.success());
    assert_eq!(out, stdout(&second), "a second replay must print the same");
    assert_eq!(err, stderr(&second));
}

#[test]
fn a_missed_expectation_exits_1_naming_the_step() {
    let cases = [
        (
            "1 + 2\n-- expect value: 4",
            6,
            "expected value `4`, got `3 : Int`",
        ),
        (
            "1 + 2\n-- expect type: Float",
            6,
            "expected type `Float`, got `3 : Int`",
        ),
        (
            "1 + \"bad\"\n-- expect diagnostic: T001",
            6,
            "expected diagnostic `FLICK-T001`, but the step did not report it",
        ),
        (
            "1 + 2\n-- expect failure",
            6,
            "expected the step to fail, but it succeeded",
        ),
        ("1 + \"bad\"", 4, "the step failed;"),
    ];
    for (step, line, reason) in cases {
        let path = write_tmp(
            "missed.flrepl",
            &format!("-- flick-repl-stash v2\n-- phrase 1\nlet x = 1\n-- phrase 2\n{step}\n"),
        );
        let out = replay(&path);
        let _ = fs::remove_file(&path);
        let err = stderr(&out);
        let first_line = step.lines().next().unwrap_or_default();
        assert_eq!(out.status.code(), Some(1), "{step:?}\nstderr:\n{err}");
        assert!(
            err.contains(&format!(
                "replay failed at {}:{line}, step 2 `{first_line}`: {reason}",
                path.display()
            )),
            "{step:?}\nstderr:\n{err}"
        );
    }
}

#[test]
fn a_malformed_or_missing_transcript_exits_2() {
    let bad = write_tmp(
        "bad.flrepl",
        "-- flick-repl-stash v2\n-- phrase 1\n1\n-- expect valu: 1\n",
    );
    let out = replay(&bad);
    let _ = fs::remove_file(&bad);
    assert_eq!(out.status.code(), Some(2));
    assert!(
        stderr(&out).contains(&format!(
            "{}:4: unknown expectation `-- expect valu: 1`",
            bad.display()
        )),
        "{}",
        stderr(&out)
    );

    let plain = write_tmp("plain.fl", "module Plain exposing (x)\nlet x = 1\n");
    let out = replay(&plain);
    let _ = fs::remove_file(&plain);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr(&out).contains("is not a REPL transcript"));
}

#[test]
fn load_replays_v1_and_v2_transcripts_and_refuses_project_files() {
    let v1 = write_tmp(
        "v1.txt",
        "-- flick-repl-stash v1\n\n-- phrase 1\nlet x = 40\n\n-- failed:\n-- 1 + \"bad\"\n",
    );
    // `:load` restores a session: it does not check expectations.
    let v2 = write_tmp(
        "v2.txt",
        "-- flick-repl-stash v2\n-- phrase 1\nlet y = 2\n-- expect value: 99\n",
    );
    let script = format!(":load {}\n:load {}\nx + y\n", v1.display(), v2.display());
    let out = run_repl_piped_args(&[], &script);
    assert!(
        out.status.success(),
        "stdout:\n{}\nstderr:\n{}",
        stdout(&out),
        stderr(&out)
    );
    assert!(stdout(&out).contains("42 : Int"), "{}", stdout(&out));

    // A v1 stash also replays with `--replay` as a smoke test.
    let replayed = replay(&v1);
    assert!(replayed.status.success(), "{}", stderr(&replayed));
    let _ = fs::remove_file(&v1);
    let _ = fs::remove_file(&v2);

    let refused = run_repl_piped_args(&[], &format!(":load {}\n", fixture().display()));
    assert_eq!(refused.status.code(), Some(1));
    assert!(
        stderr(&refused).contains("sets up project files")
            && stderr(&refused).contains("flick repl --replay"),
        "{}",
        stderr(&refused)
    );
}
