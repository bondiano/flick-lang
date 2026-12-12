//! CLI integration tests for `:save`, `:stash`, `:load`, `:edit`, and `:image` (`#1022`).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use super::{run_repl_piped_args, stderr, stdout};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_tmp(name: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    env::temp_dir().join(format!("flick-cli-sio-{}-{n}-{name}", process::id()))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn run_flick(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(repo_root())
        .output()
        .expect("run flick")
}

#[test]
fn repl_save_writes_checked_module_and_runs_effects_once() {
    let data_path = unique_tmp("input.txt");
    let save_path = unique_tmp("saved_demo.fl");
    fs::write(&data_path, "saved-file-payload").expect("write input");

    let read_phrase = format!("let! text = File.read_text \"{}\"", data_path.display());
    let save_cmd = format!(":save {} SavedDemo", save_path.display());
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--eval",
            "import File",
            "--eval",
            "import Platform",
            "--eval",
            "let f = (+ 1)",
            "--eval",
            "type Tag = Tag Int",
            "--eval",
            "instance Show Tag =\n  let show t = match t with | Tag n -> \"Tag(\" ++ show n ++ \")\"",
            "--eval",
            "let f = (* 10)",
            "--eval",
            ":provide File.node",
            "--eval",
            &read_phrase,
            "--eval",
            "let! _ = Platform.stdout_line (text ++ \":\" ++ show (Tag (f 4)))",
            "--eval",
            ":t f",
            "--eval",
            &save_cmd,
        ])
        .current_dir(repo_root())
        .env("PATH", "")
        .output()
        .expect("run flick repl :save");

    assert!(
        out.status.success(),
        "repl :save failed\nstdout:\n{}\nstderr:\n{}",
        stdout(&out),
        stderr(&out)
    );
    let saved = fs::read_to_string(&save_path).expect("read saved .fl");
    assert!(
        saved.starts_with("module SavedDemo exposing (..)\n"),
        "{saved}"
    );
    assert!(
        !saved.contains("(+ 1)"),
        "shadowed f should be dropped:\n{saved}"
    );
    assert!(
        !saved.contains(":t f") && !saved.contains(":save"),
        "commands must be omitted:\n{saved}"
    );
    assert!(saved.contains("let f = (* 10)"), "{saved}");
    assert!(saved.contains("session : "), "{saved}");
    assert!(saved.contains("main : "), "{saved}");

    let check_out = run_flick(&["check", save_path.to_str().expect("utf8 path")]);
    assert!(
        check_out.status.success(),
        "saved .fl failed `flick check`\nsaved:\n{saved}\nstdout:\n{}\nstderr:\n{}",
        stdout(&check_out),
        stderr(&check_out)
    );

    let run_out = run_flick(&[
        "run",
        "--target",
        "vm",
        save_path.to_str().expect("utf8 path"),
    ]);
    assert!(
        run_out.status.success(),
        "saved .fl failed `flick run --target vm`\nsaved:\n{saved}\nstdout:\n{}\nstderr:\n{}",
        stdout(&run_out),
        stderr(&run_out)
    );
    assert_eq!(stdout(&run_out), "saved-file-payload:Tag(40)\n");

    // Also verify `:load <saved.fl>` loads declarations into a fresh session.
    let load_script = format!(":load {}\nf 5\n:quit\n", save_path.display());
    let load_out = run_repl_piped_args(&[], &load_script);
    assert!(
        load_out.status.success(),
        ":load saved.fl failed\nstdout:\n{}\nstderr:\n{}",
        stdout(&load_out),
        stderr(&load_out)
    );
    assert!(
        stdout(&load_out).contains("50 : Int"),
        "expected `f 5` -> `50 : Int` after :load saved.fl:\n{}",
        stdout(&load_out)
    );

    let _ = fs::remove_file(&data_path);
    let _ = fs::remove_file(&save_path);
}

#[test]
fn repl_stash_preserves_failed_phrases_and_load_rebuilds_identical_browse() {
    let stash_path = unique_tmp("transcript.txt");
    let script = format!(
        "\
let a = 10
1 + \"oops\"
type Color = Red | Blue
:t a
:bogus
let b = a + 32
:stash {}
:browse
:quit
",
        stash_path.display()
    );
    let orig = run_repl_piped_args(&["--keep-going"], &script);
    let orig_stdout = stdout(&orig);
    let stashed = fs::read_to_string(&stash_path).expect("read stash file");
    assert!(
        stashed.contains("-- flick-repl-stash v1")
            && stashed.contains("-- failed:\n-- 1 + \"oops\"")
            && stashed.contains("-- failed:\n-- :bogus"),
        "stash must preserve failed phrases and commands commented verbatim:\n{stashed}"
    );
    let orig_browse = extract_browse_lines(&orig_stdout);
    assert!(
        !orig_browse.is_empty(),
        "expected non-empty :browse output in original session:\n{orig_stdout}"
    );

    let reload_script = format!(":load {}\n:browse\nb\n:quit\n", stash_path.display());
    let reloaded = run_repl_piped_args(&[], &reload_script);
    assert!(
        reloaded.status.success(),
        ":load stash failed\nstdout:\n{}\nstderr:\n{}",
        stdout(&reloaded),
        stderr(&reloaded)
    );
    let reloaded_stdout = stdout(&reloaded);
    let reloaded_browse = extract_browse_lines(&reloaded_stdout);
    assert_eq!(
        orig_browse, reloaded_browse,
        ":browse after :load stash must match original session\norig:\n{orig_stdout}\nreloaded:\n{reloaded_stdout}"
    );
    assert!(
        reloaded_stdout.contains("42 : Int"),
        "expected `b` -> `42 : Int`:\n{reloaded_stdout}"
    );

    let _ = fs::remove_file(&stash_path);
}

fn extract_browse_lines(output: &str) -> Vec<String> {
    let mut lines = Vec::new();
    let mut in_browse = false;
    for line in output.lines() {
        if line == "module Repl" {
            in_browse = true;
            lines.push(line.to_owned());
            continue;
        }
        if in_browse {
            if line.ends_with(" : Int") && !line.starts_with(' ') {
                break;
            }
            lines.push(line.to_owned());
        }
    }
    while lines.last().is_some_and(String::is_empty) {
        lines.pop();
    }
    lines
}

#[test]
fn repl_image_save_and_load_restores_across_restarts_and_rejects_bad_hash() {
    let secret_path = unique_tmp("secret.txt");
    let img_path = unique_tmp("session.fvm");
    let bad_img_path = unique_tmp("bad.fvm");
    fs::write(&secret_path, "image-secret").expect("write secret");

    let save_script = format!(
        "\
import File
:provide File.node
let! secret = File.read_text \"{}\"
let greet = (\"hi \" ++)
:image save {}
:quit
",
        secret_path.display(),
        img_path.display()
    );
    let save_out = run_repl_piped_args(&[], &save_script);
    assert!(
        save_out.status.success(),
        ":image save failed\nstdout:\n{}\nstderr:\n{}",
        stdout(&save_out),
        stderr(&save_out)
    );

    // Delete the source file before starting a fresh REPL process.
    let _ = fs::remove_file(&secret_path);

    let load_script = format!(
        "\
:image load {}
greet secret
:t secret
:t greet
:quit
",
        img_path.display()
    );
    let load_out = run_repl_piped_args(&[], &load_script);
    assert!(
        load_out.status.success(),
        ":image load failed in fresh process\nstdout:\n{}\nstderr:\n{}",
        stdout(&load_out),
        stderr(&load_out)
    );
    let load_stdout = stdout(&load_out);
    assert!(
        load_stdout.contains("\"hi image-secret\" : String")
            && load_stdout.contains("String -> String"),
        "expected restored binding and :t output:\n{load_stdout}"
    );

    // Flip a byte in the compiler_hash header (offset 8..40) and verify rejection names both hashes.
    let mut bytes = fs::read(&img_path).expect("read .fvm");
    bytes[8] ^= 0xff;
    fs::write(&bad_img_path, &bytes).expect("write bad .fvm");

    let bad_script = format!(":image load {}\n:quit\n", bad_img_path.display());
    let bad_out = run_repl_piped_args(&[], &bad_script);
    assert!(
        !bad_out.status.success(),
        "corrupted image must fail to load\nstdout:\n{}\nstderr:\n{}",
        stdout(&bad_out),
        stderr(&bad_out)
    );
    let bad_err = stderr(&bad_out);
    assert!(
        bad_err.contains("compiler hash mismatch")
            && bad_err.contains("expected ")
            && bad_err.contains("found "),
        "expected mismatch naming both hashes:\n{bad_err}"
    );

    let _ = fs::remove_file(&img_path);
    let _ = fs::remove_file(&bad_img_path);
}

#[cfg(unix)]
#[test]
fn repl_edit_skips_unchanged_and_evaluates_modified_phrase() {
    use std::io::Write as _;
    use std::os::unix::fs::PermissionsExt as _;

    // 1. EDITOR=true exits 0 without modifying the file -> submits nothing.
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .arg("repl")
        .current_dir(repo_root())
        .env("VISUAL", "")
        .env("EDITOR", "true")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl with EDITOR=true");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(b"let x = 1\n:edit\nx\n:quit\n")
        .expect("write stdin");
    let unchanged = child.wait_with_output().expect("wait unchanged");
    assert!(
        unchanged.status.success(),
        "EDITOR=true failed\nstdout:\n{}\nstderr:\n{}",
        stdout(&unchanged),
        stderr(&unchanged)
    );
    assert_eq!(stdout(&unchanged).trim(), "1 : Int");

    // 2. Mock editor records initial phrase 1 and writes `let x = 99`.
    let seen_path = unique_tmp("editor_seen.txt");
    let script_path = unique_tmp("mock_editor.sh");
    fs::write(
        &script_path,
        format!(
            "#!/bin/sh\ncp \"$1\" \"{}\"\nprintf 'let x = 99\\n' > \"$1\"\n",
            seen_path.display()
        ),
    )
    .expect("write mock editor");
    let mut perms = fs::metadata(&script_path).expect("meta").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&script_path, perms).expect("chmod");

    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .arg("repl")
        .current_dir(repo_root())
        .env("VISUAL", &script_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl with mock VISUAL");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(b"let x = 1\n:edit 1\nx\n:quit\n")
        .expect("write stdin");
    let edited = child.wait_with_output().expect("wait edited");
    assert!(
        edited.status.success(),
        "mock editor failed\nstdout:\n{}\nstderr:\n{}",
        stdout(&edited),
        stderr(&edited)
    );
    assert_eq!(
        fs::read_to_string(&seen_path).expect("read seen").trim(),
        "let x = 1"
    );
    assert_eq!(stdout(&edited).trim(), "99 : Int");

    let _ = fs::remove_file(&seen_path);
    let _ = fs::remove_file(&script_path);
}
