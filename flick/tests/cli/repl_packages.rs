//! The REPL outside a project sees the language with `std` and its prelude,
//! from the `std` the CLI resolves for a run without a manifest, also without
//! `FLICK_STD_PATH`; an optional package needs a project that declares it.

use std::io::Write as _;
use std::path::PathBuf;
use std::process::{self, Command, Output, Stdio};
use std::{env, fs};

fn outside_a_project() -> PathBuf {
    let dir = env::temp_dir().join(format!("flick-cli-repl-packages-{}", process::id()));
    fs::create_dir_all(&dir).expect("a directory without a manifest");
    dir
}

fn repl(input: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .arg("repl")
        .current_dir(outside_a_project())
        .env("PATH", "")
        .env("NO_COLOR", "1")
        .env_remove("FLICK_STD_PATH")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl");
    (child.stdin.take().expect("piped stdin"))
        .write_all(input.as_bytes())
        .expect("write the phrases");
    child.wait_with_output().expect("wait flick repl")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn the_repl_outside_a_project_has_std_and_its_prelude_without_flick_std_path() {
    let out = repl("identity (List.map (+ 1) [1, 2])\n:quit\n");
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));
    assert!(
        text(&out.stdout).contains("[2, 3] : List Int"),
        "{}",
        text(&out.stdout)
    );

    let out = repl("import Http.Method\n:quit\n");
    let stderr = text(&out.stderr);
    assert!(stderr.contains("FLICK-R021"), "{stderr}");
    assert!(
        stderr.contains("start the REPL in a project whose `flick.toml` declares `http`"),
        "{stderr}"
    );
}
