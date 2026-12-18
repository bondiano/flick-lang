//! Execute Go fixtures for both code generation and optimizer parity tests.

use std::env;
use std::env::consts::EXE_SUFFIX;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::build::Artifact;

/// Execute an emitted Go module in its directory. An explicit output name
/// keeps Go from naming a standalone executable after the module `flick.app`,
/// which macOS treats as an application bundle.
pub(super) fn run_fixture(dir: &Path, env: &[(&str, &str)]) -> process::Output {
    run_fixture_with_args(dir, env, &[])
}

fn run_fixture_with_args(dir: &Path, env: &[(&str, &str)], args: &[&str]) -> process::Output {
    let name = format!("flick-fixture{EXE_SUFFIX}");
    let build = Command::new("go")
        .current_dir(dir)
        .envs(env.iter().copied())
        .args(["build", "-o", &name, "."])
        .output()
        .expect("build Go fixture");
    assert!(
        build.status.success(),
        "go build failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr),
    );
    Command::new(dir.join(name))
        .args(args)
        .current_dir(dir)
        .envs(env.iter().copied())
        .output()
        .expect("run Go fixture")
}

struct TempGoDir(PathBuf);

impl Drop for TempGoDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(crate) fn run_emitted_go(artifacts: &[Artifact]) -> String {
    run_emitted_go_with_args(artifacts, &[])
}

pub(crate) fn run_emitted_go_with_args(artifacts: &[Artifact], args: &[&str]) -> String {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-go-fixture-{}-{id}", process::id()));
    fs::create_dir(&dir).expect("create Go fixture directory");
    let _guard = TempGoDir(dir.clone());
    for art in artifacts {
        let full = dir.join(&art.path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&full, &art.contents).expect("write artifact");
    }
    let mod_dir = dir.join("go/main");
    let out = run_fixture_with_args(
        &mod_dir,
        &[("GOTOOLCHAIN", "local"), ("CGO_ENABLED", "0")],
        args,
    );
    assert!(
        out.status.success(),
        "Go fixture failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("utf-8 stdout")
}

#[test]
fn emitted_go_runs_as_a_standalone_executable_and_preserves_arguments() {
    let artifacts = [
        Artifact {
            path: "go/main/go.mod".into(),
            contents: "module flick.app\n\ngo 1.22\n".into(),
        },
        Artifact {
            path: "go/main/main.go".into(),
            contents: r#"package main
import (
    "fmt"
    "os"
    "strings"
)
func main() {
    if strings.HasSuffix(os.Args[0], ".app") {
        panic("macOS bundle name")
    }
    fmt.Printf("%q", os.Args[1:])
}
"#
            .into(),
        },
    ];
    let stdout = run_emitted_go_with_args(&artifacts, &["--flag", "two words", ""]);
    assert_eq!(stdout, r#"["--flag" "two words" ""]"#);
}
