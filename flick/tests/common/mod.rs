//! Runs the built `flick` binary from the repository root.

#[allow(dead_code, reason = "not every test file uses it")]
pub mod postgres;

use std::io::Write;
use std::process::{Command, Output, Stdio};
use std::{fs, path};

pub fn flick(args: &[&str]) -> Output {
    flick_in(concat!(env!("CARGO_MANIFEST_DIR"), "/.."), args)
}

/// Runs `flick` with the working directory `dir`.
pub fn flick_in(dir: impl AsRef<path::Path>, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env_remove("NO_COLOR")
        .output()
        .expect("flick runs")
}

#[allow(dead_code, reason = "not every test file uses it")]
pub fn stdout(args: &[&str]) -> String {
    let out = flick(args);
    assert!(out.status.success(), "{args:?} failed: {out:?}");
    String::from_utf8(out.stdout).expect("utf-8 stdout")
}

#[allow(dead_code, reason = "not every test file uses it")]
pub fn flick_stdin(args: &[&str], input: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("flick runs");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(input.as_bytes())
        .expect("write stdin");
    child.wait_with_output().expect("flick exits")
}

/// Writes the script `path` runs as, executable, by a `cp` of its own: a
/// child another test forks while this process writes the file holds it open
/// for writing until its `exec`, and running the script then fails with
/// "Text file busy".
#[cfg(unix)]
#[allow(dead_code, reason = "not every test file uses it")]
pub fn write_script(path: &path::Path, contents: &str) {
    use std::os::unix::fs::PermissionsExt;
    let draft = path.with_extension("draft");
    fs::write(&draft, contents).expect("write");
    let copied = Command::new("cp").arg(&draft).arg(path).status();
    assert!(copied.expect("cp runs").success());
    fs::remove_file(&draft).expect("remove the draft");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("executable");
}

/// A fresh directory `name` of the target's temporary directory with `files`.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn project(name: &str, files: &[(&str, &str)]) -> path::PathBuf {
    let dir = path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    for (file, contents) in files {
        let path = dir.join(file);
        fs::create_dir_all(path.parent().expect("a parent")).expect("dir");
        fs::write(path, contents).expect("write");
    }
    dir
}

/// A copy of `examples/<example>` at `name` in the target's temporary
/// directory, without its build output and installed packages: it resolves
/// `@flick-lang/runtime` from the workspace and keeps the example clean.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn example(example: &str, name: &str) -> path::PathBuf {
    fn copy(from: &path::Path, to: &path::Path) {
        fs::create_dir_all(to).expect("dir");
        for entry in fs::read_dir(from).expect("read dir") {
            let entry = entry.expect("entry");
            let name = entry.file_name();
            if ["dist", ".flick", "node_modules"].contains(&name.to_string_lossy().as_ref()) {
                continue;
            }
            let path = entry.path();
            if path.is_dir() {
                copy(&path, &to.join(&name));
            } else {
                fs::copy(&path, to.join(&name)).expect("copy");
            }
        }
    }
    let source = path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../examples")
        .join(example);
    let dir = path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    copy(&source, &dir);
    dir
}

/// The entries of `[dependencies]` naming the optional official packages,
/// each the release of this compiler.
#[macro_export]
macro_rules! optional_packages {
    () => {
        concat!(
            "stream = \"",
            env!("CARGO_PKG_VERSION"),
            "\"\n",
            "process = \"",
            env!("CARGO_PKG_VERSION"),
            "\"\n",
            "ui = \"",
            env!("CARGO_PKG_VERSION"),
            "\"\n",
            "http = \"",
            env!("CARGO_PKG_VERSION"),
            "\"\n",
            "rpc = \"",
            env!("CARGO_PKG_VERSION"),
            "\"\n",
            "observability = \"",
            env!("CARGO_PKG_VERSION"),
            "\"\n",
            "cli = \"",
            env!("CARGO_PKG_VERSION"),
            "\"\n",
            "js = \"",
            env!("CARGO_PKG_VERSION"),
            "\"\n",
        )
    };
}

/// `[dependencies]` naming every official package, each the release of this
/// compiler: a project sees the modules of those it declares.
#[macro_export]
macro_rules! official_packages {
    () => {
        concat!(
            "[dependencies]\nstd = \"",
            env!("CARGO_PKG_VERSION"),
            "\"\n",
            $crate::optional_packages!(),
        )
    };
}

/// `[dependencies]` naming `std` without its prelude, whose own modules a
/// project then loads only when it imports them: what a test counts of the
/// modules or packages checked, or completes, stays the project's.
#[macro_export]
macro_rules! std_without_prelude {
    () => {
        concat!(
            "[dependencies]\nstd = { version = \"",
            env!("CARGO_PKG_VERSION"),
            "\", prelude = false }\n"
        )
    };
}

/// [`official_packages`] as a value, for a manifest written at run time.
#[allow(dead_code, reason = "not every test file uses it")]
pub const PACKAGES: &str = official_packages!();

/// `[dependencies]` naming this checkout's `std` by path, which `flick
/// install` and `flick add` do not fetch, as they fetch a release.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn local_std() -> String {
    let std = path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let std = std.to_string_lossy().replace('\\', "/");
    format!("[dependencies]\nstd = {{ path = \"{std}\" }}\n")
}

/// An app project's `flick.toml`.
#[allow(dead_code, reason = "not every test file uses it")]
/// A project that may build for Go or manage JS packages: `[tools]` grants
/// `go` to `flick/go` and `pnpm` to `flick/js`, and it declares every official
/// package. The tables come first, so text appended goes to `[project]`.
pub const APP: &str = concat!(
    "schema-version = 1\n\n[tools]\n\"flick/go\" = [\"go\"]\n\"flick/js\" = [\"pnpm\"]\n\n",
    official_packages!(),
    "\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n"
);

/// [`APP`] without its dependencies, for what checks no module.
#[allow(dead_code, reason = "not every test file uses it")]
pub const BARE_APP: &str = "schema-version = 1\n\n[tools]\n\"flick/go\" = [\"go\"]\n\"flick/js\" = [\"pnpm\"]\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n";
