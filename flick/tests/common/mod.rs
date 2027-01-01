//! Runs the built `flick` binary from the repository root.

#[allow(dead_code, reason = "not every test file uses it")]
pub mod postgres;

use std::env;
use std::env::consts::EXE_SUFFIX;
use std::io::Write;
use std::process::{Command, Output, Stdio};
use std::{fs, path};

/// Returns whether the pinned host LLVM native toolchain (`opt`, `llc`, `clang`)
/// is installed on `PATH`, failing loudly when `FLICK_REQUIRE_LLVM_TESTS` is set.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn has_llvm_native_tools() -> bool {
    let ok = ["opt", "llc", "clang"].iter().all(|tool| {
        Command::new(tool)
            .arg("--version")
            .output()
            .is_ok_and(|out| out.status.success())
    });
    if !ok {
        assert!(
            env::var_os("FLICK_REQUIRE_LLVM_TESTS").is_none(),
            "FLICK_REQUIRE_LLVM_TESTS is set but native LLVM host tools (opt, llc, clang) are missing"
        );
    }
    ok
}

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

/// Run the complete emitted Go package with the race detector. Give the
/// binary a regular executable name: on macOS, `go run .` may launch a
/// cached executable called `flick.app` and get killed before main runs.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn assert_go_race_stdout(root: &path::Path, expected: &str) {
    let build = flick_in(root, &["build", "--target", "go", "--offline"]);
    assert!(build.status.success(), "Go emission failed: {build:?}");
    let dir = root.join("dist/go/main");
    let exe = root.join(format!("race-test{EXE_SUFFIX}"));
    let compile = Command::new("go")
        .args(["build", "-race", "-o"])
        .arg(&exe)
        .arg(".")
        .current_dir(&dir)
        .output()
        .expect("go build -race executes");
    assert!(
        compile.status.success(),
        "go build -race failed: {compile:?}"
    );
    let run = Command::new(exe)
        .current_dir(&dir)
        .output()
        .expect("the race-instrumented program runs");
    assert!(
        run.status.success(),
        "race-instrumented run failed: {run:?}"
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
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

/// The cache record of `payload` as `src/cache/verified.rs` writes it, for a
/// test that puts an entry of its own in a cache.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn seal(kind: &str, action: &str, mut payload: Vec<u8>) -> Vec<u8> {
    use sha2::{Digest, Sha256};

    let mut hash = Sha256::new();
    hash.update(b"flick-cache-record-v1");
    for part in [kind.as_bytes(), action.as_bytes(), &payload] {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    payload.extend_from_slice(&hash.finalize());
    payload
}

/// Computes the canonical SHA-256 tree hash matching `flick::fetch::seed::strict_tree_hash`.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn seed_tree_hash(root: &path::Path) -> String {
    use sha2::{Digest, Sha256};
    use std::fmt::Write as _;

    fn collect(root: &path::Path, dir: &path::Path, out: &mut Vec<String>) {
        for entry in fs::read_dir(dir).expect("read dir") {
            let entry = entry.expect("dir entry");
            let p = entry.path();
            if entry.file_type().expect("file type").is_dir() {
                collect(root, &p, out);
            } else {
                let rel = p.strip_prefix(root).expect("under root");
                let parts: Vec<String> = rel
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect();
                out.push(parts.join("/"));
            }
        }
    }

    let mut files = Vec::new();
    collect(root, root, &mut files);
    files.sort();
    let mut hasher = Sha256::new();
    for rel in files {
        let bytes = fs::read(root.join(&rel)).expect("read file");
        hasher.update(rel.as_bytes());
        hasher.update([0]);
        hasher.update((bytes.len() as u64).to_le_bytes());
        hasher.update(&bytes);
    }
    hasher.finalize().iter().fold(String::new(), |mut out, b| {
        let _ = write!(out, "{b:02x}");
        out
    })
}

/// Builds a release-style `seed/` directory containing `packages` (copied from
/// `../packages/<name>`) at `version`, applying optional `edit_manifest(name, text)`
/// before computing canonical tree hashes and writing `seed.json`.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn build_seed_dir(
    label: &str,
    packages: &[&str],
    version: &str,
    mut edit_manifest: impl FnMut(&str, String) -> String,
) -> path::PathBuf {
    use flick_core::project::config::official_source;

    fn copy_pkg(from: &path::Path, to: &path::Path) {
        fs::create_dir_all(to).expect("create dir");
        for entry in fs::read_dir(from).expect("read pkg dir") {
            let entry = entry.expect("entry");
            let name = entry.file_name();
            if matches!(name.to_str(), Some(".flick" | "dist" | "node_modules")) {
                continue;
            }
            let src = entry.path();
            let dst = to.join(&name);
            if src.is_dir() {
                copy_pkg(&src, &dst);
            } else {
                fs::copy(&src, &dst).expect("copy pkg file");
            }
        }
    }

    let seed_dir = project(label, &[]);
    let repo_packages = path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    let mut entries = Vec::new();
    for &name in packages {
        let dst_pkg = seed_dir.join("packages").join(name);
        copy_pkg(&repo_packages.join(name), &dst_pkg);
        let manifest_path = dst_pkg.join("flick.toml");
        let original = fs::read_to_string(&manifest_path).expect("read package flick.toml");
        let edited = edit_manifest(name, original);
        fs::write(&manifest_path, edited).expect("write package flick.toml");

        // Hash a virtual root containing only `packages/<name>/...`.
        let stage = project(&format!("{label}-hash-{name}"), &[]);
        copy_pkg(&dst_pkg, &stage.join("packages").join(name));
        let hash = seed_tree_hash(&stage);
        let _ = fs::remove_dir_all(&stage);

        entries.push(serde_json::json!({
            "name": name,
            "version": version,
            "source": official_source(name, version).key(),
            "tree_hash": hash,
        }));
    }
    let manifest = serde_json::json!({
        "version": 1,
        "packages": entries,
    });
    fs::write(
        seed_dir.join("seed.json"),
        serde_json::to_string_pretty(&manifest).expect("seed json"),
    )
    .expect("write seed.json");
    seed_dir
}

/// The files the module cache under `cache`, a cache directory, keeps: the
/// graphs of projects, or the values of their answers.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn module_cache_files(cache: &path::Path, part: &str) -> Vec<path::PathBuf> {
    files_under(&cache.join("flick").join(part))
}

/// Every file below `dir`, sorted; none without the directory.
#[allow(dead_code, reason = "not every test file uses it")]
pub fn files_under(dir: &path::Path) -> Vec<path::PathBuf> {
    fn files(dir: &path::Path, out: &mut Vec<path::PathBuf>) {
        for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                files(&path, out);
            } else {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    files(dir, &mut out);
    out.sort();
    out
}

#[allow(dead_code, reason = "not every test file uses it")]
pub const GRAPHS: &str = "graphs";
#[allow(dead_code, reason = "not every test file uses it")]
pub const OBJECTS: &str = "cas/v1/objects";
