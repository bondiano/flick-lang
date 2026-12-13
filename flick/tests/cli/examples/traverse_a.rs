//! CLI integration tests for `examples/traverse-a`: library checks/tests,
//! shipment-import app runs, and `flick pack` source archive round-tripping on
//! VM, JS, and Go.

use std::fs::{self, File};
#[cfg(unix)]
use std::os::unix::fs as unix_fs;
use std::path::{Path, PathBuf};

use flate2::read::GzDecoder;
use tar::Archive;

use crate::common::{self, flick_in};

use super::success;

#[test]
fn the_traverse_a_example_checks_and_is_formatted() {
    let dir = common::example("traverse-a", "examples/traverse-a-check");
    for member in ["library", "app"] {
        let project = dir.join(member);
        success(&project, &["check", "--warnings-as-errors", "--offline"]);
        success(&project, &["fmt", "--check"]);
    }
}

#[test]
fn the_traverse_a_example_and_packed_consumer_run_on_vm() {
    traverse_a_runs("vm");
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_traverse_a_example_and_packed_consumer_run_on_js() {
    traverse_a_runs("js");
}

#[test]
#[ignore = "needs Go"]
fn the_traverse_a_example_and_packed_consumer_run_on_go() {
    traverse_a_runs("go");
}

fn traverse_a_runs(target: &str) {
    let dir = common::example("traverse-a", &format!("examples/traverse-a-{target}"));
    if target == "js" {
        link_workspace_node_modules(&dir);
    }

    let expected = fs::read_to_string(dir.join("expected.stdout")).expect("expected.stdout");

    success(
        &dir,
        &[
            "test",
            "--project",
            "library",
            "--target",
            target,
            "--offline",
            "--seed",
            "7",
        ],
    );

    assert_run_matches(&dir, "app", target, &expected);

    let archive = pack_library(&dir);
    let unpacked = dir.join("unpacked");
    unpack_and_verify_archive(&archive, &unpacked);

    let consumer = dir.join("consumer");
    create_consumer_project(&dir, &consumer, "../unpacked/package");
    success(&consumer, &["check", "--warnings-as-errors", "--offline"]);
    assert_run_matches(&dir, "consumer", target, &expected);
}

#[cfg(unix)]
fn link_workspace_node_modules(dir: &Path) {
    let repo_nm = Path::new(env!("CARGO_MANIFEST_DIR")).join("../node_modules");
    let dst_nm = dir.join("node_modules");
    if repo_nm.is_dir() && !dst_nm.exists() {
        unix_fs::symlink(&repo_nm, &dst_nm).expect("symlink workspace node_modules");
    }
}

#[cfg(not(unix))]
fn link_workspace_node_modules(_dir: &Path) {}

fn assert_run_matches(dir: &Path, project: &str, target: &str, expected: &str) {
    let out = flick_in(
        dir,
        &["run", "--project", project, "--target", target, "--offline"],
    );
    assert!(
        out.status.success(),
        "`flick run --project {project} --target {target}` failed: {out:?}"
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        expected,
        "stdout mismatch for `{project}` on target `{target}`"
    );
}

fn pack_library(dir: &Path) -> PathBuf {
    let out = flick_in(
        dir,
        &[
            "pack",
            "--project",
            "library",
            "--target",
            "vm",
            "--offline",
            "--out-dir",
            "dist",
        ],
    );
    assert!(out.status.success(), "`flick pack` failed: {out:?}");
    let line = String::from_utf8(out.stdout).expect("utf-8 pack stdout");
    let (sha, archive_rel) = line
        .trim()
        .split_once("  ")
        .expect("pack output contains `<sha256>  <path>`");
    assert_eq!(sha.len(), 64, "expected 64-hex sha256, got `{line}`");
    let archive = dir.join(archive_rel);
    assert_eq!(
        archive.file_name().and_then(|name| name.to_str()),
        Some("traverse-a-0.1.0.tgz"),
        "unexpected archive path `{}`",
        archive.display()
    );
    assert!(
        archive.is_file(),
        "packed archive missing at {}",
        archive.display()
    );
    archive
}

fn unpack_and_verify_archive(archive: &Path, dest: &Path) {
    let file = File::open(archive).expect("open packed archive");
    let mut listing = Archive::new(GzDecoder::new(file));
    let entries: Vec<String> = listing
        .entries()
        .expect("read tar entries")
        .map(|entry| {
            entry
                .expect("valid tar entry")
                .path()
                .expect("entry path")
                .to_string_lossy()
                .replace('\\', "/")
        })
        .collect();
    assert!(
        entries.iter().any(|path| path == "package/flick.toml"),
        "missing package/flick.toml in {entries:?}"
    );
    assert!(
        entries
            .iter()
            .any(|path| path == "package/src/TraverseA.fl"),
        "missing package/src/TraverseA.fl in {entries:?}"
    );
    assert!(
        !entries.iter().any(|path| path.starts_with("package/test/")),
        "library tests must not leak into packed archive: {entries:?}"
    );

    fs::create_dir_all(dest).expect("create unpack directory");
    let file = File::open(archive).expect("re-open packed archive");
    Archive::new(GzDecoder::new(file))
        .unpack(dest)
        .expect("unpack packed archive");
}

fn create_consumer_project(example_dir: &Path, consumer: &Path, dep_path: &str) {
    let src_dir = consumer.join("src");
    fs::create_dir_all(&src_dir).expect("create consumer src dir");
    let manifest = format!(
        "schema-version = 1\n\n\
         [project]\n\
         kind = \"app\"\n\
         entry = \"Import\"\n\
         source-dir = \"src\"\n\n\
         [tools]\n\
         \"flick/go\" = [\"go\"]\n\n\
         [dependencies]\n\
         std = \"{}\"\n\
         traverse-a = {{ path = \"{dep_path}\" }}\n",
        env!("CARGO_PKG_VERSION")
    );
    fs::write(consumer.join("flick.toml"), manifest).expect("write consumer flick.toml");
    fs::copy(
        example_dir.join("app/src/Import.fl"),
        src_dir.join("Import.fl"),
    )
    .expect("copy Import.fl into consumer");
}
