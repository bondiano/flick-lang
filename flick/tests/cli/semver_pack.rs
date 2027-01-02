//! Version advice belongs on stderr. Release scripts read the hash and path on stdout.

use std::{fs, path::Path};

use sha2::{Digest, Sha256};

use crate::repository::Repository;

const API: &str = "module Lib exposing (answer)\n\nanswer : Int\nlet answer = 42\n";

fn library(repo: &Repository, version: &str, source: &str) {
    repo.write(
        "flick.toml",
        &format!(
            "schema-version = 1\n\n[package]\nname = \"sample\"\nversion = \"{version}\"\n\n[project]\nkind = \"lib\"\n\n[build]\ntarget = \"go\"\n"
        ),
    );
    repo.write("src/Lib.fl", source);
}

fn pack(repo: &Repository, version: &str) -> String {
    let output = repo
        .flick("", &["pack", "--out-dir", "artifacts"])
        .output()
        .expect("flick pack runs");
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).expect("a path and digest");
    assert_eq!(stdout.lines().count(), 1, "{stdout}");
    let (digest, path) = stdout.trim_end().split_once("  ").expect("sha256  path");
    assert!(
        Path::new(path).ends_with(format!("artifacts/sample-{version}.tgz")),
        "{path}"
    );
    let bytes = fs::read(path).expect("the published tarball");
    assert_eq!(digest, format!("{:x}", Sha256::digest(bytes)));
    String::from_utf8(output.stderr).expect("diagnostics")
}

#[test]
fn pack_warns_for_a_new_export_in_a_patch_and_accepts_a_sufficient_major() {
    let repo = Repository::new("semver_pack_version");
    library(&repo, "1.2.3", API);
    repo.commit("sample-v1.2.3");

    let added = "module Lib exposing (answer, extra)\n\nanswer : Int\nlet answer = 42\n\nextra : Int\nlet extra = 7\n";
    library(&repo, "1.2.4", added);
    let warning = pack(&repo, "1.2.4");
    assert!(warning.contains("requires at least 1.3.0"), "{warning}");
    assert!(warning.contains("sample-v1.2.3"), "{warning}");

    let renamed = API.replace("answer", "replacement");
    library(&repo, "2.0.0", &renamed);
    let stderr = pack(&repo, "2.0.0");
    assert!(!stderr.contains("warning:"), "{stderr}");
}

#[test]
fn pack_warns_but_still_writes_the_archive_when_the_tag_does_not_check() {
    let repo = Repository::new("semver_pack_broken_tag");
    library(&repo, "1.2.3", &API.replace("42", "missing_name"));
    repo.commit("sample-v1.2.3");
    library(&repo, "1.2.4", API);
    let warning = pack(&repo, "1.2.4");
    assert!(warning.contains("could not compare"), "{warning}");
    assert!(warning.contains("sample-v1.2.3"), "{warning}");
}
