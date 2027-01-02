//! Exercise GitHub comparison links and moved tags without using the network.

use crate::repository::{Repository, git};
use std::fs;
use std::process::Output;

const URL: &str = "https://github.com/example/geo.git";

fn library(repo: &Repository, version: &str) {
    repo.write(
        "lib/flick.toml",
        &format!("schema-version = 1\n\n[package]\nname = \"geo\"\nversion = \"{version}\"\n\n[project]\nkind = \"lib\"\n"),
    );
    repo.write(
        "lib/src/Geo.fl",
        "module Geo exposing (x)\n\nx : Int\nlet x = 1\n",
    );
}

fn dependency(app: &Repository, tag: &str) {
    app.write(
        "flick.toml",
        &format!("schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\ngeo = {{ git = \"{URL}\", tag = \"{tag}\", subdir = \"lib\" }}\n"),
    );
}

fn run_update(app: &Repository, repo: &Repository, flags: &[&str]) -> Output {
    app.flick("", &["update", "geo"])
        .args(flags)
        .env("FLICK_STORE", repo.temporary.join("store"))
        .env("GIT_ALLOW_PROTOCOL", "file")
        .env("GIT_CONFIG_COUNT", "1")
        .env(
            "GIT_CONFIG_KEY_0",
            format!("url.file://{}.insteadOf", repo.dir.display()),
        )
        .env("GIT_CONFIG_VALUE_0", URL)
        .output()
        .expect("update runs")
}

fn update(app: &Repository, repo: &Repository, flags: &[&str]) -> String {
    let output = run_update(app, repo, flags);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    String::from_utf8(output.stderr).expect("stderr text")
}

#[test]
fn update_compares_the_pinned_commits_and_warns_when_a_tag_changes_contents() {
    let repo = Repository::new("update-report-geo");
    let app = Repository::new("update-report-consumer");
    library(&repo, "1.0.0");
    repo.commit("v1.0.0");
    let first = git(&repo.dir, &["rev-parse", "HEAD"]);
    dependency(&app, "v1.0.0");
    let offline = run_update(&app, &repo, &["--offline"]);
    assert!(!offline.status.success(), "{offline:?}");
    assert!(String::from_utf8_lossy(&offline.stderr).contains("--offline"));
    assert!(!app.dir.join("flick.lock").exists());
    let initial = update(&app, &repo, &[]);
    assert!(initial.contains("geo  added 1.0.0"), "{initial}");
    assert!(!initial.contains("/compare/"), "{initial}");

    library(&repo, "1.1.0");
    repo.commit("v1.1.0");
    let next = git(&repo.dir, &["rev-parse", "HEAD"]);
    dependency(&app, "v1.1.0");
    let changed = update(&app, &repo, &[]);
    let link = format!(
        "https://github.com/example/geo/compare/{}...{}",
        first.trim(),
        next.trim()
    );
    assert!(changed.contains(&link), "{changed}");
    assert!(changed.contains("geo  1.0.0 -> 1.1.0"), "{changed}");
    assert!(!changed.contains("warning:"), "{changed}");

    repo.write(
        "lib/src/Geo.fl",
        "module Geo exposing (x)\n\nx : Int\nlet x = 2\n",
    );
    repo.commit("other");
    git(&repo.dir, &["tag", "-f", "v1.1.0"]);
    let moved = update(&app, &repo, &[]);
    assert!(moved.contains("geo  1.1.0 -> 1.1.0"), "{moved}");
    assert!(
        moved.contains("warning: geo changed contents under the same Git tag"),
        "{moved}"
    );
    let lock = fs::read_to_string(app.dir.join("flick.lock")).expect("lockfile");
    assert!(lock.contains(git(&repo.dir, &["rev-parse", "HEAD"]).trim()));

    let unchanged = update(&app, &repo, &[]);
    assert!(unchanged.contains("geo  1.1.0 (unchanged)"), "{unchanged}");
    assert!(
        !unchanged.contains("/compare/") && !unchanged.contains("warning:"),
        "{unchanged}"
    );
    assert!(update(&app, &repo, &["--quiet"]).is_empty());

    git(&repo.dir, &["tag", "-f", "v1.1.0", first.trim()]);
    let json = update(&app, &repo, &["--diagnostics", "json"]);
    let event: serde_json::Value = serde_json::from_str(&json).expect("one structured warning");
    assert_eq!(event["type"], "log");
    assert!(
        event["text"]
            .as_str()
            .expect("message")
            .contains("same Git tag")
    );
}
