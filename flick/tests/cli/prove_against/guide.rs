//! `examples/verified-refactoring` and the reports that the guide shows of it.

use std::fs;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use super::{compare_to, event, text};
use crate::repository::Repository;

const MODULE: &str = "src/App/Stock.fl";
const PAGES: [&str; 2] = ["", "ru/"];

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn example(path: &str) -> String {
    let path = repo().join("examples/verified-refactoring").join(path);
    fs::read_to_string(path).expect("a file of the example")
}

fn baseline(name: &str) -> Repository {
    let repository = Repository::new(name);
    for path in ["flick.toml", MODULE, "test/StockTest.fl"] {
        repository.write(path, &example(path));
    }
    repository.commit("baseline");
    repository
}

/// The first block in `language` of the guide in one of its locales.
fn block(locale: &str, language: &str) -> String {
    let path = format!("docs/src/content/docs/{locale}handbook/verified-refactoring.md");
    let page = fs::read_to_string(repo().join(path)).expect("the guide");
    let (_, rest) = page
        .split_once(&format!("\n```{language}\n"))
        .expect("the block");
    rest.split_once("```\n").expect("its end").0.to_owned()
}

/// Leaves out what depends on the commit and on the release.
fn general(mut event: Value) -> Value {
    for pointer in [
        "/compiler",
        "/baseline/commit",
        "/candidate/commit",
        "/candidate/digest",
    ] {
        *event.pointer_mut(pointer).expect("a field") = json!(null);
    }
    event
}

#[test]
fn only_a_comparison_tells_the_changes_of_the_example_apart() {
    let repository = baseline("against_guide");
    let passes = |args: &[&str]| {
        let out = repository.flick("", args).output().expect("flick runs");
        assert!(out.status.success(), "{args:?}: {out:?}");
    };
    for (change, code, said) in [
        ("preserving", 0, "preserved   take\n"),
        (
            "weaker-promise",
            1,
            "guarantee: at available = 1, asked = 0 the contract now also allows the result 1\n",
        ),
        (
            "wrong-result",
            1,
            "body: at available = 1, asked = 2 it gave 1 and gives 0\n",
        ),
    ] {
        repository.write(MODULE, &example(&format!("changes/{change}.fl")));
        passes(&["fmt", "--check"]);
        passes(&["check", "--warnings-as-errors"]);
        passes(&["test", "--target", "vm"]);
        passes(&["prove"]);
        let out = compare_to(&repository, "baseline", &[]);
        assert_eq!(out.status.code(), Some(code), "{change}: {out:?}");
        assert!(text(&out.stdout).contains(said), "{change}: {out:?}");
    }
}

#[test]
fn the_guide_shows_the_reports_of_the_example() {
    let repository = baseline("against_guide_reports");
    repository.write(MODULE, &example("changes/wrong-result.fl"));
    let said = text(&compare_to(&repository, "baseline", &[]).stdout);
    let given = event(&compare_to(
        &repository,
        "baseline",
        &["--diagnostics", "json"],
    ));
    let (_, said) = said.split_once(" (baseline)").expect("the revision");
    for locale in PAGES {
        let shown = block(locale, "text");
        assert_eq!(shown.split_once(" (baseline)").expect("it").1, said);
        let shown: Value = serde_json::from_str(&block(locale, "json")).expect("an object");
        assert_eq!(general(shown), general(given.clone()));
    }
}

#[test]
#[cfg(unix)]
fn the_script_of_the_example_leaves_nothing_behind() {
    use std::os::unix::fs::PermissionsExt;
    use std::process::Command;

    let repository = Repository::new("against_guide_script");
    // the settings of a reader who signs and has hooks of their own
    let hooks = repository.dir.join("hooks");
    repository.write("hooks/pre-commit", "#!/bin/sh\nexit 1\n");
    fs::set_permissions(hooks.join("pre-commit"), fs::Permissions::from_mode(0o755))
        .expect("a hook that runs");
    let settings = format!(
        "[commit]\n\tgpgSign = true\n[tag]\n\tgpgSign = true\n[core]\n\thooksPath = \"{}\"\n",
        hooks.display()
    );
    repository.write("settings", &settings);
    let out = Command::new(repo().join("examples/verified-refactoring/review.sh"))
        .env("FLICK", env!("CARGO_BIN_EXE_flick"))
        .env("TMPDIR", &repository.temporary)
        .env("GIT_CONFIG_GLOBAL", repository.dir.join("settings"))
        .output()
        .expect("the script runs");
    assert!(out.status.success(), "{out:?}");
    let said = text(&out.stdout);
    let answers: Vec<&str> = said
        .lines()
        .filter(|line| line.starts_with("== ") || line.ends_with("fails") || line.contains("exit"))
        .collect();
    let expected = [
        "== preserving",
        "exit code 0",
        "== weaker-promise",
        "exit code 1",
        "== wrong-result",
        "exit code 1",
    ];
    assert_eq!(answers, expected, "{said}");
    repository.nothing_left();
}
