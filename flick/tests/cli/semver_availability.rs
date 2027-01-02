//! A project checked on JS can lose support for another environment.

use serde_json::Value;

use crate::repository::Repository;

fn library(repo: &Repository, package: Option<&str>, module: Option<&str>) {
    let when = package.map_or_else(String::new, |cond| format!("when = \"{cond}\"\n"));
    repo.write(
        "flick.toml",
        &format!(
            "schema-version = 1\n\n[package]\nname = \"sample\"\nversion = \"1.0.0\"\n{when}\n[project]\nkind = \"lib\"\n"
        ),
    );
    let attr = module.map_or_else(String::new, |cond| format!("@when \"{cond}\"\n"));
    repo.write(
        "src/Lib.fl",
        &format!("{attr}module Lib exposing (answer)\n\nanswer : Int\nlet answer = 42\n"),
    );
}

fn assert_bump(repo: &Repository, expected: &str) {
    let output = repo.run("", &["diff", "v1.0.0", "--json"]);
    assert!(output.status.success(), "{output:?}");
    let report: Value = serde_json::from_slice(&output.stdout).expect("JSON API comparison");
    assert_eq!(report["bump"], expected, "{report}");
}

#[test]
fn diff_checks_module_availability_even_outside_the_active_target() {
    let repo = Repository::new("semver_module_when");
    library(&repo, None, None);
    repo.commit("v1.0.0");
    library(&repo, None, Some("js"));
    let out = repo.run("", &["diff", "v1.0.0", "--check-version", "--json"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let report: Value = serde_json::from_slice(&out.stdout).expect("JSON API comparison");
    assert_eq!(report["bump"], "MAJOR");
    assert_eq!(report["required"], "2.0.0");
    let change = &report["changes"][0];
    assert_eq!(change["name"], "availability");
    assert_eq!(change["was"], "all environments");
    assert_eq!(change["now"], "js");
}

#[test]
fn diff_compares_the_effective_package_and_module_conditions() {
    let repo = Repository::new("semver_package_when");
    library(&repo, Some("js || go"), None);
    repo.commit("v1.0.0");

    library(&repo, Some("js"), None);
    assert_bump(&repo, "MAJOR");

    library(&repo, None, None);
    assert_bump(&repo, "MINOR");

    // Moving the restriction from the package to the module changes no caller.
    library(&repo, None, Some("go || js"));
    assert_bump(&repo, "PATCH");

    // Losing the JS browser host also breaks users, even with both targets intact.
    library(&repo, Some("js || go"), Some("!browser"));
    assert_bump(&repo, "MAJOR");
}
