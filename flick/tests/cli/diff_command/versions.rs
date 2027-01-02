//! Version advice, machine-readable reports and strict mode.

use super::{CONFIG, GREET, GREET_TIMES, Repository, git, package, printed};

#[test]
fn check_version_reports_the_minimum_and_accepts_a_larger_bump() {
    let repo = Repository::new("diff_version");
    repo.write("flick.toml", &package("1.2.3"));
    repo.write("src/Lib/Api.fl", GREET);
    repo.commit("greetings-v1.2.3");
    repo.write("src/Lib/Api.fl", GREET_TIMES);
    repo.write("flick.toml", &package("1.3.0"));
    let args = ["diff", "greetings-v1.2.3", "--check-version", "--json"];
    let result = repo.run("", &args);
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    let report: serde_json::Value = serde_json::from_slice(&result.stdout).expect("JSON report");
    assert_eq!(report["schema-version"], 1);
    assert_eq!(report["revision"], "greetings-v1.2.3");
    assert_eq!(report["previous"], "1.2.3");
    assert_eq!(report["declared"], "1.3.0");
    assert_eq!(report["required"], "2.0.0");
    assert_eq!(report["bump"], "MAJOR");
    assert_eq!(report["sufficient"], false);
    let change = &report["changes"][0];
    assert_eq!(change["module"], "Lib.Api");
    assert_eq!(change["kind"], "changed");
    assert_eq!(change["name"], "value greet");
    assert_eq!(change["was"], "String -> String");
    assert_eq!(change["now"], "String -> Int -> String");
    let human = printed(&repo.run("", &["diff"]));
    assert!(
        human.contains("1.3.0") && human.contains("requires at least 2.0.0"),
        "{human}"
    );

    for version in ["2.0.0", "3.0.0"] {
        repo.write("flick.toml", &package(version));
        let text = printed(&repo.run("", &args));
        let ok: serde_json::Value = serde_json::from_str(&text).expect("JSON");
        assert_eq!(ok["sufficient"], true);
        assert_eq!(ok["required"], "2.0.0");
    }
}

#[test]
fn version_check_respects_zero_major_and_requires_a_real_increment() {
    let repo = Repository::new("diff_zero_major");
    repo.write("flick.toml", &package("0.5.0"));
    repo.write("src/Lib/Api.fl", GREET);
    repo.commit("v0.5.0");
    let args = ["diff", "v0.5.0", "--check-version"];
    repo.write("flick.toml", &package("0.5.0+build.2"));
    let unchanged = repo.run("", &args);
    assert_eq!(unchanged.status.code(), Some(1), "{unchanged:?}");
    repo.write("src/Lib/Api.fl", GREET_TIMES);
    repo.write("flick.toml", &package("0.5.1"));
    let patch = repo.run("", &args);
    assert_eq!(patch.status.code(), Some(1), "{patch:?}");
    repo.write("flick.toml", &package("0.6.0"));
    let said = printed(&repo.run("", &args));
    assert!(said.contains("0.5.0 -> 0.6.0"), "{said}");
}

#[test]
fn an_unversioned_comparison_cannot_pass_a_version_check() {
    let repo = Repository::new("diff_no_version");
    repo.write("flick.toml", CONFIG);
    repo.write("src/Lib/Api.fl", GREET);
    repo.commit("v1");
    let output = repo.run("", &["diff", "v1", "--check-version", "--json"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).expect("JSON report");
    assert_eq!(report["bump"], "PATCH");
    assert!(report["sufficient"].is_null());
    assert!(report["required"].is_null());
}

#[test]
fn version_check_sees_new_modules_even_if_git_status_hides_them() {
    let repo = Repository::new("diff_untracked");
    repo.write("flick.toml", &package("1.2.3"));
    repo.write("src/Lib/Api.fl", GREET);
    repo.commit("v1.2.3");
    git(&repo.dir, &["tag", "greetings-v1.3.0-rc.1"]);
    git(&repo.dir, &["config", "status.showUntrackedFiles", "no"]);
    repo.write(
        "src/Lib/New.fl",
        "module Lib.New exposing (one)\n\none : Int\nlet one = 1\n",
    );
    let result = repo.run("", &["diff", "--check-version", "--json"]);
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    let report: serde_json::Value = serde_json::from_slice(&result.stdout).expect("JSON report");
    assert_eq!(report["revision"], "v1.2.3");
    assert_eq!(report["bump"], "MINOR");
    assert_eq!(report["required"], "1.3.0");
}
