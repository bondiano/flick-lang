//! Public behavior is an optional part of the same version check.

use serde_json::Value;

use super::{Repository, git, package, printed};

fn library(name: &str, old: &str, new: &str) -> Repository {
    let repo = Repository::new(name);
    repo.write("flick.toml", &package("1.2.3"));
    repo.write("src/Lib.fl", old);
    repo.commit("greetings-v1.2.3");
    repo.write("flick.toml", &package("1.2.4"));
    repo.write("src/Lib.fl", new);
    repo
}

fn checked(repo: &Repository, expected: i32) -> Value {
    let out = repo.run("", &["diff", "--prove", "--check-version", "--json"]);
    assert_eq!(out.status.code(), Some(expected), "{out:?}");
    assert!(out.stderr.is_empty(), "{out:?}");
    serde_json::from_slice(&out.stdout).expect("a single JSON report")
}

#[test]
fn a_stricter_requirement_or_weaker_guarantee_changes_the_version_floor() {
    let source = "module Lib exposing (take, refund)

take : Int -> Int
let take n
where
  require (n < 10)
= n

refund : Int -> Int
let refund n
where
  require (n == 4)
  ensure (fun r -> r == n)
= n
";
    for (name, old, new, reason, witness) in [
        ("take", "n < 10", "n < 9", "domain", "input"),
        (
            "refund",
            "r == n",
            "r == n || r == 5",
            "guarantee",
            "contract",
        ),
    ] {
        let repo = library("diff_contract", source, &source.replace(old, new));
        let normal = printed(&repo.run("", &["diff", "--check-version", "--json"]));
        let normal: Value = serde_json::from_str(&normal).expect("ordinary diff");
        assert_eq!(normal["bump"], "PATCH");
        assert!(normal.get("behavior").is_none());
        let report = checked(&repo, 1);
        assert_eq!(report["changes"], serde_json::json!([]));
        assert_eq!(report["bump"], "MAJOR");
        assert_eq!(report["required"], "2.0.0");
        let behavior = &report["behavior"];
        assert_eq!(behavior["breaking"], true);
        assert_eq!(behavior["baseline"]["revision"], report["revision"]);
        let commit = git(&repo.dir, &["rev-parse", "HEAD"]);
        assert_eq!(behavior["baseline"]["commit"], commit.trim());
        assert_eq!(behavior["candidate"]["dirty"], true);
        assert_eq!(behavior["counts"]["unchanged"], 1);
        let changed = &behavior["functions"][0];
        assert_eq!(changed["name"], name);
        assert_eq!(changed["outcome"], "changed");
        assert_eq!(changed["reason"], reason);
        assert_eq!(changed["counterexample"]["kind"], witness);
        assert_eq!(changed["obligations"][reason], "refuted");
        let text = printed(&repo.run("", &["diff", "HEAD", "--prove"]));
        assert!(text.contains(&format!("BREAKING  Lib.{name}")), "{text}");
        assert!(text.contains(reason), "{text}");
        repo.write("flick.toml", &package("2.0.0"));
        assert_eq!(checked(&repo, 0)["sufficient"], true);
    }
}

#[test]
fn changed_results_and_incomplete_proofs_are_visible_without_a_major_bump() {
    let old = "module Lib exposing (price, label)

price : Int -> Int
let price n = n

label : Int -> String
let label _ = \"old\"
";
    let new = old
        .replace("n = n", "n = if n == 100 then 99 else n")
        .replace("\"old\"", "\"new\" ++ \"!\"");
    let repo = library("diff_behavior", old, &new);
    let report = checked(&repo, 0);
    assert_eq!(report["required"], "1.2.4");
    let behavior = &report["behavior"];
    assert_eq!(behavior["breaking"], false);
    assert_eq!(behavior["counts"]["incomplete"], 1);
    assert_eq!(behavior["counts"]["changed"], 1);
    let changes = &behavior["functions"];
    assert_eq!(changes[0]["reason"], "outside-fragment");
    assert_eq!(changes[1]["reason"], "body");
    assert_eq!(changes[1]["counterexample"]["arguments"]["n"], "100");
    let text = printed(&repo.run("", &["diff", "--prove"]));
    assert!(text.contains("CHANGED  Lib.price"), "{text}");
    assert!(text.contains("n = 100"), "{text}");
    assert!(text.contains("INCOMPLETE  Lib.label"), "{text}");
}

#[test]
fn a_private_contract_is_not_a_release_promise() {
    let old = "module Lib exposing (price)

price : Int -> Int
let price n = n

internal : Int -> Int
let internal n
where
  require (n < 10)
= n
";
    let repo = library("diff_private", old, &old.replace("n < 10", "n < 9"));
    let report = checked(&repo, 0);
    assert_eq!(report["bump"], "PATCH");
    assert_eq!(report["behavior"]["selected"], 1);
    assert_eq!(report["behavior"]["counts"]["unchanged"], 1);
    assert_eq!(report["behavior"]["outcome"], "preserved");
}
