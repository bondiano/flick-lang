//! What `flick spec` needs to pass, and the files it writes for other tools.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use flick_explore::Report;
use serde_json::Value;

use super::agent_json::{mismatch, published};
use crate::common::{example, flick_in};

/// What a run writes to stdout and to stderr.
pub fn spec(dir: &Path, args: &[&str], code: i32) -> [String; 2] {
    let out = flick_in(dir, &[&["spec"], args].concat());
    let texts = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text).into_owned());
    assert_eq!(out.status.code(), Some(code), "{args:?}: {texts:?}");
    texts
}

/// Every kind of evidence in version 1. A reader has to take them as long as it
/// reads that version, so a file changes only when it gets another one.
const ALL: [&str; 4] = [
    include_str!("evidence-v1.json"),
    include_str!("evidence-v1-charts.json"),
    include_str!("evidence-v1-proofs.json"),
    include_str!("evidence-v1-theorem.json"),
];

pub fn described(file: &str) {
    let schema = published("evidence-v1.json");
    let file: Value = serde_json::from_str(file).expect("JSON");
    assert_eq!(mismatch(&schema, &schema, &file, "$"), None);
}

#[test]
fn the_schema_of_evidence_describes_every_kind() {
    let mut kinds = BTreeSet::new();
    for file in ALL {
        described(file);
        let read = Report::read(file).expect("a file of this version");
        let file: Value = serde_json::from_str(file).expect("JSON");
        assert_eq!(serde_json::to_value(read).expect("JSON"), file);
        let records = file["records"].as_array().expect("records").iter();
        kinds.extend(records.map(|r| r["evidence"]["kind"].to_string()));
    }

    let schema = published("evidence-v1.json");
    let known = schema["$defs"]["evidence"]["oneOf"].as_array();
    let known = known.expect("kinds").iter();
    let known: BTreeSet<_> = known
        .map(|kind| &kind["properties"]["kind"]["const"])
        .map(Value::to_string)
        .collect();
    assert_eq!(kinds, known);
}

#[test]
fn a_policy_says_what_each_condition_needs() {
    let dir = example("verified-upload", "examples/verified-upload-policy");
    let policy = |text: &str| fs::write(dir.join("other.toml"), text).expect("write");
    let verify = ["verify", "UploadSafety", "--policy"];
    let with = |file: &'static str| [&verify[..], &[file]].concat();
    let [good, _] = spec(&dir, &with("spec-policy.toml"), 0);
    assert!(good.contains("3 passed, 0 failed"), "{good}");

    // a smaller search, a condition that is not there, one of another spec
    policy(
        "[UploadSafety]\nresolution = { require = \"finite\", states = 27 }\ngone = \"bounded\"\n\n[SilentStore]\nresolution = \"finite\"\n",
    );
    let [said, _] = spec(&dir, &with("other.toml"), 1);
    for part in [
        "verified  resolution\n        27 states are required, not 26\n",
        "missing   SilentStore: resolution\nmissing   UploadSafety in Shop.Rules: gone\n",
        "2 passed, 3 failed",
    ] {
        assert!(said.contains(part), "{part}: {said}");
    }
    let [file, why] = spec(&dir, &[&with("other.toml")[..], &["--json"]].concat(), 1);
    described(&file);
    assert!(
        why.contains("UploadSafety in Shop.Rules: gone: not checked"),
        "{why}"
    );

    for (text, said) in [
        ("", "`other.toml` names no condition"),
        ("[UploadSafety]\nresolution = \"proved\"\n", "line 2"),
        ("[UploadSafety]\nresolution = { states = 3 }\n", "line 2"),
    ] {
        policy(text);
        let [_, why] = spec(&dir, &with("other.toml"), 2);
        assert!(why.contains(said), "{text}: {why}");
    }
}

#[test]
fn a_policy_is_for_each_spec_of_a_name_or_for_one() {
    let dir = example("verified-upload", "examples/verified-upload-names");
    let other = "module Shop.Other exposing (UploadSafety)

import Machine.Spec exposing (plugin spec)
import Shop.Client as Client
import Shop.Upload as Upload

spec UploadSafety for Upload {
  adapter Client.volatile
}
";
    fs::write(dir.join("src/Shop/Other.fl"), other).expect("write");
    let verify = ["verify", "UploadSafety", "--policy", "spec-policy.toml"];
    let [said, _] = spec(&dir, &verify, 1);
    let missing = "missing   UploadSafety in Shop.Other: resolution\n";
    assert!(said.contains(missing), "{said}");
    assert!(!said.contains("in Shop.Rules: resolution"), "{said}");

    let policy = dir.join("spec-policy.toml");
    let text = fs::read_to_string(&policy).expect("read");
    let one = text.replace("[UploadSafety]", "[\"Shop.Rules.UploadSafety\"]");
    assert_ne!(one, text);
    fs::write(&policy, one).expect("write");
    spec(&dir, &verify, 0);
}

#[test]
fn a_violation_that_is_still_there_does_not_pass() {
    let dir = example("verified-upload", "examples/verified-upload-replay");
    let keep = |names: &[&str], code| {
        let [file, _] = spec(&dir, &[&["verify", "--json"], names].concat(), code);
        described(&file);
        fs::write(dir.join("found.json"), file).expect("write");
    };
    keep(&["FaultyClient"], 1);
    let replay = ["replay", "found.json"];
    let [said, _] = spec(&dir, &replay, 1);
    let row = "same  FaultyClient: one outstanding commit\n      `counterexample` does not pass\n";
    assert!(said.contains(row), "{said}");
    assert!(said.contains("2 the same, 0 not; 1 not enough"), "{said}");

    keep(&["UploadSafety"], 0);
    spec(&dir, &replay, 0);
    let policy = ["--policy", "spec-policy.toml"];
    spec(&dir, &[&replay[..], &policy].concat(), 0);
    // the file says nothing of a condition that the policy requires
    let text = fs::read_to_string(dir.join("found.json")).expect("read");
    let mut file: Value = serde_json::from_str(&text).expect("JSON");
    file["records"].as_array_mut().expect("records").remove(0);
    fs::write(dir.join("found.json"), file.to_string()).expect("write");
    let [said, _] = spec(&dir, &[&replay[..], &policy].concat(), 1);
    let none = "none  UploadSafety in Shop.Rules: one outstanding commit";
    assert!(said.contains(none), "{said}");
}

#[test]
fn nothing_is_not_what_was_asked_for() {
    let dir = example("verified-upload", "examples/verified-upload-none");
    let rules = "module Shop.Rules exposing (one)\n\none : Int\nlet one = 1\n";
    fs::write(dir.join("src/Shop/Rules.fl"), rules).expect("write");
    let none = "no specs: no module has a `spec` block";
    assert!(spec(&dir, &["verify"], 0)[0].contains(none));
    let finite = ["verify", "--require", "finite"];
    let [said, _] = spec(&dir, &finite, 1);
    assert!(said.contains(none), "{said}");
    assert!(said.contains("missing   any condition"), "{said}");
    let [_, why] = spec(&dir, &[&finite[..], &["--json"]].concat(), 1);
    assert!(why.contains("any condition: not checked"), "{why}");
}

/// No step has the first state, so the file and the report tell it.
#[test]
fn a_first_state_that_breaks_a_condition_is_shown() {
    let dir = example("verified-upload", "examples/verified-upload-first");
    let rules = dir.join("src/Shop/Rules.fl");
    let text = fs::read_to_string(&rules).expect("read");
    fs::write(
        &rules,
        text.replace("pending_count <= 1", "pending_count >= 1"),
    )
    .expect("write");
    let [said, _] = spec(&dir, &["verify", "UploadSafety"], 1);
    let why = "does not hold in the first state `Sealed { ";
    assert!(said.contains(why), "{said}");

    let [file, _] = spec(&dir, &["verify", "UploadSafety", "--json"], 1);
    described(&file);
    let replay = |file: &str| {
        fs::write(dir.join("found.json"), file).expect("write");
        let [said, _] = spec(&dir, &["replay", "found.json"], 1);
        said
    };
    let same = "same  UploadSafety: one outstanding commit\n";
    assert!(replay(&file).contains(same), "{file}");
    let mut other: Value = serde_json::from_str(&file).expect("JSON");
    other["records"][0]["evidence"]["start"]["state"] = "0".repeat(64).into();
    let said = replay(&other.to_string());
    assert!(!said.contains(same), "{said}");
}
