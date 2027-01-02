//! `flick spec verify --backend proof`: what holds in every run, and what to
//! say where there is no proof.

use std::fs;
use std::path::PathBuf;

use super::spec_policy::{described, spec};
use crate::common::project;

const MACHINE: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Upload {
  data { used : Int; left : Int; name : String }
  initial Open { used = 0; left = 1000; name = \"\" }

  event
    | Append { size : Int }
    | Rename { name : String }
    | Finish

  command | Store Int

  state Open | Done

  on Open + Append { size } when size > 0 && size <= data.left
    -> stay { used = data.used + size; left = data.left - size } emit Store size
  on Open + Rename { name } -> stay { name }
  on Open + Finish -> Done
  otherwise reject
}
";

const RULES: &str = "module App.Rules exposing (..)

import App.Upload as Upload
import Machine.Spec exposing (plugin spec)

spec Rules for Upload {
  invariant \"within the budget\" on state = state.used <= 1000

  invariant \"all bytes are counted\" on state = state.used + state.left == 1000

  invariant \"nothing below zero\" on state = state.used >= 0 && state.left >= 0

  invariant \"done is the end\" on before, event, after, commands =
    before.phase != Upload.Done || after.phase == Upload.Done
}
";

const PROOF: [&str; 3] = ["verify", "--backend", "proof"];

const MANIFEST: &str = "schema-version = 1

[project]
kind = \"lib\"

[dependencies]
std = \"0.5.0\"
machine = \"0.5.0\"
";

fn upload(name: &str, machine: &str, rules: &str) -> PathBuf {
    let files = [
        ("flick.toml", MANIFEST),
        ("src/App/Upload.fl", machine),
        ("src/App/Rules.fl", rules),
    ];
    project(name, &files)
}

/// The text with another part, which has to be there once.
fn changed(text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1, "{from}");
    text.replace(from, to)
}

#[test]
fn a_proof_is_of_all_runs_and_is_made_again() {
    let dir = upload("spec-proof", MACHINE, RULES);
    let [said, _] = spec(&dir, &[&PROOF[..], &["--require", "finite"]].concat(), 0);
    for part in [
        "  proved    within the budget\n",
        "  proved    done is the end\n",
        "  proved together, for runs of any length and all values of the types\n",
        "4 passed, 0 failed",
    ] {
        assert!(said.contains(part), "{part}: {said}");
    }
    // a search without values to try knows nothing of them
    let [said, _] = spec(&dir, &["verify"], 1);
    assert!(said.contains("0 passed, 4 failed"), "{said}");

    let [file, _] = spec(&dir, &[&PROOF[..], &["--json"]].concat(), 0);
    described(&file);
    assert_eq!(file.matches("\"inductive\"").count(), 4, "{file}");
    fs::write(dir.join("found.json"), &file).expect("write");
    let [said, _] = spec(&dir, &["replay", "found.json"], 0);
    assert!(said.contains("4 the same, 0 not"), "{said}");

    // the file is of the guard that was there
    let open = changed(MACHINE, " && size <= data.left", "");
    fs::write(dir.join("src/App/Upload.fl"), open).expect("write");
    let [said, _] = spec(&dir, &["replay", "found.json"], 1);
    assert!(said.contains("the machine"), "{said}");
    assert!(said.contains("0 the same, 4 not"), "{said}");
}

/// A step that breaks a condition is a reason for no proof. Only a run that
/// comes there is one against the machine.
#[test]
fn a_step_that_no_run_makes_is_not_a_violation() {
    // without it the prover starts where both numbers are large
    let lemma =
        "  invariant \"all bytes are counted\" on state = state.used + state.left == 1000\n\n";
    let dir = upload("spec-proof-step", MACHINE, &changed(RULES, lemma, ""));
    let [said, _] = spec(&dir, &PROOF, 1);
    let sum = "  unproved  within the budget\n        src/App/Upload.fl:18:";
    assert!(said.contains(sum), "{said}");
    assert!(
        said.contains("It is not known whether a run comes"),
        "{said}"
    );
    assert!(!said.contains("FAIL"), "{said}");

    // the guard lets too much in, and there is a run that shows it
    let guard = changed(MACHINE, "size <= data.left", "size <= 1000");
    let tried = "for Upload {\n  explore bounded {\n    event_domain Append.size = [600]\n  }\n\n";
    let rules = changed(RULES, "for Upload {\n", tried);
    let dir = upload("spec-proof-run", &guard, &rules);
    let [said, _] = spec(&dir, &PROOF, 1);
    for part in [
        "  FAIL      within the budget\n",
        "        2. Append { size = 600 }: ",
        "  unproved  done is the end\n        no proof: it follows only with `",
    ] {
        assert!(said.contains(part), "{part}: {said}");
    }
    let [file, _] = spec(&dir, &[&PROOF[..], &["--json"]].concat(), 1);
    described(&file);
    fs::write(dir.join("found.json"), &file).expect("write");
    let [said, _] = spec(&dir, &["replay", "found.json"], 1);
    assert!(said.contains("4 the same, 0 not"), "{said}");
}
