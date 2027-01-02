//! `flick spec trace` on the record of a program that runs: the uploader of
//! `examples/traced-upload`, which has rules of its own.

use std::fs;
use std::path::Path;

use serde_json::Value;

use super::spec_policy::described;
use crate::common::{example, flick_in};

/// What the program prints when it is told the digest of the machine.
pub fn record(dir: &Path, digest: &str) -> String {
    let out = flick_in(dir, &["run", "--target", "vm", "--", digest]);
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).expect("a text")
}

pub fn digest(dir: &Path, module: &str) -> String {
    let out = flick_in(dir, &["inspect", "--emit", "machine", module]);
    let machine: Value = serde_json::from_slice(&out.stdout).expect("a description");
    machine["digest"].as_str().expect("a digest").to_owned()
}

pub fn check(dir: &Path, text: &str, args: &[&str], code: i32) -> String {
    fs::write(dir.join("run.trace"), text).expect("write");
    let args = [&["spec", "trace", "run.trace"], args].concat();
    let out = flick_in(dir, &args);
    let [said, err] = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text));
    assert_eq!(out.status.code(), Some(code), "{said}{err}");
    format!("{said}{err}")
}

#[test]
fn a_recorded_run_is_checked_against_the_machine() {
    let dir = example("traced-upload", "examples/traced-upload");
    let run = record(&dir, &digest(&dir, "Shop.Upload"));

    let good = check(&dir, &run, &[], 0);
    assert!(good.contains("conforms  run.trace"), "{good}");
    let said = "10 turns, 3 rejected; 4 commands, 4 sent; 1 late";
    assert!(good.contains(said), "{good}");

    let more = run.replace("Append { count = 3 }", "Append { count = 2 }");
    assert_ne!(more, run);
    insta::assert_snapshot!(check(&dir, &more, &[], 1));

    let (cut, _) = run.trim_end().rsplit_once('\n').expect("lines");
    let partial = check(&dir, cut, &[], 1);
    assert!(partial.contains("the file has no end"), "{partial}");

    let old = check(&dir, &record(&dir, "before"), &[], 1);
    assert!(old.contains("stale     run.trace"), "{old}");
    let old = check(&dir, &record(&dir, "before"), &["--json"], 1);
    assert!(old.contains("\"kind\": \"inconclusive\""), "{old}");

    let nothing = check(&dir, "", &[], 2);
    assert!(nothing.contains("the file is empty"), "{nothing}");
}

#[test]
fn the_check_of_a_run_is_evidence_that_can_be_repeated() {
    let dir = example("traced-upload", "examples/traced-upload-again");
    let run = record(&dir, &digest(&dir, "Shop.Upload"));
    let kept = check(&dir, &run, &["--json"], 0);
    described(&kept);
    fs::write(dir.join("run.json"), kept).expect("write");
    let replay = || flick_in(&dir, &["spec", "replay", "run.json"]);
    let same = replay();
    assert!(same.status.success(), "{same:?}");

    // a run does not stand for a spec
    let file = fs::read_to_string(dir.join("run.json")).expect("read");
    let posed = file.replace("\"spec\": \"State\"", "\"spec\": \"UploadRules\"");
    assert_ne!(posed, file);
    fs::write(dir.join("run.json"), posed).expect("write");
    let out = replay();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(
        said.contains("the run is of `State` in Shop.Upload"),
        "{said}"
    );
    fs::write(dir.join("run.json"), file).expect("write");

    fs::write(dir.join("run.trace"), run.replace("rename-1", "rename-9")).expect("write");
    let other = replay();
    assert_eq!(other.status.code(), Some(1), "{other:?}");
    let said = String::from_utf8_lossy(&other.stdout);
    let why = "the file is not the one that was checked";
    assert!(said.contains(why), "{said}");
}
