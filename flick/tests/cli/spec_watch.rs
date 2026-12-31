//! The uploads of `examples/watched-upload`, followed over HTTP while they run.
//! What a reader puts together is the record that `flick spec trace` checks,
//! the same from every target and from a release build.

#![cfg(feature = "vm")]

use std::collections::BTreeMap;
use std::io::{BufRead as _, BufReader};
use std::path::Path;
use std::process::Child;
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use super::spec_policy::described;
use super::spec_trace::{check, digest};
use super::vm_http::{ask, command};
use crate::common::{example, flick_in};

/// Ends the program with the test, whatever comes of it.
struct Program {
    child: Child,
    address: String,
    target: String,
}

impl Drop for Program {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Program {
    fn start(dir: &Path, target: &str, digest: &str) -> Self {
        let mut child = command(dir, target, "main")
            .env("UPLOAD_DIGEST", digest)
            .env("WATCH_KEY", "opens")
            .env("PAUSE", "50")
            .spawn()
            .expect("start the uploads");
        let mut said = String::new();
        BufReader::new(child.stdout.take().expect("stdout"))
            .read_line(&mut said)
            .expect("a line");
        let address = said
            .trim()
            .strip_prefix("Follow the uploads at http://")
            .and_then(|at| at.strip_suffix("/machines"))
            .unwrap_or_else(|| panic!("{target}: {said:?}"))
            .to_owned();
        let target = target.to_owned();
        Program {
            child,
            address,
            target,
        }
    }

    fn asked(&self, question: &Value) -> Value {
        let answer = ask(
            &self.address,
            "POST",
            "/machines",
            "",
            &question.to_string(),
        );
        serde_json::from_str(&answer.body).unwrap_or_else(|_| panic!("{answer:?}"))
    }

    /// The records of the first two uploads, which run at the same time.
    fn records(&self) -> BTreeMap<String, String> {
        let limit = Instant::now() + Duration::from_secs(60);
        let (mut run, mut after) = (Value::Null, Value::from(0));
        let mut files: BTreeMap<u64, String> = BTreeMap::new();
        loop {
            let answer = self.asked(&json!({ "key": "opens", "run": run, "after": after }));
            assert_eq!(answer["_tag"], "Here", "{answer}");
            let page = &answer["_0"];
            run = page["run"].clone();
            let machines = page["machines"].as_array().expect("machines");
            for one in machines {
                let start = one["start"].as_str().expect("a first line");
                files
                    .entry(one["id"].as_u64().expect("a number"))
                    .or_insert_with(|| format!("{start}\n"));
            }
            for line in page["lines"].as_array().expect("lines") {
                let file = files.get_mut(&line["id"].as_u64().expect("a number"));
                let text = line["text"].as_str().expect("a text");
                // one that has made room for others is not in the list
                if let Some(file) = file {
                    file.push_str(text);
                    file.push('\n');
                }
                after = line["at"].clone();
            }
            let first = |name: &str| {
                (machines.iter().find(|one| one["name"] == name))
                    .unwrap_or_else(|| panic!("{}: no {name} in {page}", self.target))
            };
            let (cat, dog) = (first("cat-1"), first("dog-1"));
            if [cat, dog].iter().all(|one| one["ended"] == true) && after == page["last"] {
                return [("cat", cat), ("dog", dog)]
                    .map(|(name, one)| {
                        let id = one["id"].as_u64().expect("a number");
                        (name.to_owned(), files[&id].clone())
                    })
                    .into();
            }
            assert!(Instant::now() < limit, "the uploads do not end: {page}");
            thread::sleep(Duration::from_millis(50));
        }
    }
}

fn build(dir: &Path, target: &str, args: &[&str]) {
    let out = format!("dist/{target}");
    let args = [&["build", "--target", target, "--out-dir", &out], args].concat();
    let out = flick_in(dir, &args);
    assert!(out.status.success(), "{args:?}: {out:?}");
}

#[test]
fn a_program_is_followed_while_it_runs() {
    let dir = example("watched-upload", "examples/watched-upload");
    build(&dir, "vm", &[]);
    let program = Program::start(&dir, "vm", &digest(&dir, "Shop.Upload"));

    let closed = json!({ "_tag": "Closed" });
    let wrong = json!({ "key": "guess", "run": null, "after": 0 });
    assert_eq!(program.asked(&wrong), closed);
    assert_eq!(program.asked(&json!("no question"))["_tag"], "Unread");

    for (name, record) in program.records() {
        let told = check(&dir, &record, &[], 0);
        assert!(told.contains("conforms  run.trace"), "{name}: {told}");
        // the second of two that decided on the same state
        assert!(told.contains("1 decision not kept"), "{name}: {told}");
        assert!(told.contains("1 late"), "{name}: {told}");
        let own = format!("\"attempt\":\"{name}-1-2\"");
        assert!(record.contains(&own), "{name}: {record}");
        described(&check(&dir, &record, &["--json"], 0));
    }
}

#[test]
#[ignore = "needs Node and Go; run `just e2e-tests`"]
fn every_target_and_a_release_build_tell_the_same() {
    let dir = example("watched-upload", "examples/watched-upload-targets");
    let digest = digest(&dir, "Shop.Upload");
    let records = |target: &str, args: &[&str]| {
        build(&dir, target, args);
        Program::start(&dir, target, &digest).records()
    };
    let first = records("vm", &[]);
    for target in ["js", "go"] {
        for args in [&[][..], &["--profile", "release"]] {
            assert_eq!(records(target, args), first, "{target} {args:?}");
        }
    }
}
