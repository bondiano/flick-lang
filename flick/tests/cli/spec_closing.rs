//! The close of a `scope` in `examples/closing-scope`: what it keeps, what it
//! needs to come to its end, and real closes held against its machine.

#![cfg(feature = "vm")]

use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

use serde_json::Value;

use super::spec_policy::described;
use super::spec_trace::{check, digest};
use crate::common::{example, flick_in, project};

/// The trace of a runtime as a record for `flick spec trace`.
fn recorded(dir: &Path, digest: &str, trace: &str) -> String {
    fs::write(dir.join("close.jsonl"), trace).expect("write");
    let run = ["run", "--target", "vm", "--", digest, "test", "close.jsonl"];
    let out = flick_in(dir, &run);
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).expect("a text")
}

/// `trace` with `line` before the line `next`.
fn moved(trace: &str, line: &str, next: &str) -> String {
    let (line, next) = (format!("{line}\n"), format!("{next}\n"));
    assert!(trace.contains(&line) && trace.contains(&next), "{trace}");
    (trace.replace(&line, "")).replace(&next, &format!("{line}{next}"))
}

#[test]
fn a_close_ends_as_long_as_every_promise_is_kept() {
    let dir = example("closing-scope", "examples/closing-scope");
    let out = flick_in(&dir, &["spec", "verify", "--json"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let file = String::from_utf8(out.stdout).expect("a text");
    described(&file);
    let file: Value = serde_json::from_str(&file).expect("a file");
    let found: Vec<String> = (file["records"].as_array().expect("records").iter())
        .map(|one| {
            let (evidence, asked) = (&one["evidence"], &one["claim"]["property"]);
            let [spec, name, kind] = [&asked["spec"], &asked["name"], &evidence["kind"]]
                .map(|v| v.as_str().expect("a word"));
            let steps = evidence["steps"].as_array().map_or(0, Vec::len);
            let again = &evidence["again"];
            let again = again
                .as_u64()
                .map_or(String::new(), |at| format!(", again from {at}"));
            format!("{spec}: {name}: {kind} {steps}{again}")
        })
        .filter(|line| !line.contains("no deadlock: finite-graph"))
        .collect();
    insta::assert_snapshot!(found.join("\n"));
}

#[test]
fn a_recorded_close_is_held_against_the_contract() {
    let dir = example("closing-scope", "examples/closing-scope-traces");
    let digest = digest(&dir, "Scope.Owner");
    let trace =
        |name: &str| fs::read_to_string(dir.join(format!("traces/{name}.jsonl"))).expect("a trace");
    for name in ["js", "effect", "go"] {
        let said = check(&dir, &recorded(&dir, &digest, &trace(name)), &[], 0);
        assert!(said.contains("conforms  run.trace"), "{name}: {said}");
    }

    let js = trace("js");
    let finalize = r#"{"e":"phase","o":2,"c":"C5"}"#;
    let (call, hook) = (
        r#"{"e":"settle","o":2,"t":6}"#,
        r#"{"e":"hooked","o":2,"h":2}"#,
    );
    let ran = |n: u8| format!(r#"{{"e":"run","o":2,"i":{n}}}"#);
    for (why, changed, rule) in [
        ("a call", moved(&js, finalize, call), "Settling+Finalize"),
        ("a hook", moved(&js, finalize, hook), "Settling+Finalize"),
        ("the order", moved(&js, &ran(1), &ran(2)), "+RunFinalizer"),
    ] {
        let said = check(&dir, &recorded(&dir, &digest, &changed), &[], 1);
        assert!(said.contains(rule), "{why}: {said}");
        assert!(said.contains("rejected as `GuardFailed`"), "{why}: {said}");
    }

    // what the trace does not say is never called whole
    let (cut, _) = js.split_once(r#"{"e":"exit""#).expect("the end");
    let third = r#"{"e":"spawn","o":2,"f":99}"#;
    let phase = r#"{"e":"phase","o":2,"c":"C0"}"#;
    let more = js.replace(phase, &format!("{third}\n{phase}"));
    for (changed, why) in [(cut, "the file has no end"), (&more, "a third child")] {
        let said = check(&dir, &recorded(&dir, &digest, changed), &[], 1);
        assert!(said.contains("partial   run.trace"), "{said}");
        assert!(said.contains(why), "{said}");
    }
}

/// The program whose traces the example keeps, run anew: the contract holds
/// the runtimes as they are, and not only the files.
#[test]
#[ignore = "needs Node and Go; run `just e2e-tests`"]
fn every_runtime_closes_by_the_contract() {
    macro_rules! case {
        ($file:literal) => {
            include_str!(concat!("../../../tests/run/runtime/", $file))
        };
    }
    let manifest = "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\n\
        [dependencies]\nstd = \"0.5.0\"\n\n[tools]\n\"flick/go\" = [\"go\"]\n";
    let program = project(
        "examples/closing-scope-program",
        &[
            ("flick.toml", manifest),
            ("src/App/Main.fl", case!("close_in_order.fl")),
            ("src/App/calls.mjs", case!("calls.mjs")),
            ("src/App/calls.d.mts", case!("calls.d.mts")),
            ("src/App/calls.go", case!("calls.go")),
        ],
    );
    let dir = example("closing-scope", "examples/closing-scope-runs");
    let digest = digest(&dir, "Scope.Owner");
    for args in [
        &["--target", "js", "--runtime", "rt"][..],
        &["--target", "js", "--runtime", "effect"],
        &["--target", "go"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .arg("run")
            .args(args)
            .current_dir(&program)
            .env("FLICK_TRACE", program.join("close.jsonl"))
            .stdin(Stdio::null())
            .output()
            .expect("flick runs");
        assert!(out.status.success(), "{args:?}: {out:?}");
        assert_eq!(out.stdout, case!("close_in_order.stdout").as_bytes());
        let trace = fs::read_to_string(program.join("close.jsonl")).expect("a trace");
        let said = check(&dir, &recorded(&dir, &digest, &trace), &[], 0);
        assert!(said.contains("conforms  run.trace"), "{args:?}: {said}");
    }
}
