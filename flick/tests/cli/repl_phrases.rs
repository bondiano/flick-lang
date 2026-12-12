//! Phrase kinds that span several phrases on the VM engine: functors and
//! module aliases, classes and their instances.

use std::path::Path;
use std::process::{Command, Output, Stdio};

fn run_evals(phrases: &[&str]) -> Output {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
    cmd.arg("repl")
        .current_dir(&repo)
        .env("PATH", "")
        .env("NO_COLOR", "1");
    for phrase in phrases {
        cmd.args(["--eval", phrase]);
    }
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    cmd.output().expect("run flick repl")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// A functor declared in one phrase applies in a later one, and an unknown
/// functor is reported once, on its own name, without generated module names.
#[test]
fn a_functor_applies_across_phrases_and_an_unknown_one_reports_once() {
    // `identity` is std's, in its module `Std.Base`
    let ok = run_evals(&[
        "import Std.Base",
        "type module Identity =\n  identity : forall a. a -> a\n",
        "type module Wrapper =\n  label : String -> String\n",
        "module Make(K : Identity) : Wrapper =\n  label : String -> String\n  let label name = \"wrapped(\" ++ K.identity name ++ \")\"\n",
        "module Wrapped = Make(Std.Base)",
        "Wrapped.label \"a\"",
    ]);
    let (out, err) = (text(&ok.stdout), text(&ok.stderr));
    assert!(ok.status.success(), "stdout={out}\nstderr={err}");
    assert!(out.contains("\"wrapped(a)\" : String"), "{out}");

    let bad = run_evals(&["module Wrapped = Nope(Prelude)"]);
    assert_eq!(bad.status.code(), Some(1));
    let err = text(&bad.stderr);
    assert_eq!(err.matches("FLICK-R003").count(), 1, "{err}");
    assert!(err.contains("unknown module `Nope`"), "{err}");
    assert!(!err.contains("Repl.P") && !err.contains("Repl/P"), "{err}");
}

/// A class method signature has no code of its own; the instance carries it.
#[test]
fn a_class_and_its_instance_from_one_phrase_serve_later_calls() {
    let ok = run_evals(&[
        "type Shape = Circle Float | Square Float",
        "class Area a =\n  area : a -> Float\n\ninstance Area Shape =\n  let area s =\n    match s with\n    | Circle r -> 3.0 * r * r\n    | Square w -> w * w\n",
        "area (Square 2.0)",
    ]);
    let (out, err) = (text(&ok.stdout), text(&ok.stderr));
    assert!(ok.status.success(), "stdout={out}\nstderr={err}");
    assert!(out.contains("4.0 : Float"), "{out}");
}
