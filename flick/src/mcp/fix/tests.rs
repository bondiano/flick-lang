//! What only a test inside the process can do to a fix: change the disk
//! between the check and the write, or bring an error to another module or
//! another member of the workspace.

use std::sync::atomic::AtomicBool;
use std::{env, process};

use super::*;
use crate::lsp::canonical as real;
use crate::lsp::session::Session;

static GOING: AtomicBool = AtomicBool::new(false);

const LOW: &str = "module App.Low exposing (low, twice)\n\nimport List\n\nlow : Int\nlet low = 1\n\ntwice : List String -> List Int\nlet twice names = List.map (\\name -> String.length name) names\n";
const HIGH: &str = "module App.High exposing (high)\n\nimport App.Low exposing (low)\n\nhigh : Int\nlet high = low\n";

/// A session over `files` in a directory of their own.
fn session(name: &str, files: &[(&str, &str)]) -> (Session, Paths) {
    let dir = env::temp_dir().join(format!("flick-fix-{name}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("created");
    let root = real(&dir);
    for (path, text) in files {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("a parent")).expect("created");
        fs::write(path, text).expect("written");
    }
    let cwd = root.clone();
    (Session::new(root.clone()), Paths { root, cwd })
}

/// A project of `App.Low`, which `App.High` imports.
fn project(name: &str) -> (Session, Paths) {
    let manifest = format!(
        "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = \"{}\"\n\n[lint]\nshort-functions = \"require\"\n",
        flick_core::DEFAULT_STD_VERSION
    );
    let files = [
        ("flick.toml", manifest.as_str()),
        ("src/App/Low.fl", LOW),
        ("src/App/High.fl", HIGH),
    ];
    session(name, &files)
}

fn question<'a>(session: &'a mut Session, paths: &'a Paths) -> Question<'a> {
    Question {
        session,
        paths,
        cancelled: &GOING,
        read: Vec::new(),
    }
}

fn target(question: &mut Question<'_>) -> Target {
    let Ok(target) = question.module("src/App/Low.fl") else {
        panic!("the module is there");
    };
    target
}

#[test]
fn a_file_that_changed_during_the_fix_is_not_overwritten() {
    let (mut session, paths) = project("changed");
    let low = paths.root.join("src/App/Low.fl");
    let mut question = question(&mut session, &paths);
    let target = target(&mut question);
    let Ok(attempt) = question.attempt(&target) else {
        panic!("the fixes settle");
    };
    assert!(attempt.refusal.is_none() && attempt.text != LOW);
    let theirs = LOW.replace("low = 1", "low = 2");
    fs::write(&low, &theirs).expect("written");
    let done = question.finish(&target, attempt, false, false);
    assert_eq!(done.payload.result, Verdict::Refused);
    assert_eq!(done.payload.refusal.expect("why").reason, Reason::Changed);
    assert!(!done.payload.written && done.payload.diff.contains("String.length"));
    assert_eq!(fs::read_to_string(&low).expect("kept"), theirs);
    fs::remove_dir_all(&paths.root).expect("removed");
}

#[test]
fn an_error_in_a_module_that_uses_the_file_counts() {
    let (mut session, paths) = project("dependent");
    let low = paths.root.join("src/App/Low.fl");
    let mut question = question(&mut session, &paths);
    let target = target(&mut question);
    let mut with = |text: &str| {
        question.session.buffer(&low, Some(text));
        let snapshot = question.session.snapshot(&low, &GOING);
        [snapshot.expect("an analysis")]
    };
    let text = LOW.replace("low : Int\nlet low = 1", "low : String\nlet low = \"1\"");
    let (moved, broken) = (with(&LOW.replacen('\n', "\n\n", 1)), with(&text));
    let before = [target.snapshot];
    assert_eq!(question.new_error(&before, &moved), None);
    let error = question.new_error(&before, &broken).expect("an error");
    assert!(error.starts_with("src/App/High.fl:6:"), "{error}");
    // and it is listed as left, though it is in another file
    let left = left(&broken[0], &low);
    let mut others = left.iter().filter(|d| d.code != codes::T097);
    let file = others.next().and_then(|d| d.span).expect("a place").file;
    let high = paths.root.join("src/App/High.fl");
    assert_eq!(broken[0].file(&high), Some(file));
    assert!(others.next().is_none());
    // an error that was there is no new one, wherever it moved
    assert_eq!(question.new_error(&broken, &broken), None);
    fs::remove_dir_all(&paths.root).expect("removed");
}

#[test]
fn an_error_in_another_member_of_the_workspace_counts() {
    let member = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";
    let app = format!("{member}\n[dependencies]\nlib = {{ path = \"../lib\" }}\n");
    let shapes = "module Shapes exposing (size)\n\nsize : Int\nlet size = 1\n";
    let used = "module Use exposing (two)\n\nimport Shapes exposing (size)\n\ntwo : Int\nlet two = size + size\n";
    let files = [
        (
            "flick.toml",
            "schema-version = 1\n\n[workspace]\nmembers = [\"lib\", \"app\"]\n",
        ),
        ("lib/flick.toml", member),
        ("lib/src/Shapes.fl", shapes),
        ("app/flick.toml", &app),
        ("app/src/Use.fl", used),
    ];
    let (mut session, paths) = session("workspace", &files);
    let path = paths.root.join("lib/src/Shapes.fl");
    let members = session.dependents(&path);
    assert_eq!(members, [paths.root.join("app/flick.toml")]);
    let mut question = question(&mut session, &paths);
    let mut with = |text: &str| {
        question.session.buffer(&path, Some(text));
        let own = question.session.snapshot(&path, &GOING);
        let all = question.with_members(&own.expect("an analysis"), &members);
        all.unwrap_or_else(|_| panic!("nobody cancels"))
    };
    let (before, after) = (
        with(shapes),
        with(&shapes.replace("Int\nlet size = 1", "String\nlet size = \"1\"")),
    );
    assert_eq!(question.new_error(&before, &before), None);
    let error = question.new_error(&before, &after).expect("an error");
    assert!(error.starts_with("app/src/Use.fl:6:"), "{error}");
    fs::remove_dir_all(&paths.root).expect("removed");
}
