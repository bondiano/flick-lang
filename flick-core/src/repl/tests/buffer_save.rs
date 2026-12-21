//! Saving a module buffer into a session without a project, as the browser
//! REPL's source pane does: a save that checks is the next accepted
//! revision, which phrases and watches see; one that does not leaves the
//! session as it was.

use std::path::Path;

use crate::diagnostics::Severity;
use crate::repl::{CheckedBuffer, SaveRefusal, Session};

const SCRATCH: &str = "/repl/Scratch.fl";
const PRICE: &str = "module Scratch exposing (price)\n\nprice : Int -> Int\nlet price x = x * 2\n";

fn browser_session() -> Session {
    let mut session = Session::with_target("vm");
    session.use_package_picker();
    session
}

fn refused_errors(refusal: SaveRefusal) -> CheckedBuffer {
    match refusal {
        SaveRefusal::Errors(checked) => checked,
        other @ SaveRefusal::Incompatible { .. } => panic!("expected errors, got {other:?}"),
    }
}

fn errors(checked: &CheckedBuffer) -> Vec<String> {
    (checked.diagnostics.iter())
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("{} {}", d.code, d.message))
        .collect()
}

#[test]
fn a_save_that_checks_is_the_next_revision_phrases_import() {
    let mut session = browser_session();
    let saved = session
        .save_buffer(Path::new(SCRATCH), PRICE)
        .expect("saved");
    assert_eq!(saved.module, "Scratch");
    assert_eq!(saved.revision.to_string(), "rev 1");
    session.enter("import Scratch").expect("import");
    let accepted = session
        .enter("let quoted = Scratch.price 21")
        .expect("phrase");
    // the phrase's program carries the module's code to the VM
    let modules = &accepted.compilation.modules;
    assert!(modules.iter().any(|m| m.name == "Scratch"));
    let views = session
        .check_watch_views(&["Scratch.price 21"])
        .expect("watch checks");
    assert_eq!(views.watches[0].signature.as_deref(), Some("Int"));

    let doubled = PRICE.replace("x * 2", "x * 3");
    let saved = session
        .save_buffer(Path::new(SCRATCH), &doubled)
        .expect("saved again");
    assert_eq!(saved.revision.to_string(), "rev 2");
}

#[test]
fn a_save_that_does_not_check_leaves_the_accepted_revision() {
    let mut session = browser_session();
    session
        .save_buffer(Path::new(SCRATCH), PRICE)
        .expect("saved");
    let broken = PRICE.replace("x * 2", "x * \"two\"");
    let refused = refused_errors(
        session
            .save_buffer(Path::new(SCRATCH), &broken)
            .expect_err("refused"),
    );
    assert_eq!(refused.revision.to_string(), "rev 1");
    assert!(!errors(&refused).is_empty(), "{refused:?}");
    session.enter("import Scratch").expect("import");
    let views = session
        .check_watch_views(&["Scratch.price 21"])
        .expect("the accepted text");
    assert_eq!(views.watches[0].signature.as_deref(), Some("Int"));

    let renamed = PRICE.replace("module Scratch", "module Other");
    let refused = refused_errors(
        session
            .save_buffer(Path::new(SCRATCH), &renamed)
            .expect_err("renamed"),
    );
    assert!(!errors(&refused).is_empty(), "{refused:?}");
}

#[test]
fn a_save_that_breaks_a_phrase_is_refused_with_the_reload_report() {
    let mut session = browser_session();
    let with_helper = format!("{PRICE}\ntwice : Int -> Int\nlet twice x = x + x\n")
        .replace("exposing (price)", "exposing (..)");
    session
        .save_buffer(Path::new(SCRATCH), &with_helper)
        .expect("saved");
    session.enter("import Scratch").expect("import");
    session
        .enter("let quoted = Scratch.price 21")
        .expect("phrase");

    // a new type for a name a phrase uses cannot be swapped in place
    let retyped = with_helper.replace(
        "price : Int -> Int\nlet price x = x * 2",
        "price : Int -> String\nlet price x = Int.to_string x",
    );
    let refused = session.save_buffer(Path::new(SCRATCH), &retyped);
    let Err(SaveRefusal::Incompatible { revision, report }) = refused else {
        panic!("expected the reload report, got {refused:?}");
    };
    assert_eq!(revision.to_string(), "rev 1");
    assert!(report.contains("Scratch.price"), "{report}");
    assert!(report.contains("let quoted = Scratch.price 21"), "{report}");
    let views = session
        .check_watch_views(&["Scratch.price 21"])
        .expect("the accepted text");
    assert_eq!(views.watches[0].signature.as_deref(), Some("Int"));

    // the same change with no phrase using the module is accepted
    let mut fresh = browser_session();
    fresh
        .save_buffer(Path::new(SCRATCH), &with_helper)
        .expect("saved");
    let saved = fresh
        .save_buffer(Path::new(SCRATCH), &retyped)
        .expect("nothing depends on it");
    assert_eq!(saved.revision.to_string(), "rev 2");
}
