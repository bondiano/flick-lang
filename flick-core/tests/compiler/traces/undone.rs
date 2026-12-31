//! A decision that the program could not keep: it met the state that another
//! writer had changed, or its store failed.

use serde_json::{Value, json};

use super::{end, event, hidden, outcome, refused, run, sent, text, took, verdicts};

fn undone(after: usize, input: &Value, decided: &Value) -> Value {
    json!({ "_tag": "Undone", "_0": {
        "after": after, "input": input, "decided": decided, "why": "another one was first",
    } })
}

/// The run with these lines after line `at`, from 1.
fn between(at: usize, more: &[Value]) -> String {
    let mut lines = run();
    lines.pop();
    let count = lines.len() - 1 + more.len();
    lines.splice(at..at, more.iter().cloned());
    lines.push(end(10, count));
    text(&lines)
}

#[test]
fn a_decision_that_was_not_kept_is_checked_where_it_was_made_and_changes_nothing() {
    let publishing = took("Publishing", 2, &["Audit", "Commit 2"]);
    let publish = event("Publish");
    let found = verdicts(&[
        (
            "the next writer was first",
            // the turn that was kept is a line earlier than this one
            between(5, &[undone(3, &publish, &publishing)]),
        ),
        (
            "the store failed, and then took it",
            between(4, &vec![undone(3, &publish, &publishing); 2]),
        ),
        (
            "an outcome that comes again",
            between(
                6,
                &[undone(
                    4,
                    &outcome("a1", "CommitRejected"),
                    &took("Sealed", 2, &[]),
                )],
            ),
        ),
        (
            "a refusal",
            between(5, &[undone(4, &event("Seal"), &refused("Unhandled"))]),
        ),
        (
            "other commands",
            between(
                5,
                &[undone(3, &publish, &took("Publishing", 2, &["Commit 2"]))],
            ),
        ),
        (
            "decided on the state of another turn",
            between(5, &[undone(4, &publish, &publishing)]),
        ),
        (
            "after a turn that is to come",
            between(4, &[undone(4, &publish, &publishing)]),
        ),
        ("an input left out", {
            let event = json!({ "_tag": "Event", "_0": hidden() });
            between(4, &[undone(3, &event, &publishing)])
        }),
        (
            "runs a command of it",
            between(4, &[undone(3, &publish, &publishing), sent(4, 2, "a0")]),
        ),
    ]);
    insta::assert_snapshot!(found);
}
