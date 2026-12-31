//! Outcomes that come late, twice, or for one of two commands that are the
//! same to the rules.

use serde_json::{Value, json};

use super::{end, event, late, outcome, run, sent, shown, text, turn, verdicts_of};
use crate::specs::results;

pub const WORKER: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Worker {
  data { tries : Int; pending : Bool }
  initial Idle { tries = 0; pending = false }
  state Idle | Busy | Loading
  terminal Done
  event Go | Load | Skip | Save
  command Work | Fetch Int | Write
  completion Work = Worked | Failed
  completion Fetch = Part | Whole
  completion Write = Written
  on Idle + Go -> Busy emit Work
  on Busy + Worked -> Done
  on Busy + Failed -> stay { tries = data.tries + 1 } emit Work
  on Idle + Load -> Loading emit Fetch 1 emit Fetch 2
  on Loading + Part -> stay
  on Loading + Whole -> stay { tries = data.tries + 1 }
  on Loading + Skip -> Idle
  on Busy + Skip -> Idle
  on Idle + Save when not data.pending -> stay { pending = true } emit Write
  on Idle + Written when data.pending -> stay { pending = false }
  otherwise reject
}
";

/// What the machine took: the state it shows, whose `pending` is true when
/// the phase has a `*`, and the commands.
pub fn view(phase: &str, tries: i32) -> impl Fn(&[&str]) -> Value + use<> {
    let (pending, phase) = (phase.ends_with('*'), phase.trim_end_matches('*'));
    let view = shown(&format!(
        "{{ pending = {pending}, phase = {phase}, tries = {tries} }}"
    ));
    move |commands| {
        let commands: Vec<_> = commands.iter().copied().map(shown).collect();
        json!({ "_tag": "Took", "_0": { "view": view, "commands": commands } })
    }
}

fn file(lines: &[Value]) -> String {
    text(&whole(lines))
}

/// These lines between the first and the last of a file.
pub fn whole(lines: &[Value]) -> Vec<Value> {
    let turns = lines.iter().filter(|line| line["_tag"] == "Turn").count();
    [&run()[..1], lines, &[end(turns, lines.len())]].concat()
}

#[test]
fn an_attempt_is_told_from_the_next_one_of_its_command() {
    // the machine asks again without leaving the state
    let failed = turn(2, &outcome("a", "Failed"), &view("Busy", 1)(&["Work"]));
    let again = [
        turn(1, &event("Go"), &view("Busy", 0)(&["Work"])),
        sent(1, 1, "a"),
        failed,
        sent(2, 1, "b"),
    ];
    let twice = turn(3, &outcome("a", "Failed"), &view("Busy", 2)(&["Work"]));
    let done = turn(3, &outcome("b", "Worked"), &view("Done", 1)(&[]));
    // two of one command at a time
    let loading = [
        turn(
            1,
            &event("Load"),
            &view("Loading", 0)(&["Fetch 1", "Fetch 2"]),
        ),
        sent(1, 1, "a"),
        sent(1, 2, "b"),
        turn(2, &outcome("a", "Part"), &view("Loading", 0)(&[])),
    ];
    let part = turn(3, &outcome("a", "Part"), &view("Loading", 0)(&[]));
    let whole = turn(3, &outcome("b", "Whole"), &view("Loading", 1)(&[]));
    let skip = turn(3, &event("Skip"), &view("Idle", 0)(&[]));
    let more = |lines: &[Value], more: &[&Value]| {
        let more: Vec<_> = more.iter().copied().cloned().collect();
        file(&[lines, &more].concat())
    };
    let found = verdicts_of(
        WORKER,
        &[
            (
                "a late one is kept away",
                more(&again, &[&late("a", "Failed"), &done]),
            ),
            ("a late one is taken", more(&again, &[&twice])),
            ("a second one while another waits", more(&loading, &[&part])),
            (
                "a late one while another waits",
                more(&loading, &[&late("a", "Part")]),
            ),
            (
                "a second one when each has one",
                more(
                    &loading,
                    &[
                        &whole,
                        &turn(4, &outcome("a", "Part"), &view("Loading", 1)(&[])),
                    ],
                ),
            ),
            (
                "a late one when nobody waits",
                more(&loading, &[&skip, &late("a", "Whole")]),
            ),
        ],
    );
    insta::assert_snapshot!(found);
}

/// The machine stopped waiting for the first command, and asked for another.
#[test]
fn an_outcome_of_a_command_that_was_given_up_is_late() {
    let begun = [
        turn(1, &event("Go"), &view("Busy", 0)(&["Work"])),
        sent(1, 1, "a"),
        turn(2, &event("Skip"), &view("Idle", 0)(&[])),
    ];
    let again = [
        &begun[..],
        &[
            turn(3, &event("Go"), &view("Busy", 0)(&["Work"])),
            sent(3, 1, "b"),
        ],
    ]
    .concat();
    let more = |lines: &[Value], more: &[Value]| file(&[lines, more].concat());
    let worked = |n: usize, name: &str| turn(n, &outcome(name, "Worked"), &view("Done", 0)(&[]));
    let refused = json!({ "_tag": "Refused", "_0": shown("Unhandled") });
    let found = verdicts_of(
        WORKER,
        &[
            (
                "the old one is taken for the new",
                more(&again, &[worked(4, "a")]),
            ),
            (
                "the old one is kept away",
                more(&again, &[late("a", "Worked"), worked(4, "b")]),
            ),
            (
                "the machine refuses it before it asks again",
                more(&begun, &[turn(3, &outcome("a", "Worked"), &refused)]),
            ),
            (
                "it is kept away before that",
                more(&begun, &[late("a", "Worked")]),
            ),
        ],
    );
    insta::assert_snapshot!(found);
    // a scenario tells them apart in the same way
    let rules = "spec Rules for Upload {
  scenario \"the old one is late\" {
    start
    send Go
    expect commands [Work as first]
    send Skip
    send Go
    expect commands [Work as second]
    complete first Worked expect rejected
    complete second Worked
  }
  scenario \"the old one is taken\" {
    start
    send Go
    expect commands [Work as first]
    send Skip
    send Go
    complete first Worked
  }
}
";
    insta::assert_snapshot!(results(WORKER, rules));
}

#[test]
fn an_outcome_is_not_taken_for_a_command_that_was_not_sent() {
    let part = |n: usize| turn(n, &outcome("a", "Part"), &view("Loading", 0)(&[]));
    let loading = [
        turn(
            1,
            &event("Load"),
            &view("Loading", 0)(&["Fetch 1", "Fetch 2"]),
        ),
        sent(1, 1, "a"),
        part(2),
        part(3),
    ];
    // the state and not the phase says whether an outcome is still to come
    let saved = [
        turn(1, &event("Save"), &view("Idle*", 0)(&["Write"])),
        sent(1, 1, "a"),
        turn(2, &outcome("a", "Written"), &view("Idle", 0)(&[])),
    ];
    let save = turn(3, &event("Save"), &view("Idle*", 0)(&["Write"]));
    let twice = turn(4, &outcome("a", "Written"), &view("Idle", 0)(&[]));
    let found = verdicts_of(
        WORKER,
        &[
            ("two outcomes of the one that was sent", file(&loading)),
            (
                "a copy after the only one",
                file(&[&saved[..], &[late("a", "Written")]].concat()),
            ),
            (
                "the copy for the next one",
                file(&[&saved[..], &[save, twice]].concat()),
            ),
        ],
    );
    insta::assert_snapshot!(found);
}

/// The first state asks for work when it is entered, before any turn.
#[test]
fn a_command_of_the_start_is_of_turn_0() {
    let page = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Page {
  initial Open
  event Close
  command Load
  completion Load = Loaded | Failed
  state Open {
    initial Loading
    state Loading {
      entry emit Load
    }
    state Ready
    on Loading + Loaded -> Ready
    on Loading + Failed -> reenter Loading
  }
  otherwise reject
}
";
    let took = |phase: &str, commands: &[&str]| {
        let commands: Vec<_> = commands.iter().copied().map(shown).collect();
        let view = shown(&format!("{{ phase = Open {phase} }}"));
        json!({ "_tag": "Took", "_0": { "view": view, "commands": commands } })
    };
    let failed = turn(1, &outcome("a", "Failed"), &took("Loading", &["Load"]));
    let found = verdicts_of(
        page,
        &[
            (
                "its outcome",
                file(&[
                    sent(0, 1, "a"),
                    turn(1, &outcome("a", "Loaded"), &took("Ready", &[])),
                ]),
            ),
            (
                "one that comes twice",
                file(&[
                    sent(0, 1, "a"),
                    failed,
                    sent(1, 1, "b"),
                    turn(2, &outcome("a", "Loaded"), &took("Ready", &[])),
                ]),
            ),
            ("one more than it asks for", file(&[sent(0, 2, "a")])),
        ],
    );
    insta::assert_snapshot!(found);
}
