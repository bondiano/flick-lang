//! A check that ends before the file does: what is after it is held beside the
//! machine all the same, and nothing says that all of the file agrees.

use flick_core::project::Standing;
use serde_json::{Value, json};

use super::{asked, marked, of, opened, trace};
use crate::specs::upload;
use crate::traces::attempts::{WORKER, view, whole};
use crate::traces::{event, hidden, late, outcome, refused, sent, text, turn};

/// `Twice` makes a state of twice the size in the same 60 bytes of a file.
const GROWING: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

type Tree = Leaf | Fork Tree Tree

machine Growing {
  data { tree : Tree }
  initial Idle { tree = Leaf }
  state Idle
  event Twice | Same
  on Idle + Twice -> stay { tree = Fork data.tree data.tree }
  on Idle + Same -> stay
  otherwise reject
}
";

#[test]
fn a_small_file_does_not_make_a_view_work_without_an_end() {
    let took = json!({ "_tag": "Took", "_0": { "view": hidden(), "commands": [] } });
    let same = |n: usize| turn(n, &event("Same"), &took);
    let undone = |_| {
        json!({ "_tag": "Undone", "_0": {
            "after": 14, "input": event("Same"), "decided": took, "why": "another one was first",
        } })
    };
    for more in [&same as &dyn Fn(usize) -> Value, &undone] {
        let twice = (1..=14).map(|n| turn(n, &event("Twice"), &took));
        let lines: Vec<_> = twice.chain((15..=414).map(more)).collect();
        let file = text(&of(GROWING, whole(&lines)));
        let found = opened(&[("Upload", GROWING)], asked(&file, 0, None));
        let steps = found.run.as_ref().expect("a run").steps.len();
        assert!((14..100).contains(&steps), "{steps}");
        let facts = &found.review.as_ref().expect("a review").facts;
        assert_eq!(facts.kind, "partial-trace");
        let why = facts.why.as_deref().expect("a reason");
        assert!(why.contains("too large"), "{why}");
    }
}

/// The rules do not say which of two attempts an outcome is of, so the check
/// ends there. The machine is led on.
#[test]
fn a_difference_after_the_end_of_the_check_is_marked() {
    let part = |n: usize| turn(n, &outcome("a", "Part"), &view("Loading", 0)(&[]));
    let tail = |tries: i32| {
        let both = ["Fetch 1", "Fetch 2"];
        let lines = [
            turn(1, &event("Load"), &view("Loading", 0)(&both)),
            sent(1, 1, "a"),
            sent(1, 2, "b"),
            part(2),
            part(3),
            turn(4, &event("Skip"), &view("Idle", tries)(&[])),
        ];
        let file = text(&of(WORKER, whole(&lines)));
        opened(&[("Upload", WORKER)], asked(&file, 0, None))
    };
    let right = tail(0);
    let facts = &right.review.as_ref().expect("a review").facts;
    assert_eq!((facts.kind, facts.line), ("partial-trace", Some(6)));
    assert_eq!(marked(&right), [0; 0]);
    assert_eq!(marked(&tail(7)), [4]);
}

/// After turns that are not in the file nobody knows the state.
#[test]
fn a_file_without_some_turns_is_not_led_on_after_them() {
    let machine = upload();
    let mut lines = trace(&machine);
    lines.drain(2..4);
    let found = opened(&[("Upload", &machine)], asked(&text(&lines), 0, None));
    assert_eq!(found.run.as_ref().expect("a run").steps.len(), 1);
    assert_eq!(marked(&found), [0; 0]);
}

/// The rules of another machine now say nothing of whether the file is whole.
#[test]
fn a_cut_record_of_another_machine_is_called_cut() {
    let machine = upload();
    let lines = trace(&machine);
    let other = machine.replace("count <= 4 - bytes", "count <= 5 - bytes");
    let why = |lines: &[Value]| {
        let found = opened(&[("Upload", &other)], asked(&text(lines), 0, None));
        found.review.expect("a review").facts.why
    };
    assert_eq!(why(&lines), None);
    for (at, line) in [
        (3, Some(json!({ "_tag": "Gap", "_0": "the disk was full" }))),
        (3, None),
        (15, None),
        (12, None),
    ] {
        let mut lines = lines.clone();
        match line {
            Some(line) => lines[at] = line,
            None => drop(lines.remove(at)),
        }
        assert!(why(&lines).is_some(), "line {at}");
    }
}

/// The machine has stopped waiting, and refuses an answer that comes.
#[test]
fn an_outcome_that_the_program_kept_away_agrees_with_one_that_is_refused() {
    let lines = [
        turn(1, &event("Go"), &view("Busy", 0)(&["Work"])),
        sent(1, 1, "a"),
        turn(2, &event("Skip"), &view("Idle", 0)(&[])),
        late("a", "Worked"),
        turn(3, &event("Skip"), &refused("Unhandled")),
    ];
    let file = text(&of(WORKER, whole(&lines)));
    let other = WORKER.replace("emit Fetch 1 emit Fetch 2", "emit Fetch 1");
    for (machine, standing) in [
        (WORKER, Standing::Again),
        (&*other, Standing::Changed("the machine")),
    ] {
        let found = opened(&[("Upload", machine)], asked(&file, 0, None));
        assert_eq!(found.review.as_ref().expect("a review").standing, standing);
        assert_eq!(marked(&found), [0; 0]);
    }
}
