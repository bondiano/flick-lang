//! A check that ends before the file does: what is after it is held beside the
//! machine all the same, and nothing says that all of the file agrees.

use flick_core::project::Standing;
use serde_json::{Value, json};

use super::{asked, marked, of, opened, rules, trace, verified};
use crate::specs::upload;
use crate::traces::attempts::{WORKER, view, whole};
use crate::traces::{event, hidden, late, outcome, refused, sent, shown, text, turn};

/// `Twice` makes a state of twice the size in the same 60 bytes of a file, as
/// many parts or as one long text.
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

/// A machine that grows as `GROWING` does, and has a command whose outcomes
/// come late.
const VAULT: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Vault {
  data { text : String }
  initial Idle { text = \"ab\" }
  state Idle | Busy
  event Twice | Same | Ask
  command Work
  completion Work = Worked
  on Idle + Twice -> stay { text = data.text ++ data.text }
  on Idle + Same -> stay
  on Idle + Ask -> Busy emit Work
  on Busy + Worked -> Idle
  otherwise reject
}
";

/// How many inputs the check decides, of a file that has too many for a view.
fn decided(machine: &str, lines: &[Value]) -> usize {
    let file = text(&of(machine, whole(lines)));
    let found = opened(&[("Upload", machine)], asked(&file, 0, None));
    let steps = found.run.as_ref().expect("a run").steps.len();
    let facts = &found.review.as_ref().expect("a review").facts;
    let why = facts.why.as_deref().unwrap_or("nothing");
    assert!(why.contains("too large"), "{steps}: {why}");
    let seen = facts.seen.as_ref().expect("a check");
    // the texts of a run have a limit of their own
    let inputs = seen.turns + seen.late + seen.undone;
    assert!(steps <= inputs, "{steps}: {seen:?}");
    inputs
}

#[test]
fn a_small_file_does_not_make_a_view_work_without_an_end() {
    let took = |commands: &[&str]| {
        let commands: Vec<_> = commands.iter().copied().map(shown).collect();
        json!({ "_tag": "Took", "_0": { "view": hidden(), "commands": commands } })
    };
    let grown = |twice: usize, all: usize| -> Vec<Value> {
        let name = |n: usize| if n <= twice { "Twice" } else { "Same" };
        (1..=all)
            .map(|n| turn(n, &event(name(n)), &took(&[])))
            .collect()
    };
    let undone = |_| {
        json!({ "_tag": "Undone", "_0": {
            "after": 14, "input": event("Same"), "decided": took(&[]), "why": "another one was first",
        } })
    };
    let first = grown(14, 14).into_iter();
    for lines in [grown(14, 414), first.chain((0..400).map(undone)).collect()] {
        let inputs = decided(GROWING, &lines);
        assert!((14..100).contains(&inputs), "{inputs}");
    }
    let inputs = decided(VAULT, &grown(20, 100));
    assert!((20..60).contains(&inputs), "{inputs}");

    // what comes late is held beside the state as well
    let mut lines = grown(20, 20);
    lines.push(turn(21, &event("Ask"), &took(&["Work"])));
    lines.push(sent(21, 1, "a"));
    lines.push(turn(22, &outcome("a", "Worked"), &took(&[])));
    lines.extend((0..100).map(|_| late("a", "Worked")));
    let inputs = decided(VAULT, &lines);
    assert!((22..60).contains(&inputs), "{inputs}");
}

/// A system whose view tells nothing of its long list.
const GROWER: &str = "module App.Client exposing (Action(..), View, World, growing)

import App.Upload as Upload
import Machine exposing (Decision(..))
import Machine.System as System exposing (System)

type Action = Grow

type alias World = { client : Upload.State; list : List Int; count : Int }

type alias View = { phase : Upload.Phase; count : Int }

observe : World -> View
let observe { client; count } = { phase = (Upload.observe client).phase; count }

step : World -> Action -> Decision World Upload.Command Upload.Reason
let step world Grow =
  let list = if world.count < 13 then world.list ++ world.list else world.list
  match Upload.step world.client Upload.Same with
  | Accepted client _ -> Accepted { client; list; count = world.count + 1 } []
  | Rejected why -> Rejected why

done : World -> Bool
let done _ = false

growing : System World Action Upload.Command Upload.Reason View
let growing =
  let initial = { client = Upload.initial; list = [0]; count = 0 }
  System.make { initial; step; observe; done }
";

/// A search may follow such a system for longer than a view does.
#[test]
fn evidence_with_large_states_is_left_to_the_command() {
    let machine = VAULT.replace("  on Idle + Twice", "  reason Full\n  on Idle + Twice");
    let standing = |most: usize| {
        let rules = rules(&format!(
            "spec Rules for Upload {{
  adapter Client.growing
  invariant \"few\" on state = state.count < {most}
}}
"
        ))
        .replace(
            "import App.Upload",
            "import App.Client as Client\nimport App.Upload",
        );
        let modules = [
            ("Upload", &*machine),
            ("Client", GROWER),
            ("Rules", &*rules),
        ];
        let found = opened(&modules, asked(&verified(&modules), 0, None));
        let steps = found.run.as_ref().expect("a run").steps.len();
        (found.review.expect("a review").standing, steps)
    };
    assert_eq!(standing(12), (Standing::Again, 12));
    let (standing, steps) = standing(80);
    let Standing::Unknown(why) = standing else {
        panic!("{standing:?}");
    };
    assert!(why.contains("too large"), "{why}");
    assert!((20..80).contains(&steps), "{steps}");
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

/// The line that the check ended at was not compared by it.
#[test]
fn the_line_that_the_check_ended_at_is_held_beside_the_machine() {
    let both = ["Fetch 1", "Fetch 2"];
    let lines = |last: Value| {
        [
            turn(1, &event("Load"), &view("Loading", 0)(&both)),
            sent(1, 1, "a"),
            sent(1, 2, "b"),
            turn(2, &outcome("a", "Part"), &view("Loading", 0)(&[])),
            last,
        ]
    };
    let of_line = |last: Value| {
        let file = text(&of(WORKER, whole(&lines(last))));
        let found = opened(&[("Upload", WORKER)], asked(&file, 0, None));
        let facts = &found.review.as_ref().expect("a review").facts;
        assert_eq!((facts.kind, facts.line), ("partial-trace", Some(6)));
        found
    };
    let part = |phase: &str, tries: i32| turn(3, &outcome("a", "Part"), &view(phase, tries)(&[]));
    assert_eq!(marked(&of_line(part("Loading", 0))), [0; 0]);
    assert_eq!(marked(&of_line(part("Idle", 7))), [3]);
    // the program did not give this one to the machine, and nobody knows
    // whether the machine would have had it
    let kept_away = of_line(late("a", "Whole"));
    assert_eq!(kept_away.run.as_ref().expect("a run").steps.len(), 2);
    assert_eq!(marked(&kept_away), [0; 0]);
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
    let mut without = json!({ "_tag": "Took", "_0": { "view": hidden(), "commands": [shown("Audit"), hidden()] } });
    without = turn(4, &event("Publish"), &without);
    for (at, line) in [
        (3, Some(json!({ "_tag": "Gap", "_0": "the disk was full" }))),
        (4, Some(without)),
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
