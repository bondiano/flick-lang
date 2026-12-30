//! What a search of the states of a machine finds: a property that does not
//! hold, with the shortest way there, or how much of the machine was tried.

use std::fmt::Write as _;

use flick_core::source::SourceMap;
use flick_explore::{Evidence, Explored, Finding, Rule, Spec, search};
use flick_spec::{Machine, Reader};

use crate::specs::{line, read, upload};

mod values;

/// Each property with what is known of it, then the extent of the search.
fn searched(machine: &str, rules: &str) -> String {
    read(machine, rules, findings)
}

pub fn findings(
    machine: &Machine,
    reader: &mut Reader<'_>,
    spec: &Spec,
    sources: &SourceMap,
) -> String {
    let model = Explored::of(machine, spec);
    let found = search(model, reader, spec);
    let mut out = String::new();
    for (i, (property, finding)) in spec.properties.iter().zip(&found.findings).enumerate() {
        let text = match finding {
            Finding::Counterexample(way) => {
                // the same decisions once more, and not without the last
                let evidence = Evidence::new(model, reader, spec, &found, i);
                let leads = !matches!(property.rule, Rule::GoesOn);
                let replays = evidence.replays(model, reader, spec, property);
                assert_eq!(replays, leads.then_some(true));
                if leads
                    && let Evidence::Counterexample { mut steps } = evidence
                    && steps.pop().is_some()
                {
                    let shorter = Evidence::Counterexample { steps };
                    assert_eq!(shorter.replays(model, reader, spec, property), Some(false));
                }
                way.iter().fold("does not hold".to_owned(), |text, step| {
                    format!("{text}\n  {step}")
                })
            }
            Finding::Waits(wait) => {
                let evidence = Evidence::new(model, reader, spec, &found, i);
                let replays = evidence.replays(model, reader, spec, property);
                assert_eq!(replays, Some(true));
                let steps = (wait.way.iter()).map(|step| step.input.to_string());
                let (steps, again) = (steps.collect::<Vec<_>>(), wait.again);
                let fair: Vec<_> = (wait.fair.iter())
                    .map(|met| format!("{} {:?}", met.action, met.how))
                    .collect();
                let (once, over) = (steps[..again].join(", "), steps[again..].join(", "));
                format!("[{once}] then [{over}] for ever; {}", fair.join(", "))
            }
            Finding::Inconclusive(why) => format!("inconclusive: {why}"),
            Finding::Error(why) => format!("error: {why}"),
            Finding::Unsupported(why) => {
                format!(
                    "unsupported: {}\n  at `{}`",
                    why.what,
                    line(sources, &why.at)
                )
            }
            finding => format!("{finding:?}"),
        };
        writeln!(out, "{}: {text}", property.name).expect("text");
    }
    let reached = &found.reached;
    let extent = format!(
        "{} inputs, {} states, {} steps, {} deep, {:?}",
        reached.inputs.len(),
        reached.states.len(),
        reached.steps.len(),
        reached.depth,
        found.stop
    );
    out + &extent
}

const UPLOAD_RULES: &str = r#"
is_publishing : Upload.Phase -> Bool
let is_publishing phase = match phase with
  | Upload.Publishing -> true
  | _ -> false

may_publish : Upload.Phase -> Bool
let may_publish phase = match phase with
  | Upload.Sealed | Upload.Publishing -> true
  | _ -> false

spec UploadRules for Upload {
  invariant "byte budget" on state = state.bytes >= 0 && state.bytes <= 4
  invariant "bytes never go down" on before, event, after = after.bytes >= before.bytes
  invariant "only sealed bytes are published" on before, event, after =
    not (is_publishing after.phase) || may_publish before.phase
  invariant "all bytes are committed" on before, event, after, commands = match commands with
    | [Upload.Audit, Upload.Commit bytes] -> bytes == after.bytes
    | _ -> true
  explore bounded {
    max_depth 12
    event_domain Append.count = [1, 2]
  }
}
"#;

#[test]
fn a_search_finds_a_wrong_machine() {
    let right = upload();
    insta::assert_snapshot!(searched(&right, UPLOAD_RULES));
    for (rule, instead) in [
        (
            "  on Sealed + Publish -> Publishing",
            "  on Writing + Publish -> Publishing\n  on Sealed + Publish -> Publishing",
        ),
        (
            "  otherwise reject",
            "  on Uncertain + Publish -> Publishing emit Audit emit Commit data.bytes\n  otherwise reject",
        ),
        (
            "data.bytes + count }",
            "if data.bytes > 0 then data.bytes - count else count }",
        ),
        ("emit Commit data.bytes", "emit Commit (data.bytes - 1)"),
    ] {
        let wrong = right.replace(rule, instead);
        assert_ne!(wrong, right);
        let found = searched(&wrong, UPLOAD_RULES);
        insta::assert_snapshot!(found);
        // the same again, word for word
        assert_eq!(searched(&wrong, UPLOAD_RULES), found);
    }
}

/// A door with a finite number of states and inputs.
const DOOR: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

type Key = Right | Wrong { times : (Bool, Bool) }

machine Door {
  data { locked : Bool; opened : Int }
  initial Closed { locked = false; opened = 0 }
  state Closed | Open
  event Push { hard : Bool } | Pull | Turn { key : Option Key }
  on Closed + Push _ when not data.locked -> Open { opened = 1 }
  on Open + Pull -> Closed
  on Closed + Turn { key } when key_fits key -> stay { locked = not data.locked }
  otherwise reject
}

key_fits : Option Key -> Bool
let key_fits key = match key with
  | Some Right -> true
  | _ -> false
";

fn door(rules: &str) -> String {
    searched(DOOR, &format!("spec Rules for Upload {{\n{rules}\n}}"))
}

const OPENED: &str = "  invariant \"opened at most once\" on state = state.opened <= 1";

#[test]
fn a_finite_machine_is_searched_whole() {
    let whole = door(OPENED);
    insta::assert_snapshot!(whole);
    // the values of a domain are all that the type has, or some of them
    for (values, finding) in [
        ("[true, false, true]", "VerifiedFinite"),
        ("[true]", "CheckedWithinBounds"),
    ] {
        let limits = format!("explore bounded {{ event_domain Push.hard = {values} }}");
        let found = door(&format!("{OPENED}\n  {limits}"));
        assert!(
            found.starts_with(&format!("opened at most once: {finding}\n")),
            "{found}"
        );
    }
}

#[test]
fn a_search_ends_at_its_limits() {
    // the door is locked again after three steps
    let rule =
        "  invariant \"no lock after a push\" on state = not (state.locked && state.opened > 0)";
    let limited = |limits: &str| door(&format!("{rule}\n  explore bounded {{ {limits} }}"));
    for (limits, finding) in [
        ("max_depth 3", "does not hold\n"),
        ("max_depth 2", "CheckedWithinBounds\n"),
        ("max_depth 0", "CheckedWithinBounds\n"),
        ("max_depth (-1)", "error: `max_depth` is less than zero\n"),
        (
            "max_states 3",
            "inconclusive: the machine has more than 3 states",
        ),
        ("max_states 0", "error: `max_states` is less than one\n"),
        // a budget that is just enough
        ("max_states 5", "does not hold\n"),
    ] {
        let found = limited(limits);
        let wanted = format!("no lock after a push: {finding}");
        assert!(found.starts_with(&wanted), "{limits}: {found}");
    }
}

/// Also of a step to a state that is known, as the second push is.
#[test]
fn a_property_is_asked_of_the_first_state_and_of_each_step() {
    let found = door(
        "  invariant \"open at first\" on state = state.opened == 1
  invariant \"pushed only once\" on before, event, after = match event with
    | Machine.Spec.Event (Upload.Push _) -> before.opened == 0
    | _ -> true
  invariant \"a refused input is no step\" on before, event, after = match event with
    | Machine.Spec.Event (Upload.Push _) -> not before.locked
    | _ -> true",
    );
    insta::assert_snapshot!(found);
}

#[test]
fn a_search_says_what_it_could_not_try() {
    let missing = UPLOAD_RULES.replace("    event_domain Append.count = [1, 2]\n", "");
    insta::assert_snapshot!(searched(&upload(), &missing));
    // code no term says, in a property and in the machine
    let property = "  invariant \"any\" on state = List.any (== state.opened) [0, 1]\n";
    insta::assert_snapshot!(door(&format!("{property}{OPENED}")));
    let recursive = DOOR.replace("  | Some Right -> true", "  | Some Right -> count 3 == 0")
        + "\ncount : Int -> Int\nlet rec count n = if n <= 0 then 0 else count (n - 1)\n";
    let rules = format!("spec Rules for Upload {{\n{OPENED}\n}}");
    insta::assert_snapshot!(searched(&recursive, &rules));
}

#[test]
fn a_search_adds_as_the_program_does() {
    let counter = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Counter {
  data { count : Int }
  initial Counting { count = 1 }
  state Counting
  event Add { more : Int }
  on Counting + Add { more } -> stay { count = data.count + more }
  otherwise reject
}
";
    let rules = r#"spec Rules for Upload {
  invariant "only more" on before, event, after = after.count > before.count
  explore bounded { max_depth 3; event_domain Add.more = [1, 2147483645] }
}
"#
    .replace("; ", "\n    ");
    insta::assert_snapshot!(searched(counter, &rules));
}

/// The state keeps a number that `observe` does not show.
#[test]
fn states_that_look_the_same_are_searched_apart() {
    let hidden = "module App.Upload exposing (..)

import Machine exposing (Decision(..))

type Phase = Idle | Broken
type State = Make Phase Int
type Event = Go

step : State -> Event -> Decision State Never Never
let step (Make phase n) _ =
  if n >= 2 then Accepted (Make Broken n) [] else Accepted (Make phase (n + 1)) []

let model = Machine.make { initial = Make Idle 0; step; observe = fun (Make phase _) -> { phase } }
let machine = Machine.checked { model; publish = true }
";
    let rules = r#"
is_idle : Upload.Phase -> Bool
let is_idle phase = match phase with
  | Upload.Idle -> true
  | Upload.Broken -> false

spec Rules for Upload {
  invariant "never broken" on state = is_idle state.phase
}
"#;
    insta::assert_snapshot!(searched(hidden, rules));
}
