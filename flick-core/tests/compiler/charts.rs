//! Machines with states inside states and internal events: what the checking
//! tools read of them, against the same machine written flat by hand.

use std::fmt::Write as _;

use flick_explore::{Explored, Fault, Finding, Move, Search, Shown, search};
use flick_spec::{Channel, Decision, Machine, Term};

use crate::searches::findings;
use crate::specs::{read, scenarios, upload};

mod flat;
mod names;

pub const DESK: &str = include_str!("charts/Desk.fl");

/// The `Editor` of `tests/run/machine/editor.fl`, as a module.
pub fn editor() -> String {
    let fixture = include_str!("../../../tests/run/machine/editor.fl");
    let from = fixture.find("machine Editor {").expect("the block");
    let to = from + fixture[from..].find("\n}\n").expect("its end") + 3;
    format!(
        "module App.Upload exposing (..)

import Machine exposing (plugin machine)

{}",
        &fixture[from..to]
    )
}

const RULES: &str = r#"
spec EditorRules for Upload {
  scenario "a soft close saves, then notifies" {
    start
    expect commands [Start]
    expect phase Open.Dirty
    send Close { force = false }
    expect commands [Saved, Notified]
    send Refresh
    expect commands [Stop, Flush, Start]
    send Close { force = true }
    expect commands [Stop]
    expect phase Closed
    send Refresh expect rejected Terminal
  }
  invariant "nothing is asked for twice" on before, event, after, commands =
    match commands with
    | [Upload.Saved, Upload.Saved, ..._] -> false
    | _ -> true
}
"#;

#[test]
fn a_chart_is_read_with_the_rules_inside_its_decisions() {
    insta::assert_snapshot!(read(&editor(), RULES, |machine, reader, spec, sources| {
        let mut out = String::new();
        writeln!(out, "{:?} {:?}", machine.phases, machine.initial_phase()).expect("text");
        write!(out, "{}", scenarios(machine, reader, spec, sources)).expect("text");
        write!(out, "{}", findings(machine, reader, spec, sources)).expect("text");
        out
    }));
}

/// The block `name` of a file of `tests/run/machine`, as a module after `with`.
fn block(fixture: &str, name: &str, with: &str) -> String {
    let from = fixture
        .find(&format!("machine {name} {{"))
        .expect("the block");
    let to = from + fixture[from..].find("\n}\n").expect("its end") + 3;
    format!(
        "module App.Upload exposing (..)

import Machine exposing (plugin machine)

{with}{}",
        &fixture[from..to]
    )
}

pub fn changed(source: &str, from: &str, to: &str) -> String {
    let changed = source.replacen(from, to, 1);
    assert_ne!(changed, source, "`{from}` is in the machine");
    changed
}

/// What a search with these clauses finds in a machine.
fn found<T>(machine: &str, clauses: &str, ask: impl FnOnce(&Machine, &Search) -> T) -> T {
    // a search without a condition has nothing to look for
    let any = "  invariant \"any\" on state = true";
    let rules = format!("spec Rules for Upload {{\n{any}\n{clauses}\n}}\n");
    read(machine, &rules, |machine, reader, spec, _| {
        let found = search(Explored::of(machine, spec), reader, spec);
        ask(machine, &found)
    })
}

fn texts(commands: &[Term]) -> String {
    let texts: Vec<_> = commands.iter().map(Term::to_string).collect();
    texts.join(", ")
}

/// The states and the steps of a machine, as `flat::graph` has them.
fn graph(machine: &str, clauses: &str) -> Vec<String> {
    found(machine, clauses, |machine, found| {
        let reached = &found.reached;
        let states: Vec<_> = reached
            .states
            .iter()
            .map(|s| Shown(s).to_string())
            .collect();
        let step = |step: &Move| {
            let input = &reached.inputs[step.input].1;
            let (from, to) = (&states[step.from], &states[step.to]);
            format!("{from}: {input} -> {to} [{}]", texts(&step.commands))
        };
        let Term::List(asked) = &machine.asked else {
            panic!("{}", machine.asked);
        };
        let mut lines: Vec<_> = reached.steps.iter().map(step).collect();
        lines.push(format!("start: {} [{}]", states[0], texts(asked)));
        lines.extend(states.iter().cloned());
        lines.sort();
        lines
    })
}

#[test]
fn a_chart_has_the_states_and_steps_of_the_flat_machine_written_by_hand() {
    let oracle = flat::graph();
    assert_eq!(graph(DESK, ""), oracle);
    for (from, to) in [
        // the rule of the state around answers where that inside should
        ("    on Dirty + Refresh -> reenter Dirty emit Flush\n", ""),
        (
            "on Dirty + Close { force } when force",
            "on Dirty + Close { force } when not force",
        ),
        // nothing is done on leaving, or on entering
        ("      exit emit Stop\n", ""),
        ("      entry emit Start\n", ""),
        // the order of the queue, and that of leaving
        ("raise Save raise Notify", "raise Notify raise Save"),
        (
            "-> reenter Dirty emit Flush",
            "-> stay emit Stop emit Start emit Flush",
        ),
        ("-> reenter Open\n", "-> stay emit Shown emit Hidden\n"),
    ] {
        assert_ne!(graph(&changed(DESK, from, to), ""), oracle, "{to}");
    }
}

/// The names of the states are all that putting them inside another changes.
#[test]
fn the_nested_upload_is_the_flat_one() {
    let fixture = include_str!("../../../tests/run/machine/nested_upload.fl");
    let fits =
        "fits : Int -> Int -> Bool\nlet fits bytes count = count > 0 && count <= 4 - bytes\n\n";
    let nested = block(fixture, "Upload", fits);
    let clauses = "  explore bounded { event_domain Append.count = [0, 1, 2, 5] }";
    let nested = graph(&nested, clauses);
    assert!(
        nested
            .iter()
            .any(|line| line.starts_with("Active.Publishing"))
    );
    let mut nested: Vec<_> = nested
        .iter()
        .map(|line| line.replace("Active.", ""))
        .collect();
    nested.sort();
    assert_eq!(nested, graph(&upload(), clauses));
}

/// The states of a machine that these inputs lead to.
fn states(machine: &Machine, inputs: &[(Channel, Term)]) -> Vec<Term> {
    let mut states = vec![machine.initial.clone()];
    let mut next = 0;
    while next < states.len() {
        for (channel, input) in inputs {
            let decision = machine.decide(*channel, &states[next], input);
            if let Ok(Decision::Accepted { state, .. }) = decision
                && !states.contains(&state)
            {
                states.push(state);
            }
        }
        next += 1;
    }
    states
}

#[test]
fn a_decision_is_what_its_single_rules_come_to() {
    let mut waited = 0;
    found(DESK, "", |machine, found| {
        let chart = machine.chart.as_ref().expect("internal events");
        for state in states(machine, &found.reached.inputs) {
            for (channel, input) in &found.reached.inputs {
                let inside = chart
                    .inside(machine, *channel, &state, input)
                    .expect("rules");
                match machine.decide(*channel, &state, input).expect("a decision") {
                    Decision::Rejected(_) => assert_eq!(inside.steps, []),
                    Decision::Accepted { state, commands } => {
                        let steps = &inside.steps;
                        let asked: Vec<_> = steps.iter().flat_map(|s| s.commands.clone()).collect();
                        assert_eq!(asked, commands);
                        assert_eq!(steps.last().expect("a rule").state, state);
                    }
                }
                // states that are the same and wait for other events are told apart
                let steps = inside.steps.windows(2);
                waited += steps
                    .filter(|two| two[0].state == two[1].state && two[0].waiting != two[1].waiting)
                    .count();
            }
        }
    });
    assert_eq!(waited, 6);
}

/// What an input that never comes to an end is shown as.
#[test]
fn internal_events_that_never_settle_are_shown_with_what_repeats() {
    let tell = |from: &str, to: &str| {
        found(&changed(DESK, from, to), "", |_, found| {
            found.findings[1].clone()
        })
    };
    let again = tell("-> stay emit Notified", "-> stay raise Notify");
    let Finding::Unsettled(found) = &again else {
        panic!("{again:?}");
    };
    assert_eq!(found.way.len(), 0);
    let steps: Vec<_> = (found.inside.iter())
        .map(|step| format!("{} [{}]", step.input, texts(&step.waiting)))
        .collect();
    let expected = [
        "Close { force = false } [Save, Notify]",
        "Save [Notify]",
        "Notify [Notify]",
    ];
    assert_eq!(steps, expected);
    assert_eq!(found.fault, Fault::Cycle { again: 3 });
    let fault = |from: &str, to: &str| match tell(from, to) {
        Finding::Unsettled(found) => found.fault,
        other => panic!("{to}: {other:?}"),
    };
    let queue = fault(
        "raise Save raise Notify",
        "raise Save raise Notify raise Notify",
    );
    assert_eq!(queue, Fault::QueueFull { queue: 2 });
    let steps = fault("microsteps = 4", "microsteps = 2");
    assert_eq!(steps, Fault::StepsExceeded { microsteps: 2 });
    let refused = fault("  on Open + Notify -> stay emit Notified\n", "");
    let Fault::EventRefused { event, reason } = refused else {
        panic!("{refused:?}");
    };
    assert_eq!(
        [event, reason].map(|t| t.to_string()),
        ["Notify", "Unhandled"]
    );
}

const COUNTDOWN: &str = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Countdown {
  limits { queue = 1; microsteps = 100 }
  data { left : Int }
  initial Run { left = 0 }
  event Go { count : Int }
  internal Tick
  command Tock Int
  state Run {
    initial Down
    state Down
    on Down + Tick when data.left > 0 -> stay { left = data.left - 1 } emit Tock data.left raise Tick
  }
  on Run + Go { count } -> stay { left = count } raise Tick
  on Run + Tick -> stay
  otherwise reject
}
";

/// The longest chain that a machine may have is followed to its end.
#[test]
fn an_input_may_run_as_many_rules_as_the_limit_says() {
    let of = |from: u8| {
        let clauses = format!("  explore bounded {{ event_domain Go.count = [{from}] }}");
        found(COUNTDOWN, &clauses, |_, found| {
            let steps = &found.reached.steps;
            (
                found.findings[1].clone(),
                steps.first().map(|s| s.commands.len()),
            )
        })
    };
    assert_eq!(of(98), (Finding::CheckedWithinBounds, Some(98)));
    let (finding, steps) = of(99);
    let Finding::Unsettled(found) = finding else {
        panic!("{finding:?}");
    };
    assert_eq!(found.fault, Fault::StepsExceeded { microsteps: 100 });
    assert_eq!((found.inside.len(), steps), (101, None));
}

/// A limit that is surely reached is said to be, also where the state after
/// each rule is a new one.
#[test]
fn a_limit_is_reached_before_what_is_not_known() {
    let up = COUNTDOWN
        .replace("microsteps = 100", "microsteps = 3")
        .replace(
            "when data.left > 0 -> stay { left = data.left - 1 }",
            "-> stay { left = data.left + 1 }",
        );
    let clauses = "  explore bounded { event_domain Go.count = [1] }";
    let finding = found(&up, clauses, |_, found| found.findings[1].clone());
    let Finding::Unsettled(found) = finding else {
        panic!("{finding:?}");
    };
    assert_eq!(found.fault, Fault::StepsExceeded { microsteps: 3 });
}
