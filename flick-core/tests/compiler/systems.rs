//! A machine among the parts it works with: every order of what may happen,
//! against a model written apart from it.

use std::collections::{BTreeMap, VecDeque};

use flick_explore::{Explored, Finding, Move, Stop, search};
use flick_spec::Term;

use crate::searches::findings;
use crate::specs::{read_with, scenarios, upload};

/// A module of `examples/verified-upload`, as one of `App`.
fn example(source: &str) -> String {
    source.replace("Shop.", "App.")
}

pub fn client() -> [(&'static str, String); 2] {
    let upload = include_str!("../../../examples/verified-upload/src/Shop/Upload.fl");
    let client = include_str!("../../../examples/verified-upload/src/Shop/Client.fl");
    [("Upload", example(upload)), ("Client", example(client))]
}

/// What each scenario and each property of the rules comes to.
pub fn checked(modules: &[(&str, String)], rules: &str) -> String {
    let modules: Vec<_> = modules
        .iter()
        .map(|(name, text)| (*name, &**text))
        .collect();
    read_with(&modules, rules, |machine, reader, spec, sources| {
        let ran = scenarios(machine, reader, spec, sources);
        ran + &findings(machine, reader, spec, sources)
    })
}

/// The states of the TLA+ module `Upload` of the slice, whose variables these
/// are: `pending` has the numbers of the attempts.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Slice {
    phase: &'static str,
    issued: usize,
    pending: Vec<usize>,
    duplicate: bool,
    ready: bool,
}

impl Slice {
    /// Its actions, transcribed one by one.
    fn next(&self, correlate: bool) -> Vec<(&'static str, Slice)> {
        let mut next = Vec::new();
        let without = |attempt: usize| {
            let mut pending = self.pending.clone();
            pending.retain(|&a| a != attempt);
            pending
        };
        if self.phase == "Sealed" && self.issued < 3 {
            let issued = self.issued + 1;
            let pending = [&self.pending[..], &[issued]].concat();
            let to = Slice {
                phase: "Publishing",
                issued,
                pending,
                ..self.clone()
            };
            next.push(("Publish", to));
        }
        if self.phase == "Publishing" {
            if self.pending.contains(&self.issued) {
                let duplicate = self.duplicate || self.issued == 1;
                let pending = without(self.issued);
                let to = Slice {
                    phase: "Sealed",
                    pending,
                    duplicate,
                    ..self.clone()
                };
                next.push(("Reject", to));
            }
            if self.duplicate {
                let kept = correlate && self.issued != 1;
                let phase = if kept { self.phase } else { "Sealed" };
                let to = Slice {
                    phase,
                    duplicate: false,
                    ..self.clone()
                };
                next.push(("RepeatFirst", to));
            }
            next.push((
                "Cancel",
                Slice {
                    phase: "Uncertain",
                    ..self.clone()
                },
            ));
        }
        if self.phase == "Uncertain" {
            next.push(if self.ready {
                let pending = without(self.issued);
                let to = Slice {
                    phase: "Published",
                    pending,
                    ready: false,
                    ..self.clone()
                };
                ("Deliver", to)
            } else {
                (
                    "Create",
                    Slice {
                        ready: true,
                        ..self.clone()
                    },
                )
            });
        }
        next
    }

    /// What the client of the example shows of it.
    fn shown(&self) -> String {
        format!(
            "{} {} {} {} {}",
            self.phase,
            self.issued,
            self.pending.len(),
            self.duplicate,
            self.ready
        )
    }
}

/// The states and the labelled steps, each as often as there are such.
pub type Graph = BTreeMap<String, usize>;

fn count(graph: &mut Graph, line: String) {
    *graph.entry(line).or_default() += 1;
}

pub fn slice(correlate: bool) -> Graph {
    let first = Slice {
        phase: "Sealed",
        issued: 0,
        pending: Vec::new(),
        duplicate: false,
        ready: false,
    };
    let mut graph = Graph::new();
    let mut seen = vec![first.clone()];
    let mut waiting = VecDeque::from([first]);
    while let Some(state) = waiting.pop_front() {
        count(&mut graph, state.shown());
        for (action, to) in state.next(correlate) {
            count(
                &mut graph,
                format!("{} {action} {}", state.shown(), to.shown()),
            );
            if !seen.contains(&to) {
                seen.push(to.clone());
                waiting.push_back(to);
            }
        }
    }
    graph
}

/// The same of a state that the example shows.
fn shown(state: &Term) -> String {
    let recipient = state.clone().field("recipient");
    let field = |label: &str| state.clone().field(label);
    format!(
        "{} {} {} {} {}",
        field("phase"),
        field("issued"),
        recipient.field("pending_count"),
        field("repeated"),
        field("answer")
    )
}

/// The numbers of states and steps are also those that TLC 1.8.0 finds for
/// the module with `Correlate = TRUE`.
#[test]
fn a_system_has_the_states_and_steps_of_the_model_written_by_hand() {
    for (client_of, correlate) in [("volatile", true), ("faulty", false)] {
        let rules = format!("spec Rules for Upload {{\n  adapter Client.{client_of}\n}}\n");
        let modules = client();
        let modules = modules.each_ref().map(|(name, text)| (*name, &**text));
        let rules = format!("import App.Client as Client\n\n{rules}");
        let (graph, extent) = read_with(&modules, &rules, |machine, reader, spec, _| {
            let found = search(Explored::of(machine, spec), reader, spec);
            assert_eq!(found.findings, [Finding::VerifiedFinite]);
            assert_eq!(found.stop, Stop::Finished);
            let reached = found.reached;
            let states: Vec<_> = reached.states.iter().map(shown).collect();
            let mut graph = Graph::new();
            for state in &states {
                count(&mut graph, state.clone());
            }
            for step in &reached.steps {
                let action = &reached.inputs[step.input].1;
                let [from, to] = [step.from, step.to].map(|state| &states[state]);
                count(&mut graph, format!("{from} {action} {to}"));
            }
            (graph, (reached.states.len(), reached.steps.len()))
        });
        assert_eq!(graph, slice(correlate), "{client_of}");
        if correlate {
            assert_eq!(extent, (26, 26));
        }
    }
}

#[test]
fn an_answer_of_another_attempt_leaves_two_open_at_the_fifth_action() {
    let rules = |client: &str| {
        format!(
            "import App.Client as Client

spec Rules for Upload {{
  adapter Client.{client}
  scenario \"another copy of the first refusal\" {{
    start
    send Publish
    send Reject
    send Publish
    send RepeatFirst
    expect commands [Stale 1]
    expect phase Publishing
    send Publish expect rejected Unhandled
    expect state.recipient.pending_count == 1
  }}
  invariant \"one outstanding commit\" on state = state.recipient.pending_count <= 1
}}
"
        )
    };
    let [volatile, faulty] =
        ["volatile", "faulty"].map(|client_of| checked(&client(), &rules(client_of)));
    let both = format!("{volatile}\n\n{faulty}");
    insta::assert_snapshot!(both);
}

const WIRE: &str = "import App.Wire as Wire

spec Rules for Upload {
  adapter Wire.wire
  scenario \"in order\" {
    start
    send Publish
    send Refuse
    send Repeat
    send Arrives Wire.First
    expect phase Sealed
    send Arrives Wire.First
    expect commands [Stale 1]
    send Publish
  }
  scenario \"the copy comes after the next attempt\" {
    start
    send Publish
    send Refuse
    send Repeat
    send Arrives Wire.Second
    send Publish
    send Store
    send Arrives Wire.First
    expect commands [Stale 1]
    expect phase Publishing
    send Arrives Wire.First
    expect phase Published
  }
  scenario \"an answer to a client that stopped waiting\" {
    start
    send Publish
    send Cancel
    send Store
    send Publish expect rejected Unhandled
    send Arrives Wire.First
    expect phase Published
  }
  scenario \"no room\" {
    start
    send Publish
    send Refuse
    send Repeat
    send Repeat expect rejected (Denied Full)
    expect state.waiting == 2
  }
  invariant \"stored once\" on state = state.stored <= 1
  invariant \"no more than two wait\" on state = state.waiting <= 2
  LIMITS
}
";

#[test]
fn answers_arrive_in_each_order_late_twice_or_find_no_room() {
    let modules = [
        ("Upload", upload()),
        ("Wire", include_str!("systems/Wire.fl").to_owned()),
    ];
    insta::assert_snapshot!(checked(&modules, &WIRE.replace("LIMITS", "")));
    // the limit of the search says nothing of the channel
    let few = checked(
        &modules,
        &WIRE.replace("LIMITS", "explore bounded { max_states 5 }"),
    );
    let few: Vec<_> = few
        .lines()
        .filter(|line| line.contains("inconclusive"))
        .collect();
    assert_eq!(few.len(), 3, "{few:?}");
}

#[test]
fn a_turn_is_stored_whole_before_its_commands_run() {
    let modules = [
        ("Upload", upload()),
        ("Durable", include_str!("systems/Durable.fl").to_owned()),
    ];
    let rules = "import App.Durable as Durable

spec Rules for Upload {
  adapter Durable.durable
  invariant \"a conflict changes nothing that is stored\" on before, event, after =
    match event with
    | Machine.Spec.Event Durable.Conflict -> before.revision == after.revision && before.waiting == after.waiting
    | _ -> true
  invariant \"one commit\" on state = state.committed <= 1
  invariant \"no command before its turn is stored\" on _, _, after, commands =
    match commands with
    | [] -> true
    | _ -> after.revision == 2
}
";
    insta::assert_snapshot!(checked(&modules, rules));
}

/// Two switches, each turned by its own action, in either order.
/// A lamp with two switches, and somebody who looks at it.
pub const LAMP: &str = "module App.Lamp exposing (..)

import App.Upload as Upload
import Machine exposing (Decision(..), Refusal(..))
import Machine.System as System exposing (System)

type Action = Left | Right | Look

type alias World = { upload : Upload.State; left : Bool; right : Bool }

step : World -> Action -> Decision World Int Unit
let step world action =
  match action with
  | Left when not world.left -> Accepted { ...world; left = true } []
  | Right when not world.right -> Accepted { ...world; right = true } []
  | Look -> Accepted world [1]
  | _ -> Rejected Unhandled

lamp : System World Action Int Unit { phase : Upload.Phase; left : Bool; right : Bool }
let lamp =
  System.make {
    initial = { upload = Upload.initial; left = false; right = false }
    step
    observe = fun world -> {
      phase = (Upload.observe world.upload).phase
      left = world.left
      right = world.right
    }
    done = fun world -> world.left && world.right
  }
";

#[test]
fn every_action_has_a_step_of_its_own() {
    let rules = "import App.Lamp as Lamp\n\nspec Rules for Upload {\n  adapter Lamp.lamp\n}\n";
    let steps = read_with(
        &[("Upload", &upload()), ("Lamp", LAMP)],
        rules,
        |machine, reader, spec, _| {
            let reached = search(Explored::of(machine, spec), reader, spec).reached;
            let step = |step: &Move| {
                let action = &reached.inputs[step.input].1;
                format!("{} {action} {}", step.from, step.to)
            };
            reached.steps.iter().map(step).collect::<Vec<_>>()
        },
    );
    let expected = [
        "0 Left 1",
        "0 Right 2",
        "0 Look 0",
        "1 Right 3",
        "1 Look 1",
        "2 Left 3",
        "2 Look 2",
        "3 Look 3",
    ];
    assert_eq!(steps, expected);
}

/// The type of the actions has no constructors to list, so nothing was tried.
#[test]
fn actions_that_cannot_be_listed_are_not_none() {
    let lamp = LAMP
        .replace(
            "type Action = Left | Right | Look",
            "type alias Action = (Bool, Bool)",
        )
        .replace("  | Left when", "  | (true, _) when")
        .replace("  | Right when", "  | (_, true) when")
        .replace("  | Look ->", "  | (false, false) ->");
    let rules = "import App.Lamp as Lamp\n\nspec Rules for Upload {\n  adapter Lamp.lamp\n}\n";
    let mut said = checked(&[("Upload", upload()), ("Lamp", lamp)], rules);
    // the host has no list of its own types
    let lamp = LAMP
        .replace(
            "type Action = Left | Right | Look",
            "type alias Action = Int",
        )
        .replace("  | Left when", "  | 1 when")
        .replace("  | Right when", "  | 2 when")
        .replace("  | Look ->", "  | _ ->");
    said += "\n";
    said += &checked(&[("Upload", upload()), ("Lamp", lamp)], rules);
    insta::assert_snapshot!(said);
}

#[test]
fn a_state_with_nothing_more_to_come_is_a_deadlock_unless_it_is_an_end() {
    let found = |change: (&str, &str), limits: &str| {
        let (from, to) = change;
        assert!(LAMP.contains(from), "{from}");
        let modules = [("Upload", upload()), ("Lamp", LAMP.replace(from, to))];
        let rules = format!(
            "import App.Lamp as Lamp\n\nspec Rules for Upload {{\n  adapter Lamp.lamp\n{limits}}}\n"
        );
        checked(&modules, &rules)
    };
    let deeper = "  explore bounded { max_depth 1 }\n";
    let some = "  explore bounded { event_domain Dim.by = [1] }\n";
    let dim = ("| Look\n", "| Look | Dim { by : Int }\n");
    let cases = [
        (
            "both switches are the end",
            (
                " -> world.left && world.right",
                " -> world.left && world.right",
            ),
            "",
        ),
        // `Look` is taken there, and changes nothing
        (
            "no state is the end",
            (" -> world.left && world.right", " -> false"),
            "",
        ),
        (
            "it starts with nothing to do",
            ("true } []\n  | Look", "false } []\n  | Look"),
            "",
        ),
        (
            "not all states got an action",
            (" -> world.left && world.right", " -> false"),
            deeper,
        ),
        ("an action has values that were not tried", dim, ""),
        ("an action has some of its values", dim, some),
        (
            "the end depends on code of the host",
            (
                "world.left && world.right",
                "Int.bit_and 2 2 == 1 && world.right",
            ),
            "",
        ),
    ];
    let said = cases.map(|(name, change, limits)| format!("{name}\n{}", found(change, limits)));
    insta::assert_snapshot!(said.join("\n\n"));
}
