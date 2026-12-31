//! Machines that are hard to read right: code no term says that the answer does
//! not need, machines written by hand and those with many rules.

use std::fmt::Write as _;

use flick_core::iface::{read as parse, write};
use flick_spec::Outcome;

use super::{compile, read, rules};

/// Ways to hide code that no term says, each a module with the guard `slow`,
/// what the rule then does and what a reader sees of it.
const HIDDEN: [(&str, &str, &str, &str); 8] = [
    (
        "Unused",
        "let slow a b =\n  let _part = Int.unsafe_div a b\n  a > 3",
        "Open",
        "[STOPS else input > 3] -> Open: State$Make Open state []",
    ),
    (
        "Argument",
        "let first a _ = a > 3\nlet slow a b = first a (Int.unsafe_div a b)",
        "Open",
        "[STOPS else input > 3] -> Open: State$Make Open state []",
    ),
    (
        "Answer",
        "let slow a b = a == Int.unsafe_div a b || true",
        "Open",
        "[(input === (STOPS else input / state.inside)) || true] -> Open: State$Make Open state []",
    ),
    (
        "Chosen",
        "let slow a b =
  match (if Int.unsafe_div a b > 1 then Some a else None) with
  | Some n -> n > 3
  | None -> false",
        "Open",
        "[((STOPS else input / state.inside) > 1) && (input > 3)] -> Open: State$Make Open state []",
    ),
    (
        "Statement",
        "let require holds = if holds then () else Flick.Defect.defect \"no\"
let slow a b =
  require (b > 0)
  a > 3",
        "Open",
        "[if state.inside > 0 then input > 3 else <`Flick.Defect.defect`, code of the host>] \
         -> Open: State$Make Open state []",
    ),
    (
        "Data",
        "let slow a b = a > b + 1",
        "Open { inside = Int.unsafe_div 1 data.inside }",
        "[input > (state.inside + 1)] \
         -> Open: State$Make Open { inside = STOPS else 1 / state.inside } []",
    ),
    (
        "Function",
        "let slow a b = a > b + 1",
        "Open emit Fetch (fun _ -> Enter 1)",
        "[input > (state.inside + 1)] \
         -> Open: State$Make Open state [Fetch <a function as a part of a value>]",
    ),
    // and one that is known, though its type has no `Eq`
    (
        "Tag",
        "type Mode = Slow | Fast
let mode a b = if a > b then Slow else Fast
let slow a b = mode a b == Slow",
        "Open",
        "[input > state.inside] -> Open: State$Make Open state []",
    ),
];

#[test]
fn unknown_code_stays_in_the_rules() {
    let texts = HIDDEN.map(|(name, code, answer, _)| {
        let text = format!(
            "module App.{name} exposing (Event)

import Int
import Machine exposing (plugin machine)

{code}

machine Door {{
  data {{ inside : Int }}
  initial Closed {{ inside = 0 }}
  state Closed | Open
  event Enter Int
  command Fetch (String -> Event)
  on Closed + Enter n when slow n data.inside -> {answer}
  otherwise reject
  publish model
}}
"
        );
        (name, text)
    });
    let (found, interfaces, _) = compile(&texts.each_ref().map(|(name, text)| (*name, &**text)));
    for (name, _, _, expected) in HIDDEN {
        let module = format!("App.{name}");
        let found = found.iter().find(|found| found.value.module == module);
        let rules = rules(found.expect("a machine"));
        let rule = rules
            .lines()
            .find_map(|l| l.strip_prefix("Closed + Enter "));
        // the library function stops the program when it divides by zero
        let stops = "<`Int.unsafe_div`, which has `Flick.Defect.defect`, code of the host>";
        let expected = expected.replace("STOPS", &format!("if state.inside === 0 then {stops}"));
        assert_eq!(rule, Some(&*expected), "{name}");
        let interface = &interfaces[&module];
        let edge = &interface.machines[0].graph.transitions[0];
        assert_eq!(edge.accepted.len(), 1, "{name}");
        assert_eq!(edge.unsupported.is_empty(), name == "Tag", "{name}");
        let file = write(interface).expect("a file");
        assert_eq!(parse(file.as_bytes(), &module).as_ref(), Ok(interface));
    }
}

#[test]
fn a_machine_written_by_hand_is_read_or_refused() {
    let hand = |name: &str, event: &str, phase: &str| {
        format!(
            "module App.{name} exposing (State, Event, machine)

import Machine exposing (Decision(..))

type Phase = Idle | Busy
type State = Make Phase Int
type Event = Go Int

let rec count n = if n <= 0 then 0 else count (n - 1)
let zero (Go n) = count n == 0

step : State -> {event} -> Decision State Never Never
let step (Make _ n) event = Accepted (Make ({phase}) n) []

let machine = Machine.checked {{
  model = Machine.make {{ initial = Make Idle 0; step; observe = fun (Make phase _) -> {{ phase }} }}
  publish = true
}}
"
        )
    };
    let texts = [
        // code no term says chooses the phase
        (
            "Chosen",
            hand("Chosen", "Event", "if zero event then Busy else Idle"),
        ),
        (
            "Number",
            hand("Number", "Int", "if event == 0 then Busy else Idle"),
        ),
    ];
    let (found, _, _) = compile(&texts.each_ref().map(|(name, text)| (*name, &**text)));
    let [chosen, number] = &found[..] else {
        panic!("two machines: {found:?}");
    };
    let machine = chosen.machine.as_ref().expect("a description");
    for rule in &machine.rules {
        let phases = rule.cases.iter().map(|case| match &case.outcome {
            Outcome::Accepted { phase, .. } => &**phase,
            outcome => panic!("{outcome:?}"),
        });
        assert_eq!(phases.collect::<Vec<_>>(), ["Busy", "Idle"]);
    }
    // no block says what its rules are
    let graph = machine.graph(&|_| true);
    let states = graph.states.iter().map(|state| &*state.name);
    assert_eq!(states.collect::<Vec<_>>(), ["Idle", "Busy"]);
    assert_eq!((graph.rules.len(), graph.transitions.len()), (0, 2));
    let why = machine.unsupported().expect("unsupported code");
    assert!(why.what.contains("calls itself"), "{}", why.what);
    let refused = number.machine.as_ref().expect_err("no inputs to name");
    assert!(
        refused.what.contains("without constructors"),
        "{}",
        refused.what
    );
}

/// The code of a rule names no other constructor of its types.
#[test]
fn a_digest_names_the_types() {
    let digests = |[payload, event, state]: [&str; 3]| {
        let door = |name: &str, payload: &str, event: &str, state: &str| {
            format!(
                "module App.{name} exposing (Event, Badge(..))

import Machine exposing (plugin machine)

type Badge = Guest{payload}

machine Door {{
  data {{ inside : Int }}
  initial Closed {{ inside = 0 }}
  state Closed | Open{state}
  event Enter Badge{event}
  on Closed + Enter _ -> Open
  otherwise reject
}}
"
            )
        };
        let texts = [
            ("Event", door("Event", "", event, "")),
            ("Payload", door("Payload", payload, "", "")),
            ("State", door("State", "", "", state)),
        ];
        let (found, _, _) = compile(&texts.each_ref().map(|(name, text)| (*name, &**text)));
        found
            .into_iter()
            .map(|found| found.digest.expect("a digest"))
    };
    let [before, after] = [["", "", ""], [" | Staff", " | Knock", " | Ajar"]].map(digests);
    for (i, (before, after)) in before.zip(after).enumerate() {
        assert_ne!(before, after, "module {i}");
    }
}

/// Each rule is an arm of one `match`, which must not make the last rules
/// deeper than the first.
#[test]
fn a_machine_may_have_many_rules() {
    let names = |of: &str| (0..14).map(|n| format!("{of}{n}")).collect::<Vec<_>>();
    let (states, events) = (names("S").join(" | "), names("E").join(" | "));
    let mut rules_of = String::new();
    for (from, on) in (0..14).flat_map(|from| (0..14).map(move |on| (from, on))) {
        writeln!(rules_of, "  on S{from} + E{on} -> S{}", (from + on) % 14).expect("text");
    }
    let text = format!(
        "module App.Door exposing (Event)

import Machine exposing (plugin machine)

machine Door {{
  data {{ inside : Int }}
  initial S0 {{ inside = 0 }}
  state {states}
  event {events}
{rules_of}  otherwise reject
}}
"
    );
    let (found, _, place) = read(&[("Door", &text)]);
    assert_eq!(place, None);
    let graph = found.machine.expect("a description").graph(&|_| true);
    assert_eq!(graph.transitions.len(), 14 * 14);
}
