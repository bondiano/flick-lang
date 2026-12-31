//! An upload client that a check gives the channel of `Machine.Channel`: late
//! answers, copies, full queues, and the way back to the smaller model.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use flick_explore::{Explored, Finding, search};
use flick_spec::Term;

use crate::handled::gives;
use crate::specs::{read_with, upload};
use crate::systems::{checked, slice};

const CLIENT: &str = include_str!("channels/Client.fl");
const IMPORTS: &str = "import App.Client as Client exposing (Answer(..))
import Machine.Channel as Channel exposing (Choice(..), Place(..))
";
const BOUNDED: &str = "Channel.bounded {
    capacity = 2
    attempts = 3
    duplicates = true
  }";

fn modules() -> [(&'static str, String); 2] {
    [("Upload", upload()), ("Client", CLIENT.to_owned())]
}

/// The clauses for a client that a channel answers.
fn rules(client: &str, clauses: &str) -> String {
    format!(
        "{IMPORTS}
spec UploadSafety for Upload {{
  adapter Client.{client}
  model Wire = {BOUNDED}
{clauses}
}}
"
    )
}

/// The program prints the same on every target: `tests/run/machine/channel.fl`.
#[test]
fn a_channel_answers_a_check_as_it_does_the_program() {
    gives(
        include_str!("../../../tests/run/machine/channel.fl"),
        include_str!("../../../tests/run/machine/channel.stdout"),
    );
}

/// A refusal of the first attempt that comes twice. Only the client that looks
/// whose it is keeps the second attempt.
#[test]
fn a_copy_of_the_first_refusal_reaches_the_client() {
    let copied = "    start
    send Publish
    send Wire (Create First Refused)
    send Wire (Deliver First)
    send Publish
    send Wire (Repeat First)
    send Wire (Deliver First)";
    let volatile = format!(
        "  scenario \"the client looks whose it is\" {{
{copied}
    expect commands [StaleAttempt 1]
    expect phase Publishing
    send Publish expect rejected Unhandled
    expect state.recipient.pending == [2]
  }}
  scenario \"in doubt\" {{
    start
    send Publish
    send Cancel
    send Wire (Create First Stored)
    send Publish expect rejected Unhandled
    send Wire (Deliver First)
    expect phase Published
  }}
  invariant \"one outstanding commit\" on state = state.recipient.pending_count <= 1"
    );
    let faulty = format!(
        "  scenario \"the client takes any answer\" {{
{copied}
    expect phase Sealed
    send Publish
    expect state.recipient.pending == [2, 3]
  }}
  invariant \"one outstanding commit\" on state = state.recipient.pending_count <= 1"
    );
    let both = [("volatile", volatile), ("faulty", faulty)]
        .map(|(client, clauses)| checked(&modules(), &rules(client, &clauses)));
    insta::assert_snapshot!(both.join("\n\n"));
}

/// The answer has to be made, and it has to arrive. Neither follows from the
/// other, and a cancelled client waits for ever without one of them.
#[test]
fn a_client_in_doubt_needs_an_answer_made_and_delivered() {
    let temporal = "  temporal \"resolution\" =
    phase Uncertain leads_to (phase Sealed or phase Published)";
    let fair = |kinds: &[&str]| {
        let fair = kinds
            .iter()
            .map(|kind| format!("\n  fairness weak Wire.{kind}"));
        temporal.to_owned() + &fair.collect::<String>()
    };
    let all: Vec<_> = [&[][..], &["deliver"], &["create"], &["create", "deliver"]]
        .iter()
        .map(|kinds| {
            let found = checked(&modules(), &rules("volatile", &fair(kinds)));
            format!("{kinds:?}\n{found}")
        })
        .collect();
    insta::assert_snapshot!(all.join("\n\n"));
}

/// The smaller model of `examples/verified-upload` has one action where the
/// channel has several: a refusal is made and arrives at once, and so does its
/// copy. It knows a copy of the first refusal alone, and an answer to a client
/// in doubt says that the upload is stored.
#[test]
fn the_smaller_model_is_what_is_left_of_the_channel() {
    for (client, correlate) in [("volatile", true), ("faulty", false)] {
        let of = modules();
        let of = of.each_ref().map(|(name, text)| (*name, &**text));
        let found = read_with(&of, &rules(client, ""), |machine, reader, spec, _| {
            search(Explored::of(machine, spec), reader, spec)
        });
        assert_eq!(found.findings, [Finding::VerifiedFinite], "{client}");
        let reached = found.reached;
        let steps: BTreeMap<(usize, String), usize> = (reached.steps.iter())
            .map(|step| {
                let input = reached.inputs[step.input].1.to_string();
                ((step.from, input), step.to)
            })
            .collect();
        let mut projected = BTreeSet::new();
        let mut seen = BTreeSet::from([0]);
        let mut waiting = VecDeque::from([0]);
        while let Some(at) = waiting.pop_front() {
            let from = Small::of(&reached.states[at]);
            projected.insert(from.shown());
            for (action, way) in from.actions() {
                let to = way
                    .iter()
                    .fold(at, |at, input| steps[&(at, input.to_owned())]);
                let after = Small::of(&reached.states[to]);
                projected.insert(format!("{} {action} {}", from.shown(), after.shown()));
                if seen.insert(to) {
                    waiting.push_back(to);
                }
            }
        }
        let by_hand: BTreeSet<String> = slice(correlate).into_keys().collect();
        assert_eq!(projected, by_hand, "{client}");
    }
}

/// What the smaller model has of a state of the client with its channel.
struct Small {
    phase: String,
    issued: String,
    pending: Vec<String>,
    copies: Vec<String>,
    ready: bool,
}

impl Small {
    fn of(state: &Term) -> Self {
        let traffic = state.clone().field("wire").field("now");
        let attempts = |label: &str| -> Vec<String> {
            let Term::List(messages) = traffic.clone().field(label) else {
                panic!("a list of messages: {label}");
            };
            let attempt = |message: Term| message.field("attempt").to_string();
            messages.into_iter().map(attempt).collect()
        };
        let Term::Con(phase, _) = state.clone().field("client").field("phase") else {
            panic!("a phase");
        };
        Small {
            phase: phase.name,
            issued: state.clone().field("issued").to_string(),
            pending: attempts("pending"),
            copies: attempts("again"),
            ready: !attempts("coming").is_empty(),
        }
    }

    fn copy(&self) -> bool {
        self.copies.first().is_some_and(|attempt| attempt == "1")
    }

    /// Its actions, each as steps of the client and of the channel.
    fn actions(&self) -> Vec<(&'static str, Vec<String>)> {
        let own = self
            .pending
            .iter()
            .position(|attempt| *attempt == self.issued);
        let answer = |answer: &str| {
            let place = ["First", "Second", "Third"][own?];
            Some(format!("Wire (Create {place} {answer})"))
        };
        let arrives = "Wire (Deliver First)".to_owned();
        let mut actions = Vec::new();
        match &*self.phase {
            "Sealed" if self.issued != "3" => {
                actions.push(("Publish", vec!["Publish".to_owned()]));
            }
            "Publishing" => {
                if let Some(refused) = answer("Refused") {
                    actions.push(("Reject", vec![refused, arrives.clone()]));
                }
                if self.copy() {
                    let copied = "Wire (Repeat First)".to_owned();
                    actions.push(("RepeatFirst", vec![copied, arrives]));
                }
                actions.push(("Cancel", vec!["Cancel".to_owned()]));
            }
            "Uncertain" if self.ready => actions.push(("Deliver", vec![arrives])),
            "Uncertain" => {
                let stored = answer("Stored").expect("an attempt in doubt is open");
                actions.push(("Create", vec![stored]));
            }
            _ => {}
        }
        actions
    }

    fn shown(&self) -> String {
        let Small {
            phase,
            issued,
            pending,
            ready,
            ..
        } = self;
        let pending = pending.len();
        format!("{phase} {issued} {pending} {} {ready}", self.copy())
    }
}
