//! The single rules of a machine that tells itself events. One decision of it
//! may run several of them; [`Chart::inside`] shows each in its order, and
//! how the last one ends the decision.
//!
//! A value of the marked type is a constructor over a record of
//!
//! - `start`, what entering the first state asks for and raises
//! - `ask` and `report`, what one rule makes of an event or a completion
//! - `inside`, a record of `tell`, the same for an internal event, `queue`,
//!   how many of these may wait, and `microsteps`, how many rules may run
//! - `places` and `rules`, which [`Outline`](crate::outline::Outline) reads
//!
//! and the first six arguments of the type are the types of the state, the
//! event, the completion, the internal event, the command and the reason. What
//! a rule makes is `Moved` over a decision and the events raised, or `Passed`
//! over a refusal.

use std::collections::HashMap;

use flick_ir::{Lit, Span, TypeRef};
use serde::{Deserialize, Serialize};

use crate::decide::{Decision, one_rule};
use crate::layout::Layout;
use crate::machine::{Case, Channel, Machine, Rule, missing};
use crate::read::Reader;
use crate::term::{Term, Unsupported};

/// How many rules are followed for a state that repeats, past the limit of
/// the machine.
const LONGEST: usize = 1_000;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Chart {
    /// The type of what the machine tells itself.
    pub internal: TypeRef,
    /// The type of the reasons of its rules. That of the machine is another
    /// one when an input may also end in a fault.
    pub reason: TypeRef,
    /// How many internal events may wait.
    pub queue: usize,
    /// How many rules one input may run.
    pub microsteps: usize,
    /// What the start makes of the first state.
    pub start: Case,
    /// What one rule does, for the internal events as well.
    pub rules: Vec<Rule>,
}

/// One rule that ran inside a decision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Microstep {
    pub channel: Channel,
    pub input: Term,
    /// The state after it.
    pub state: Term,
    pub commands: Vec<Term>,
    /// The internal events that wait after it.
    pub waiting: Vec<Term>,
}

/// The rules that an input ran. Those past `microsteps` run in no program:
/// they show whether the input ends at all.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Inside {
    pub steps: Vec<Microstep>,
    pub end: End,
    /// Whether more rules would run than the machine lets.
    pub over: bool,
}

impl Inside {
    /// The decision that the rules come to, when it is no refusal.
    pub(crate) fn accepted(mut self) -> Option<Decision> {
        if self.over || self.end != End::Settled {
            return None;
        }
        let state = self.steps.last()?.state.clone();
        let commands = self
            .steps
            .iter_mut()
            .flat_map(|step| step.commands.drain(..));
        Some(Decision::Accepted {
            commands: commands.collect(),
            state,
        })
    }
}

/// How the rules that an input ran come to an end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum End {
    /// No internal event waits, or the machine refuses the input itself.
    Settled,
    /// More events wait than there is room for.
    QueueFull,
    /// The machine refuses the first of the events that wait, for this reason.
    EventRefused(Term),
    /// The state and what waits are those after the step at this place, so
    /// the same rules run for ever.
    Again(usize),
    /// Nothing of this in the first steps.
    Unknown,
}

impl Chart {
    /// `types` are the arguments of the type, and `parts` the record.
    pub(crate) fn new(
        reader: &mut Reader<'_>,
        layout: &Layout,
        types: &[TypeRef],
        parts: Term,
        at: Span,
    ) -> Result<Chart, Unsupported> {
        let [_, event, completion, internal, _, reason, ..] = types else {
            return Err(missing("internal events of another shape", Some(at)));
        };
        let inside = parts.clone().field("inside");
        let limit = |label: &str| match inside.clone().field(label) {
            Term::Lit(Lit::Int(limit)) => usize::try_from(limit).ok(),
            _ => None,
        };
        let (Some(queue), Some(microsteps)) = (limit("queue"), limit("microsteps")) else {
            return Err(missing("limits that are not known", Some(at)));
        };
        let mut start = layout.cases(parts.clone().field("start"));
        let (Some(start), true) = (start.pop(), start.is_empty()) else {
            return Err(missing("a start that depends on a condition", Some(at)));
        };
        let rules = [
            (Channel::Event, &parts.clone().field("ask"), event),
            (Channel::Completion, &parts.field("report"), completion),
            (Channel::Internal, &inside.field("tell"), internal),
        ];
        Ok(Chart {
            internal: internal.clone(),
            reason: reason.clone(),
            queue,
            microsteps,
            start,
            rules: layout.rules(reader, &rules, at),
        })
    }

    /// The rules that `machine` runs for an input in a state, one after
    /// another.
    pub fn inside(
        &self,
        machine: &Machine,
        channel: Channel,
        state: &Term,
        input: &Term,
    ) -> Result<Inside, Unsupported> {
        let mut steps: Vec<Microstep> = Vec::new();
        // the places of the states, by their text: a text may stand for two
        let mut known: HashMap<String, Vec<usize>> = HashMap::new();
        let mut over = false;
        let (mut channel, mut input, mut state) = (channel, input.clone(), state.clone());
        let mut waiting = Vec::new();
        let end = loop {
            let shown = machine.show(&state)?;
            let (decision, raised) = one_rule(
                (&self.rules, &machine.phases),
                channel,
                &shown,
                &state,
                &input,
            )?;
            let (next, commands) = match decision {
                Decision::Accepted { state, commands } => (state, commands),
                Decision::Rejected(_) if steps.is_empty() => break End::Settled,
                Decision::Rejected(why) => break End::EventRefused(why),
            };
            if !steps.is_empty() {
                waiting.remove(0);
            }
            waiting.extend(raised);
            let now = steps.len();
            steps.push(Microstep {
                channel,
                input,
                state: next.clone(),
                commands,
                waiting: waiting.clone(),
            });
            let Some(first) = waiting.first() else {
                break End::Settled;
            };
            if waiting.len() > self.queue {
                break End::QueueFull;
            }
            over |= steps.len() == self.microsteps;
            let same = known.entry(next.to_string()).or_default();
            let again = |&&at: &&usize| steps[at].state == next && steps[at].waiting == waiting;
            if let Some(&at) = same.iter().find(again) {
                break End::Again(at);
            }
            if steps.len() == LONGEST {
                break End::Unknown;
            }
            same.push(now);
            (channel, input, state) = (Channel::Internal, first.clone(), next);
        };
        Ok(Inside { steps, end, over })
    }
}
