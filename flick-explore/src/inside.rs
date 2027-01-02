//! The single rules that one input runs in a machine with internal events,
//! and why such an input may come to no decision.

use std::mem;

use flick_spec::{Channel, End, Term, Unsupported};
use serde::{Deserialize, Serialize};

use crate::explored::Explored;
use crate::scenario::Occurrence;
use crate::steps::Moment;

/// One rule that ran for an input: that for the input itself, or for an
/// internal event.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Inner {
    pub channel: Channel,
    /// As `Open.Dirty+Save`.
    pub transition: String,
    pub input: Term,
    /// The state after this rule, which is none of the machine's while an
    /// event waits.
    pub after: Moment,
    pub commands: Vec<Term>,
    /// The internal events that wait after it.
    pub waiting: Vec<Term>,
}

/// An input that the machine cannot decide, since its internal events come to
/// no good end. The program answers with a fault and keeps the state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsettled {
    /// The steps to the state in which it is given.
    pub way: Vec<Occurrence>,
    /// What the machine shows of that state.
    pub shown: Term,
    pub channel: Channel,
    pub input: Term,
    pub inside: Vec<Inner>,
    pub fault: Fault,
}

/// Why the internal events of an input come to no good end.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(
    rename_all = "kebab-case",
    rename_all_fields = "kebab-case",
    deny_unknown_fields
)]
pub enum Fault {
    /// After the last rule more events wait than the `queue` of the machine.
    QueueFull { queue: usize },
    /// The machine refuses the first event that waits after the last rule.
    EventRefused { event: Box<Term>, reason: Box<Term> },
    /// More rules run than the `microsteps` of the machine.
    StepsExceeded { microsteps: usize },
    /// The rules from this one on run again and again: the last one leads to
    /// the state and the waiting events that the one before it led to.
    Cycle { again: usize },
}

/// What an input runs, and what is wrong with it.
pub struct Followed {
    pub inside: Vec<Inner>,
    /// The whole state after each of them.
    pub states: Vec<Term>,
    pub fault: Option<Fault>,
    /// Whether the rules were followed to an end.
    pub known: bool,
}

impl Explored<'_> {
    /// The rules that a machine with internal events runs for an input. None
    /// for a machine or a system where one input runs one rule.
    pub fn followed(
        self,
        channel: Channel,
        state: &Term,
        input: &Term,
    ) -> Option<Result<Followed, Unsupported>> {
        let Explored::Machine(machine) = self else {
            return None;
        };
        let chart = machine.chart.as_ref()?;
        let follow = || {
            let found = chart.inside(machine, channel, state, input)?;
            let mut before = machine.show(state)?;
            let (mut inside, mut states) = (Vec::new(), Vec::new());
            for step in found.steps {
                let after = Moment::new(machine, &step.state)?;
                let shown = mem::replace(&mut before, after.shown.clone());
                let rule = self.transition(step.channel, &shown, &step.input);
                inside.push(Inner {
                    channel: step.channel,
                    transition: rule.unwrap_or_default(),
                    input: step.input,
                    after,
                    commands: step.commands,
                    waiting: step.waiting,
                });
                states.push(step.state);
            }
            let first = || inside.last().and_then(|last| last.waiting.first().cloned());
            let known = found.over || found.end != End::Unknown;
            let fault = match found.end {
                End::Again(at) => Some(Fault::Cycle { again: at + 2 }),
                _ if found.over => {
                    inside.truncate(chart.microsteps + 1);
                    Some(Fault::StepsExceeded {
                        microsteps: chart.microsteps,
                    })
                }
                End::Settled | End::Unknown => None,
                End::QueueFull => Some(Fault::QueueFull { queue: chart.queue }),
                End::EventRefused(reason) => first().map(|event| Fault::EventRefused {
                    event: event.into(),
                    reason: reason.into(),
                }),
            };
            Ok(Followed {
                inside,
                states,
                fault,
                known,
            })
        };
        Some(follow())
    }

    /// The rules of an input that the model takes, when there are several.
    pub fn inside(self, channel: Channel, state: &Term, input: &Term) -> Vec<Inner> {
        match self.followed(channel, state, input) {
            Some(Ok(followed)) if followed.inside.len() > 1 => followed.inside,
            _ => Vec::new(),
        }
    }
}
