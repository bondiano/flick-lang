//! What a run by hand is given and what it comes to, as a view gets it.

use std::ops::Not;

use flick_spec::{Channel, Looked, Term};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::awaited::Awaited;
use crate::form::{Forms, Unfit};

/// One input that a person chose.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Choice {
    /// The command that this is what became of. An event has none.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub of: Option<Command>,
    /// An outcome of the first command that waits for it, and of none if no one
    /// does: a search takes any outcome to come at any time.
    #[serde(default, skip_serializing_if = "Not::not")]
    pub free: bool,
    /// As [`Inputs::read`] takes it.
    pub input: Value,
}

/// A command by the step that asked for it, where the start is 0 and the first
/// input 1, and by its place among those of the step. It names a command of
/// this run and nothing that an adapter could be given.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Command {
    pub step: usize,
    pub place: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct Simulated {
    pub forms: Forms,
    pub start: Moment,
    #[serde(skip)]
    pub(crate) shown: Term,
    /// What the start asks for, by the state whose entering does.
    pub asked: Vec<Part>,
    pub steps: Vec<Step>,
    /// The commands whose outcome the machine may take, in their order.
    pub awaited: Vec<Waits>,
    /// Why the choices after the last step are no part of the run.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stopped: Option<Stopped>,
    /// The run as a scenario of a spec. Empty when it has an outcome that no
    /// command waits for, since no scenario can say that.
    pub scenario: String,
}

/// What the machine shows of a state.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Moment {
    /// With the states around it, `Open.Dirty`.
    pub phase: String,
    pub fields: Vec<Held>,
}

/// A field of the state that is not the phase.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Held {
    pub label: String,
    pub value: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct Step {
    pub channel: Channel,
    pub input: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub of: Option<Command>,
    pub answer: Answer,
    pub after: Moment,
    /// Whether the state changed in something that the machine does not show.
    pub hidden: bool,
    pub commands: Vec<String>,
    /// The rules that were asked, one input after another: the first is this
    /// one and the others are events that the machine raised.
    pub inside: Vec<Inner>,
    #[serde(skip)]
    pub(crate) own: Own,
}

/// A step with all that types hide, for whoever compares it.
#[derive(Debug, Clone)]
pub struct Own {
    pub input: Term,
    pub refused: Option<Term>,
    pub commands: Vec<Term>,
    pub answer: Answer,
    /// What the machine shows after it.
    pub shown: Term,
}

/// What became of an input. The state stays after all but the first.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "is", rename_all = "kebab-case")]
pub enum Answer {
    Accepted,
    /// Why, as a refusal of the machine.
    Rejected {
        why: String,
    },
    /// The command had its outcome, or was asked for again, so the machine
    /// never saw this one.
    Late {
        why: &'static str,
    },
    /// More internal events wait than may.
    QueueFull {
        queue: usize,
    },
    /// The machine refuses an internal event.
    EventRefused {
        event: String,
        why: String,
    },
    /// An event still waits after as many rules as may run.
    StepsExceeded {
        microsteps: usize,
    },
    /// The rules from this one on run again and again.
    Cycle {
        again: usize,
    },
}

impl Answer {
    /// Why the machine did not take the input, as a program writes it: of a
    /// fault it has only the name. None where there is nothing to write.
    pub(crate) fn refusal(&self) -> Option<&str> {
        match self {
            Answer::Accepted | Answer::Late { .. } => None,
            Answer::Rejected { why } => Some(why),
            Answer::QueueFull { .. } => Some("QueueFull"),
            Answer::EventRefused { .. } => Some("EventRefused"),
            Answer::StepsExceeded { .. } | Answer::Cycle { .. } => Some("StepsExceeded"),
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct Inner {
    pub channel: Channel,
    pub input: String,
    /// The states that were active, the innermost first, with what the rule of
    /// each made of the input. Empty where the machine has no such rules.
    pub looked: Vec<Looked>,
    /// What the rule that took it asked for.
    pub parts: Vec<Part>,
    /// The internal events that wait after it.
    pub waiting: Vec<String>,
    /// The state after it, which is not the machine's while an event waits.
    pub after: Moment,
}

/// One part of a rule: leaving states, the rule itself, entering states.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Part {
    pub of: Of,
    /// The state that is left or entered.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub state: Option<String>,
    /// What it asks for.
    pub commands: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Of {
    Exit,
    Rule,
    Entry,
}

/// A command that a completion may be of.
#[derive(Debug, Clone, Serialize)]
pub struct Waits {
    pub command: Command,
    pub text: String,
    /// The names of the completions.
    pub outcomes: Vec<String>,
    /// The step after which any outcome of it is late.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub settled: Option<usize>,
    #[serde(skip)]
    pub(crate) name: String,
    #[serde(skip)]
    pub(super) awaited: Awaited,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "is", rename_all = "kebab-case")]
pub enum Stopped {
    /// What was chosen is no input of the machine.
    Unfit(Unfit),
    /// It is an outcome of a command that the run has not, or not of that one.
    NoCommand,
    /// The rules have no description for it.
    Unknown { what: String },
    /// There are more than [`super::LONGEST`], or the steps before are too large.
    TooLong,
}
