//! A run of a machine that a person leads: each input is one that they chose,
//! and the answer to it is that of the rules. Nothing is sent anywhere. The
//! same choices give the same run, so whoever shows it keeps the choices and
//! asks again for another end of them.

use std::iter::successors;

use flick_spec::outline::{Ask, Target};
use flick_spec::{
    Channel, Decision, Levels, Looked, Machine, Path, Place, Reader, Term, Unsupported, phase_of,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::awaited::Awaited;
use crate::explored::Explored;
use crate::form::{Forms, Inputs, Unfit};
use crate::inside::Fault;
use crate::value::refused;
use crate::written::written;

/// More inputs than these are not run.
pub const LONGEST: usize = 500;

/// One input that a person chose.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Choice {
    /// The command that this is what became of. An event has none.
    #[serde(default)]
    pub of: Option<Command>,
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
    /// What the start asks for, by the state whose entering does.
    pub asked: Vec<Part>,
    pub steps: Vec<Step>,
    /// The commands whose outcome the machine may take, in their order.
    pub awaited: Vec<Waits>,
    /// Why the choices after the last step are no part of the run.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stopped: Option<Stopped>,
    /// The run as a scenario of a spec.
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
    awaited: Awaited,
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
    /// There are more than [`LONGEST`].
    TooLong,
}

/// Runs the choices from the start of the machine, up to the first that it
/// cannot be given.
pub fn simulate(
    inputs: Inputs<'_>,
    reader: &mut Reader<'_>,
    levels: Option<&Levels>,
    choices: &[Choice],
) -> Result<Simulated, Unsupported> {
    let machine = inputs.machine;
    let model = Explored::Machine(machine);
    let state = machine.initial.clone();
    let shown = machine.show(&state)?;
    let commands = model.asked()?;
    let start = moment(machine, &shown);
    let mut run = Run {
        inputs,
        reader,
        levels,
        state,
        shown,
        awaited: Vec::new(),
        steps: Vec::new(),
    };
    run.asks(0, &commands);
    let stopped = choices.iter().enumerate().find_map(|(i, choice)| match i {
        LONGEST.. => Some(Stopped::TooLong),
        _ => run.take(choice).err(),
    });
    let entered = entering(machine, &active(&start.phase), 0);
    Ok(Simulated {
        forms: inputs.forms(),
        asked: parts(entered, &texts(&commands)),
        scenario: written((&start, &commands), &run.steps, &run.awaited, &run.shown),
        start,
        steps: run.steps.into_iter().map(|(_, step)| step).collect(),
        awaited: run.awaited,
        stopped,
    })
}

struct Run<'m, 'r, 'a> {
    inputs: Inputs<'m>,
    reader: &'r mut Reader<'a>,
    levels: Option<&'r Levels>,
    state: Term,
    shown: Term,
    awaited: Vec<Waits>,
    steps: Vec<(Given, Step)>,
}

/// What a step was given and what it made, before it became text.
pub struct Given {
    pub input: Term,
    pub refused: Option<Term>,
    pub commands: Vec<Term>,
}

impl Run<'_, '_, '_> {
    fn take(&mut self, choice: &Choice) -> Result<(), Stopped> {
        let channel = match choice.of {
            Some(_) => Channel::Completion,
            None => Channel::Event,
        };
        let input = self.inputs.read(channel, &choice.input);
        let input = input.map_err(Stopped::Unfit)?;
        let late = match choice.of {
            Some(command) => self.late(command, &input)?,
            None => None,
        };
        let machine = self.inputs.machine;
        let mut given = Given {
            input,
            refused: None,
            commands: Vec::new(),
        };
        let mut step = Step {
            channel,
            input: given.input.to_string(),
            of: choice.of,
            answer: Answer::Accepted,
            after: moment(machine, &self.shown),
            hidden: false,
            commands: Vec::new(),
            inside: Vec::new(),
        };
        if let Some(why) = late {
            step.answer = Answer::Late { why };
        } else {
            let unknown = |why: Unsupported| Stopped::Unknown { what: why.what };
            let after = self
                .decide(channel, &mut given, &mut step)
                .map_err(unknown)?;
            if let Some((state, shown)) = after {
                step.after = moment(machine, &shown);
                step.hidden = self.shown == shown && self.state != state;
                (self.state, self.shown) = (state, shown);
                self.settle(choice.of, &given.commands);
                self.asks(self.steps.len() + 1, &given.commands);
            }
        }
        step.commands = texts(&given.commands);
        self.steps.push((given, step));
        Ok(())
    }

    /// Why an outcome of the command never reaches the machine, if it does not.
    fn late(&self, command: Command, outcome: &Term) -> Result<Option<&'static str>, Stopped> {
        let of = self.awaited.iter().find(|one| one.command == command);
        let of = of.ok_or(Stopped::NoCommand)?;
        match outcome {
            Term::Con(con, _) if of.outcomes.contains(&con.name) => {}
            _ => return Err(Stopped::NoCommand),
        }
        Ok(of.awaited.settled.then(|| of.awaited.why_late()))
    }

    /// The state after the input and what the machine shows of it, or nothing
    /// when the state stays.
    fn decide(
        &mut self,
        channel: Channel,
        given: &mut Given,
        step: &mut Step,
    ) -> Result<Option<(Term, Term)>, Unsupported> {
        let machine = self.inputs.machine;
        let model = Explored::Machine(machine);
        let followed = model.followed(channel, &self.state, &given.input);
        let followed = followed.transpose()?;
        if let Some(followed) = &followed {
            if !followed.known {
                return Err(Unsupported {
                    what: "internal events that come to no end in the first rules".into(),
                    at: Place::default(),
                });
            }
            let (mut state, mut shown) = (self.state.clone(), self.shown.clone());
            // the rule after the last one that may run is there for a report
            let run = match followed.fault {
                Some(Fault::StepsExceeded { microsteps }) => microsteps,
                _ => followed.inside.len(),
            };
            for (one, next) in followed.inside.iter().zip(&followed.states).take(run) {
                let asked = (one.channel, &state, &shown, &one.input);
                let waiting = texts(&one.waiting);
                let inner = self.inner(asked, &one.after.shown, &one.commands, waiting);
                step.inside.push(inner);
                state = next.clone();
                shown = one.after.shown.clone();
            }
            if let Some(fault) = &followed.fault {
                if let Fault::EventRefused { event, .. } = fault {
                    let asked = (Channel::Internal, &state, &shown, &**event);
                    let waiting = step.inside.last().map_or(&[][..], |last| &last.waiting);
                    let waiting = waiting.iter().skip(1).cloned().collect();
                    let inner = self.inner(asked, &shown, &[], waiting);
                    step.inside.push(inner);
                }
                step.answer = halt(fault);
                return Ok(None);
            }
        }
        match model.decide(self.reader, channel, &self.state, &given.input)? {
            Decision::Rejected(why) => {
                if step.inside.is_empty() {
                    let (state, shown) = (self.state.clone(), self.shown.clone());
                    let asked = (channel, &state, &shown, &given.input);
                    let inner = self.inner(asked, &shown, &[], Vec::new());
                    step.inside.push(inner);
                }
                step.answer = Answer::Rejected { why: refused(&why) };
                given.refused = Some(why);
                Ok(None)
            }
            Decision::Accepted { state, commands } => {
                let shown = machine.show(&state)?;
                if step.inside.is_empty() {
                    let (before, was) = (self.state.clone(), self.shown.clone());
                    let asked = (channel, &before, &was, &given.input);
                    let inner = self.inner(asked, &shown, &commands, Vec::new());
                    step.inside.push(inner);
                }
                given.commands = commands;
                Ok(Some((state, shown)))
            }
        }
    }

    /// One rule: which states were asked, and which part of it asked for each
    /// command.
    fn inner(
        &mut self,
        (channel, state, shown, input): (Channel, &Term, &Term, &Term),
        after: &Term,
        commands: &[Term],
        waiting: Vec<String>,
    ) -> Inner {
        let machine = self.inputs.machine;
        let before = phase(machine, shown);
        let after = moment(machine, after);
        let looked = self.levels.and_then(|levels| {
            let at = (channel, &*before);
            levels.looked(self.reader, &machine.outline, at, (state, input))
        });
        let looked = looked.unwrap_or_default();
        let taken = looked
            .iter()
            .find(|one| one.answer == flick_spec::Answer::Taken);
        let rule = taken.and_then(|one| one.rule.as_ref());
        let rule = rule.and_then(|id| machine.outline.rules.iter().find(|rule| rule.id == *id));
        let from = rule.map_or_else(Vec::new, |rule| {
            let (left, entered) = (active(&before), active(&after.phase));
            let same = left.iter().zip(&entered).take_while(|(a, b)| a == b);
            let kept = match &rule.target {
                Target::Stay | Target::Reject => left.len(),
                Target::Enter(_) => same.count(),
                Target::Reenter(name) => same.count().min(name.split('.').count() - 1),
            };
            let exits = left.iter().skip(kept).rev();
            let exits =
                exits.map(|name| (Of::Exit, Some(name.clone()), emits(machine, name, false)));
            let own = rule.asks.iter().filter(|ask| matches!(ask, Ask::Emit(_)));
            let mut from: Vec<_> = exits.collect();
            from.push((Of::Rule, None, own.count()));
            from.extend(entering(machine, &entered, kept));
            from
        });
        Inner {
            channel,
            input: input.to_string(),
            looked,
            parts: parts(from, &texts(commands)),
            waiting,
            after,
        }
    }

    fn settle(&mut self, own: Option<Command>, commands: &[Term]) {
        let now = (&self.state, &self.shown);
        let step = self.steps.len() + 1;
        for one in &mut self.awaited {
            let own = own == Some(one.command);
            one.awaited.after(self.inputs.machine, now, commands, own);
            if one.awaited.settled {
                one.settled.get_or_insert(step);
            }
        }
    }

    /// Keeps the commands of a step that may have an outcome.
    fn asks(&mut self, step: usize, commands: &[Term]) {
        let machine = self.inputs.machine;
        for (place, command) in commands.iter().enumerate() {
            let Term::Con(con, _) = command else { continue };
            let outcomes = machine.settles.iter().filter(|(_, of)| **of == con.name);
            let outcomes: Vec<_> = outcomes.map(|(outcome, _)| outcome.clone()).collect();
            if outcomes.is_empty() {
                continue;
            }
            let awaited = Awaited::new(machine, &self.state, &self.shown, con.name.clone());
            self.awaited.push(Waits {
                command: Command { step, place },
                text: command.to_string(),
                outcomes,
                settled: awaited.settled.then_some(step),
                name: con.name.clone(),
                awaited,
            });
        }
    }
}

fn phase(machine: &Machine, shown: &Term) -> String {
    phase_of(&machine.phases, &shown.clone().field("phase"))
}

fn moment(machine: &Machine, shown: &Term) -> Moment {
    let fields = match shown {
        Term::Record(fields) => fields.as_slice(),
        _ => &[],
    };
    let rest = fields.iter().filter(|(label, _)| label != "phase");
    let written = Path(&shown.clone().field("phase")).to_string();
    let phase = phase(machine, shown);
    let held = |label: &str, value: String| Held {
        label: label.to_owned(),
        value,
    };
    let own = (written != phase).then(|| held("phase", written));
    let rest = rest.map(|(label, value)| held(label, value.to_string()));
    Moment {
        phase,
        fields: own.into_iter().chain(rest).collect(),
    }
}

/// The active states of a phase, the outermost first.
fn active(phase: &str) -> Vec<String> {
    let around = successors(Some(phase), |at| {
        at.rsplit_once('.').map(|(around, _)| around)
    });
    let mut names: Vec<_> = around.map(str::to_owned).collect();
    names.reverse();
    names
}

fn emits(machine: &Machine, state: &str, entering: bool) -> usize {
    let state = machine.outline.states.iter().find(|one| one.name == state);
    let asks = state.map(|state| if entering { &state.entry } else { &state.exit });
    let emitted = asks.into_iter().flatten();
    emitted.filter(|ask| matches!(ask, Ask::Emit(_))).count()
}

/// A part of a rule, and how many commands it asks for.
type Asks = (Of, Option<String>, usize);

/// The states that are entered after the first `kept` of the active ones, each
/// with the number of commands that it asks for.
fn entering(machine: &Machine, active: &[String], kept: usize) -> Vec<Asks> {
    let entered = active.iter().skip(kept);
    entered
        .map(|name| (Of::Entry, Some(name.clone()), emits(machine, name, true)))
        .collect()
}

/// The commands by the part that asked for each. All are of the rule where
/// the numbers do not add up.
fn parts(from: Vec<Asks>, commands: &[String]) -> Vec<Part> {
    let all: usize = from.iter().map(|(_, _, count)| count).sum();
    let from = match commands.len() {
        len if len == all => from,
        len => vec![(Of::Rule, None, len)],
    };
    let mut rest = commands;
    let part = |(of, state, count)| {
        let (own, after) = rest.split_at(count);
        rest = after;
        Part {
            of,
            state,
            commands: own.to_vec(),
        }
    };
    from.into_iter().map(part).collect()
}

fn texts(terms: &[Term]) -> Vec<String> {
    terms.iter().map(Term::to_string).collect()
}

fn halt(fault: &Fault) -> Answer {
    match fault {
        Fault::QueueFull { queue } => Answer::QueueFull { queue: *queue },
        Fault::EventRefused { event, reason } => Answer::EventRefused {
            event: event.to_string(),
            why: reason.to_string(),
        },
        Fault::StepsExceeded { microsteps } => Answer::StepsExceeded {
            microsteps: *microsteps,
        },
        Fault::Cycle { again } => Answer::Cycle { again: *again },
    }
}
