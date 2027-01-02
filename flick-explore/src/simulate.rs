//! A run of a machine that a person leads: each input is one that they chose,
//! and the answer to it is that of the rules. Nothing is sent anywhere. The
//! same choices give the same run, so whoever shows it keeps the choices and
//! asks again for another end of them.

mod told;

use std::iter::successors;

use flick_spec::outline::{Ask, Target};
use flick_spec::{
    Channel, Decision, Levels, Machine, Path, Place, Reader, Term, Unsupported, phase_of,
};
use serde::Serialize;

use crate::awaited::{Awaited, Here};
use crate::explored::Explored;
use crate::form::Inputs;
use crate::inside::Fault;
use crate::value::refused;
use crate::written::written;

use told::Own;
pub use told::{
    Answer, Choice, Command, Held, Inner, Moment, Of, Part, Simulated, Step, Stopped, Waits,
};

/// More inputs than these are not run.
pub const LONGEST: usize = 5_000;

/// Nor is an input after steps that already have this many bytes of JSON.
const LARGEST: usize = 4_000_000;

/// Nor one after states and commands that take this much memory, counted again
/// in each step: a view may see nothing of them.
pub(crate) const HELD: usize = 40_000_000;

/// How much of it a step takes.
pub(crate) fn held(state: &Term, commands: &[Term]) -> usize {
    state.bytes() + commands.iter().map(Term::bytes).sum::<usize>()
}

/// Runs the choices from the start of the model, up to the first that it
/// cannot be given.
pub fn simulate(
    inputs: Inputs<'_>,
    reader: &mut Reader<'_>,
    levels: Option<&Levels>,
    choices: &[Choice],
) -> Result<Simulated, Unsupported> {
    let model = inputs.model;
    let state = model.initial().clone();
    let shown = model.show(reader, &state)?;
    let commands = model.asked()?;
    let start = moment(inputs, &shown);
    let mut run = Run {
        inputs,
        reader,
        levels,
        state,
        shown: shown.clone(),
        awaited: Vec::new(),
        steps: Vec::new(),
        size: 0,
        held: 0,
    };
    run.asks(0, &commands);
    let stopped = choices.iter().enumerate().find_map(|(i, choice)| match i {
        LONGEST.. => Some(Stopped::TooLong),
        _ if run.size > LARGEST || run.held >= HELD => Some(Stopped::TooLong),
        _ => run.take(choice).err(),
    });
    let entered = match model {
        Explored::Machine(machine) => entering(machine, &active(&start.phase), 0),
        // the machine has started before the system did
        Explored::System(_) => Vec::new(),
    };
    Ok(Simulated {
        forms: inputs.forms(),
        asked: parts(entered, &texts(inputs, &commands)),
        scenario: written(
            inputs,
            (&start, &commands),
            &run.steps,
            &run.awaited,
            &run.shown,
        ),
        start,
        shown,
        steps: run.steps,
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
    steps: Vec<Step>,
    /// How many bytes the steps have for whoever asked.
    size: usize,
    /// How much memory their states and commands take.
    held: usize,
}

impl Run<'_, '_, '_> {
    fn take(&mut self, choice: &Choice) -> Result<(), Stopped> {
        let channel = if choice.of.is_some() || choice.free {
            Channel::Completion
        } else {
            Channel::Event
        };
        let input = self.inputs.read(channel, &choice.input);
        let input = input.map_err(Stopped::Unfit)?;
        let of = if choice.free {
            self.waits(&input)
        } else {
            choice.of
        };
        let late = match of {
            Some(command) => self.late(command, &input)?,
            None => None,
        };
        let inputs = self.inputs;
        let mut step = Step {
            channel,
            input: inputs.seen(&input).to_string(),
            of,
            answer: Answer::Accepted,
            after: moment(inputs, &self.shown),
            hidden: false,
            commands: Vec::new(),
            inside: Vec::new(),
            own: Own {
                input,
                refused: None,
                commands: Vec::new(),
                answer: Answer::Accepted,
                shown: self.shown.clone(),
            },
        };
        if let Some(why) = late {
            step.answer = Answer::Late { why };
            step.own.answer = step.answer.clone();
        } else {
            let unknown = |why: Unsupported| Stopped::Unknown { what: why.what };
            let after = self.decide(channel, &mut step).map_err(unknown)?;
            if let Some((state, shown)) = after {
                step.after = moment(inputs, &shown);
                step.hidden = self.shown == shown && self.state != state;
                step.own.shown = shown.clone();
                (self.state, self.shown) = (state, shown);
                self.settle(of, &step.own.commands);
                self.asks(self.steps.len() + 1, &step.own.commands);
            }
        }
        self.held += held(&self.state, &step.own.commands);
        step.commands = texts(inputs, &step.own.commands);
        self.size += size(&step);
        self.steps.push(step);
        Ok(())
    }

    /// The first command that waits for the outcome.
    fn waits(&self, outcome: &Term) -> Option<Command> {
        let Term::Con(con, _) = outcome else {
            return None;
        };
        let mut waits = self.awaited.iter().filter(|one| !one.awaited.settled);
        let of = waits.find(|one| one.outcomes.contains(&con.name))?;
        Some(of.command)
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
        step: &mut Step,
    ) -> Result<Option<(Term, Term)>, Unsupported> {
        let model = self.inputs.model;
        let followed = model.followed(channel, &self.state, &step.own.input);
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
            let mut inside = self.size;
            for (one, next) in followed.inside.iter().zip(&followed.states).take(run) {
                if inside > LARGEST {
                    return Err(Unsupported {
                        what: "a step with more in it than a view can show".into(),
                        at: Place::default(),
                    });
                }
                let asked = (one.channel, &state, &shown, &one.input);
                let waiting = texts(self.inputs, &one.waiting);
                let inner = self.inner(asked, &one.after.shown, &one.commands, waiting);
                inside += size(&inner);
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
                step.answer = halt(self.inputs, fault);
                step.own.answer = halt(self.inputs.open(), fault);
                return Ok(None);
            }
        }
        match model.decide(self.reader, channel, &self.state, &step.own.input)? {
            Decision::Rejected(why) => {
                if step.inside.is_empty() {
                    let (state, shown) = (self.state.clone(), self.shown.clone());
                    let asked = (channel, &state, &shown, &step.own.input);
                    let inner = self.inner(asked, &shown, &[], Vec::new());
                    step.inside.push(inner);
                }
                step.answer = Answer::Rejected {
                    why: refused(&self.inputs.seen(&why)),
                };
                step.own.answer = Answer::Rejected { why: refused(&why) };
                step.own.refused = Some(why);
                Ok(None)
            }
            Decision::Accepted { state, commands } => {
                let shown = model.show(self.reader, &state)?;
                if step.inside.is_empty() {
                    let (before, was) = (self.state.clone(), self.shown.clone());
                    let asked = (channel, &before, &was, &step.own.input);
                    let inner = self.inner(asked, &shown, &commands, Vec::new());
                    step.inside.push(inner);
                }
                step.own.commands = commands;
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
        let inputs = self.inputs;
        let machine = inputs.machine;
        let before = phase(machine, shown);
        let after = moment(inputs, after);
        // a system asks its machine where nobody sees it
        let levels = (self.levels).filter(|_| matches!(inputs.model, Explored::Machine(_)));
        let looked = levels.and_then(|levels| {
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
            input: inputs.seen(input).to_string(),
            looked,
            parts: parts(from, &texts(inputs, commands)),
            waiting,
            after,
        }
    }

    fn settle(&mut self, own: Option<Command>, commands: &[Term]) {
        if self.awaited.is_empty() {
            return;
        }
        let mut here = Here::new(self.inputs.machine, &self.state, &self.shown);
        let step = self.steps.len() + 1;
        for one in &mut self.awaited {
            let own = own == Some(one.command);
            one.awaited.after(&mut here, commands, own);
            if one.awaited.settled {
                one.settled.get_or_insert(step);
            }
        }
    }

    /// Keeps the commands of a step that may have an outcome.
    fn asks(&mut self, step: usize, commands: &[Term]) {
        // what a system tells of is no command that waits
        let Explored::Machine(machine) = self.inputs.model else {
            return;
        };
        let mut here = Here::new(machine, &self.state, &self.shown);
        for (place, command) in commands.iter().enumerate() {
            let Term::Con(con, _) = command else { continue };
            let outcomes = machine.settles.iter().filter(|(_, of)| **of == con.name);
            let outcomes: Vec<_> = outcomes.map(|(outcome, _)| outcome.clone()).collect();
            if outcomes.is_empty() {
                continue;
            }
            let awaited = Awaited::new(&mut here, con.name.clone());
            self.awaited.push(Waits {
                command: Command { step, place },
                text: self.inputs.seen(command).to_string(),
                outcomes,
                settled: awaited.settled.then_some(step),
                name: con.name.clone(),
                awaited,
            });
        }
    }
}

/// Empty for a system that shows no `phase`.
fn phase(machine: &Machine, shown: &Term) -> String {
    match shown {
        Term::Record(fields) if fields.iter().any(|(label, _)| label == "phase") => {
            phase_of(&machine.phases, &shown.clone().field("phase"))
        }
        _ => String::new(),
    }
}

pub(crate) fn moment(inputs: Inputs<'_>, shown: &Term) -> Moment {
    let phase = phase(inputs.machine, shown);
    let shown = inputs.seen(shown);
    let fields = match &shown {
        Term::Record(fields) => fields.as_slice(),
        _ => &[],
    };
    let rest = fields.iter().filter(|(label, _)| label != "phase");
    let written = if phase.is_empty() {
        String::new()
    } else {
        Path(&shown.clone().field("phase")).to_string()
    };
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
    let inner = Some(phase).filter(|phase| !phase.is_empty());
    let around = successors(inner, |at| at.rsplit_once('.').map(|(around, _)| around));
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

pub(crate) fn texts(inputs: Inputs<'_>, terms: &[Term]) -> Vec<String> {
    let seen = terms.iter().map(|term| inputs.seen(term).to_string());
    seen.collect()
}

fn size(part: &impl Serialize) -> usize {
    serde_json::to_vec(part).map_or(0, |text| text.len())
}

pub(crate) fn halt(inputs: Inputs<'_>, fault: &Fault) -> Answer {
    match fault {
        Fault::QueueFull { queue } => Answer::QueueFull { queue: *queue },
        Fault::EventRefused { event, reason } => Answer::EventRefused {
            event: inputs.seen(event).to_string(),
            why: inputs.seen(reason).to_string(),
        },
        Fault::StepsExceeded { microsteps } => Answer::StepsExceeded {
            microsteps: *microsteps,
        },
        Fault::Cycle { again } => Answer::Cycle { again: *again },
    }
}
