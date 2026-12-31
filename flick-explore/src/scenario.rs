//! Runs a scenario: each step is decided by the rules of the machine, and the
//! first expectation that is not met ends the run.

use std::collections::BTreeMap;
use std::mem;

use flick_spec::{Channel, Decision, Path, Place, Reader, Term, Unsupported};

use crate::awaited::{Awaited, Here};
use crate::explored::Explored;
use crate::inside::Inner;
use crate::spec::{Expected, Scenario, Step};
use crate::text::Shown;

/// What a scenario came to, with every input it gave the machine.
#[derive(Debug, Clone)]
pub struct Run {
    pub verdict: Verdict,
    pub occurrences: Vec<Occurrence>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Passed,
    /// The machine does something else than the scenario expects.
    Failed {
        what: String,
        at: Place,
    },
    /// The scenario asks what cannot be asked of this machine.
    Error {
        what: String,
        at: Place,
    },
    /// Code that no term says decides the outcome.
    Unsupported(Unsupported),
}

/// One input the machine was given. The same input in the same state is
/// another occurrence each time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Occurrence {
    pub channel: Channel,
    pub input: Term,
    /// The name of the command that a completion is of.
    pub command: Option<String>,
    /// What the machine shows before it and after it.
    pub before: Term,
    pub after: Term,
    pub answer: Answer,
    /// The rules that ran for it, one after another, when there are several.
    pub inside: Vec<Inner>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    Accepted(Vec<Term>),
    /// Why, as a `Refusal`.
    Rejected(Term),
    /// The command has its outcome already, so the machine never sees this
    /// one.
    Stale,
}

impl Answer {
    pub(crate) fn commands(&self) -> &[Term] {
        match self {
            Answer::Accepted(commands) => commands,
            _ => &[],
        }
    }
}

/// A command that a scenario gave a name.
struct Handle {
    outcomes: Awaited,
    /// How many inputs came before it was named, and its place among the
    /// commands of the last one.
    asked: (usize, usize),
}

struct Runner<'m, 'r, 'a> {
    model: Explored<'m>,
    reader: &'r mut Reader<'a>,
    state: Term,
    /// What the machine shows of the state.
    shown: Term,
    /// The commands of the last input, or of the start.
    commands: Vec<Term>,
    handles: BTreeMap<String, Handle>,
    occurrences: Vec<Occurrence>,
}

/// Runs `scenario` from the state `model` starts in. `reader` is the one that
/// read the scenario.
pub fn run(model: Explored<'_>, reader: &mut Reader<'_>, scenario: &Scenario) -> Run {
    let started = model.show(reader, model.initial());
    let (shown, commands) = match started.and_then(|shown| Ok((shown, model.asked()?))) {
        Ok(started) => started,
        Err(why) => {
            return Run {
                verdict: Verdict::Unsupported(why),
                occurrences: Vec::new(),
            };
        }
    };
    let mut runner = Runner {
        model,
        reader,
        state: model.initial().clone(),
        shown,
        commands,
        handles: BTreeMap::new(),
        occurrences: Vec::new(),
    };
    let ended = (scenario.steps.iter()).find_map(|(at, step)| runner.step(step, *at).err());
    Run {
        verdict: ended.unwrap_or(Verdict::Passed),
        occurrences: runner.occurrences,
    }
}

impl Runner<'_, '_, '_> {
    fn step(&mut self, step: &Step, at: Place) -> Result<(), Verdict> {
        match step {
            Step::Send(event, expected) => {
                let answer = self.give(Channel::Event, event, None, at)?;
                met(event, &answer, expected, at)
            }
            Step::Complete(name, completion, expected) => {
                self.complete(name, completion, expected, at)
            }
            Step::Commands(expected) => self.commands(expected, at),
            Step::Phase(expected) => {
                value(expected, at)?;
                let phase = self.shown.clone().field("phase");
                if phase == *expected {
                    return Ok(());
                }
                let [expected, phase] = [Path(expected), Path(&phase)];
                let what = format!("expected the phase `{expected}`, but it is `{phase}`");
                Err(Verdict::Failed { what, at })
            }
            Step::Holds(condition) => {
                let holds = self.reader.holds(condition, vec![self.shown.clone()]);
                match holds.as_bool() {
                    Some(true) => Ok(()),
                    Some(false) => {
                        let what =
                            format!("the condition does not hold in `{}`", Shown(&self.shown));
                        Err(Verdict::Failed { what, at })
                    }
                    None => Err(Verdict::Unsupported(undecided(&holds, at))),
                }
            }
        }
    }

    /// Gives the machine an input and keeps what it makes of it.
    fn give(
        &mut self,
        channel: Channel,
        input: &Term,
        command: Option<&str>,
        at: Place,
    ) -> Result<Answer, Verdict> {
        value(input, at)?;
        let decided = (self.model).decide(self.reader, channel, &self.state, input);
        let decision = decided.and_then(|decision| match decision {
            Decision::Accepted { state, commands } => {
                let shown = self.model.show(self.reader, &state)?;
                Ok((Answer::Accepted(commands), state, shown))
            }
            Decision::Rejected(why) => Ok((
                Answer::Rejected(why),
                self.state.clone(),
                self.shown.clone(),
            )),
        });
        let (answer, state, shown) = decision.map_err(Verdict::Unsupported)?;
        self.commands = match &answer {
            Answer::Accepted(commands) => commands.clone(),
            _ => Vec::new(),
        };
        let inside = self.model.inside(channel, &self.state, input);
        self.state = state;
        let before = mem::replace(&mut self.shown, shown);
        if let (Explored::Machine(machine), Answer::Accepted(_)) = (self.model, &answer) {
            let mut here = Here::new(machine, &self.state, &self.shown);
            for (name, handle) in &mut self.handles {
                let own = command == Some(name);
                (handle.outcomes).after(&mut here, &self.commands, own);
            }
        }
        self.keep(channel, input, command, before, (&answer, inside));
        Ok(answer)
    }

    fn keep(
        &mut self,
        channel: Channel,
        input: &Term,
        command: Option<&str>,
        before: Term,
        (answer, inside): (&Answer, Vec<Inner>),
    ) {
        self.occurrences.push(Occurrence {
            channel,
            input: input.clone(),
            command: command.map(ToOwned::to_owned),
            before,
            after: self.shown.clone(),
            answer: answer.clone(),
            inside,
        });
    }

    fn complete(
        &mut self,
        name: &str,
        completion: &Term,
        expected: &Expected,
        at: Place,
    ) -> Result<(), Verdict> {
        // a block has no such step for a system, whose outcomes are actions
        let Explored::Machine(machine) = self.model else {
            let what = "a system decides no completion".into();
            return Err(Verdict::Error { what, at });
        };
        let Some(handle) = self.handles.get(name) else {
            let what = format!("no command is named `{name}`");
            return Err(Verdict::Error { what, at });
        };
        let Term::Con(outcome, _) = completion else {
            return Err(Verdict::Unsupported(undecided(completion, at)));
        };
        let of = &handle.outcomes.command;
        if machine.settles.get(&outcome.name) != Some(of) {
            let what = format!("`{}` is no outcome of `{of}`", outcome.name);
            return Err(Verdict::Error { what, at });
        }
        if handle.outcomes.settled {
            let why = handle.outcomes.why_late();
            self.commands.clear();
            let shown = self.shown.clone();
            self.keep(
                Channel::Completion,
                completion,
                Some(name),
                shown,
                (&Answer::Stale, Vec::new()),
            );
            if *expected == Expected::Refused {
                return Ok(());
            }
            let what = format!("`{completion}` is a late outcome of `{name}`: {why}");
            return Err(Verdict::Failed { what, at });
        }
        let answer = self.give(Channel::Completion, completion, Some(name), at)?;
        met(completion, &answer, expected, at)
    }

    fn commands(&mut self, expected: &[(Term, Option<String>)], at: Place) -> Result<(), Verdict> {
        let asked = Term::List(
            expected
                .iter()
                .map(|(command, _)| command.clone())
                .collect(),
        );
        value(&asked, at)?;
        let given = Term::List(self.commands.clone());
        if asked != given {
            let what = format!("expected the commands `{asked}`, but they are `{given}`");
            return Err(Verdict::Failed { what, at });
        }
        for (i, ((_, name), command)) in expected.iter().zip(&self.commands).enumerate() {
            let Some(name) = name else { continue };
            let asked = (self.occurrences.len(), i);
            let twice =
                |(other, handle): &(&String, &Handle)| handle.asked == asked && *other != name;
            if let Some((other, _)) = self.handles.iter().find(twice) {
                let what = format!("`{name}` is the command that has the name `{other}` already");
                return Err(Verdict::Error { what, at });
            }
            let (Explored::Machine(machine), Term::Con(con, _)) = (self.model, command) else {
                return Err(Verdict::Unsupported(undecided(command, at)));
            };
            let command = con.name.clone();
            let mut here = Here::new(machine, &self.state, &self.shown);
            let outcomes = Awaited::new(&mut here, command);
            let handle = Handle { outcomes, asked };
            self.handles.insert(name.clone(), handle);
        }
        Ok(())
    }
}

/// Whether the machine made of `input` what the scenario expects.
fn met(input: &Term, answer: &Answer, expected: &Expected, at: Place) -> Result<(), Verdict> {
    let what = match (answer, expected) {
        (Answer::Accepted(_), Expected::Taken) | (Answer::Rejected(_), Expected::Refused) => {
            return Ok(());
        }
        (Answer::Rejected(why), Expected::For(reason)) if same(why, reason) => return Ok(()),
        (Answer::Rejected(why), Expected::For(reason)) => {
            format!("expected `{input}` to be refused as `{reason}`, but it is as `{why}`")
        }
        (Answer::Rejected(why), Expected::Taken) => format!("`{input}` is refused: `{why}`"),
        _ => format!("expected `{input}` to be refused, but the machine takes it"),
    };
    Err(Verdict::Failed { what, at })
}

/// The reasons of a refusal have one name in the machine and in a spec.
fn same(why: &Term, reason: &Term) -> bool {
    match (why, reason) {
        (Term::Con(why, given), Term::Con(reason, asked)) => {
            why.name == reason.name && given == asked
        }
        _ => false,
    }
}

fn value(term: &Term, at: Place) -> Result<(), Verdict> {
    if term.is_value() {
        Ok(())
    } else {
        Err(Verdict::Unsupported(undecided(term, at)))
    }
}

/// Why `term` is no value; its own place, or else `at`.
pub fn undecided(term: &Term, at: Place) -> Unsupported {
    let why = term.unknown().cloned().unwrap_or_else(|| Unsupported {
        what: "an operator whose result the backends may give differently".into(),
        at,
    });
    match why.at.0 {
        Some(_) => why,
        None => Unsupported { at, ..why },
    }
}
