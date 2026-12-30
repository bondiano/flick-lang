//! Runs a scenario: each step is decided by the rules of the machine, and the
//! first expectation that is not met ends the run.

use std::collections::BTreeMap;
use std::mem;

use flick_spec::{Channel, Decision, Machine, Outcome, Path, Place, Reader, Term, Unsupported};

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

/// A command that a scenario gave a name.
struct Handle {
    command: Term,
    /// How many inputs came before it was named, and its place among the
    /// commands of the last one.
    asked: (usize, usize),
    /// Whether the machine has taken an outcome that leaves no other to come.
    settled: bool,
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
        let (Term::Con(command, _), Term::Con(outcome, _)) = (&handle.command, completion) else {
            return Err(Verdict::Unsupported(undecided(completion, at)));
        };
        let of = command.name.clone();
        if machine.settles.get(&outcome.name) != Some(&of) {
            let what = format!("`{}` is no outcome of `{of}`", outcome.name);
            return Err(Verdict::Error { what, at });
        }
        if handle.settled {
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
            let what = format!("`{name}` has its outcome already: `{completion}` is a late one");
            return Err(Verdict::Failed { what, at });
        }
        let answer = self.give(Channel::Completion, completion, Some(name), at)?;
        // a machine that asks for the command again waits for the new one
        let again = |command: &Term| matches!(command, Term::Con(con, _) if con.name == of);
        if matches!(answer, Answer::Accepted(_))
            && (!awaits(machine, &self.shown, &of) || self.commands.iter().any(again))
            && let Some(handle) = self.handles.get_mut(name)
        {
            handle.settled = true;
        }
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
            let handle = Handle {
                command: command.clone(),
                asked,
                settled: false,
            };
            self.handles.insert(name.clone(), handle);
        }
        Ok(())
    }
}

/// Whether the machine takes an outcome of the command in the phase that it
/// shows.
pub fn awaits(machine: &Machine, shown: &Term, command: &str) -> bool {
    let phase = Path(&shown.clone().field("phase")).to_string();
    let settles = |input: &str| machine.settles.get(input).is_some_and(|of| of == command);
    (machine.rules.iter()).any(|rule| {
        rule.channel == Channel::Completion
            && phase == rule.phase
            && settles(&rule.input)
            && (rule.cases.iter()).any(|case| !matches!(case.outcome, Outcome::Rejected(_)))
    })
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
