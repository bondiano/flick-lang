//! A file about a run, for a view that goes through it: the choices that lead
//! the model through the same inputs, and beside each what the file says came
//! of it. The file may come from anywhere, so what it says is kept apart from
//! what the model does now.

mod facts;

use std::collections::{BTreeSet, HashMap};
use std::iter::once;

use flick_ir::TypeRef;
use flick_spec::{Channel, Machine, Term};
use serde::Serialize;
use serde_json::json;

use crate::form::Inputs;
use crate::record::{self, Evidence, Report};
use crate::simulate::{
    Answer, Choice, Command, Held, Moment, Simulated, Step, halt, moment, texts,
};
use crate::steps::Step as Taken;
use crate::trace::{Checked, Decided, FORMAT, Input, Line, Said, Trace, Verdict};
use crate::value::{refusal, shown};

pub use facts::{Facts, Fair};

/// What a file is, by its own words.
pub enum File {
    /// What a search or a check found.
    Evidence(Report),
    /// What a program recorded of its run.
    Trace(Trace),
}

impl File {
    /// An error says why it is neither.
    pub fn read(text: &str) -> Result<File, String> {
        // a trace has one object a line, and the first says what it is
        let first = text.lines().next().unwrap_or_default();
        if first.contains(FORMAT) {
            Trace::read(text).map(File::Trace)
        } else if text.contains(record::FORMAT) {
            Report::read(text).map(File::Evidence)
        } else {
            Err("neither what `flick spec` found nor the start of a recorded run".into())
        }
    }
}

/// The inputs of a file and what it says of each. The first of `recorded` is
/// the start, and the others are of the choices in their order. There may be
/// more of them: after a gap nobody knows what to choose.
#[derive(Debug, Clone, Default, Serialize)]
pub struct Reviewed {
    pub choices: Vec<Choice>,
    pub recorded: Vec<Recorded>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub undone: Vec<Undone>,
    /// The run goes on from here for ever.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub again: Option<Again>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "is", content = "step", rename_all = "kebab-case")]
pub enum Again {
    /// Nothing more happens.
    Stays,
    /// The steps from this one on are repeated.
    From(usize),
}

/// What a file says of one input.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Recorded {
    /// None for the start and where the file does not have it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub input: Option<String>,
    /// The line of a trace.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    /// The attempt that the input is an outcome of.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub attempt: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub answer: Option<Answer>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub after: Option<Moment>,
    /// None for one that the file leaves out.
    pub commands: Vec<Option<String>>,
    /// Which of them the program began to run, and the names of the tries.
    pub sent: Vec<Sent>,
    /// Why the file does not say something here.
    pub left_out: Vec<String>,
    /// Whether the model does something else.
    pub differs: bool,
    /// What of it, by its values: a type may hide them from the view.
    pub wrong: Wrong,
}

/// What of a step is something else than the file says.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Wrong {
    pub answer: bool,
    /// The fields of the state, and `phase`. A value that is no state of the
    /// machine is one field without a name.
    pub fields: Vec<String>,
    /// The places of the commands.
    pub commands: Vec<usize>,
}

/// What the program decided in the state after a step, and did not keep.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Undone {
    pub step: usize,
    pub why: String,
    pub said: Recorded,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Sent {
    /// The place of the command, from 0.
    pub place: usize,
    pub attempt: String,
}

fn given(input: &Term) -> serde_json::Value {
    json!({ "term": input })
}

impl Reviewed {
    /// The steps of evidence. A completion there is of no command, since a
    /// search takes any to come at any time.
    pub fn of_evidence(inputs: Inputs<'_>, evidence: &Evidence) -> Reviewed {
        // whoever opens the file knows what is in it
        let inputs = inputs.open();
        let (steps, last) = match evidence {
            Evidence::Counterexample { steps, .. }
            | Evidence::Lasso { steps, .. }
            | Evidence::Divergence { steps, .. } => (steps, None),
            Evidence::Unsettled {
                steps,
                channel,
                input,
                fault,
                ..
            } => (steps, Some((*channel, input, fault))),
            _ => return Reviewed::default(),
        };
        let start = match evidence {
            Evidence::Counterexample { start, .. } => start.as_ref(),
            _ => None,
        };
        let start = start.or_else(|| steps.first().map(|first| &first.before));
        let start = start.map(|start| moment(inputs, &start.shown));
        let mut reviewed = Reviewed {
            recorded: vec![Recorded {
                after: start,
                ..Recorded::default()
            }],
            again: match evidence {
                Evidence::Lasso { again, .. } => Some(again.map_or(Again::Stays, Again::From)),
                _ => None,
            },
            ..Reviewed::default()
        };
        let choice = |channel, input| Choice {
            of: None,
            free: channel == Channel::Completion,
            input: given(input),
        };
        for step in steps {
            reviewed.choices.push(choice(step.channel, &step.input));
            reviewed.recorded.push(Recorded::of_step(inputs, step));
        }
        if let Some((channel, input, fault)) = last {
            reviewed.choices.push(choice(channel, input));
            reviewed.recorded.push(Recorded {
                input: Some(inputs.seen(input).to_string()),
                answer: Some(halt(inputs, fault)),
                ..Recorded::default()
            });
        }
        reviewed
    }

    /// The lines of a trace, and how the check of it ended if there was one.
    pub fn of_trace(inputs: Inputs<'_>, trace: &Trace, checked: Option<&Checked>) -> Reviewed {
        let ended = match checked.map(|checked| &checked.verdict) {
            Some(Verdict::Incomplete { line, .. }) => Some(line),
            _ => None,
        };
        let inputs = inputs.open();
        let mut reviewed = Reviewed {
            recorded: vec![Recorded::default()],
            ..Reviewed::default()
        };
        // the step of each turn, where the start is of turn 0
        let mut turns = HashMap::from([(0, 0)]);
        let mut attempts = HashMap::new();
        let (mut known, mut last) = (true, 0);
        for (number, line) in &trace.lines {
            let told = match line {
                Line::Turn {
                    turn,
                    input,
                    decided,
                } => {
                    turns.insert(*turn, reviewed.recorded.len());
                    known &= *turn == last + 1;
                    last = *turn;
                    Told::of(input, Some(decided))
                }
                Line::Late { attempt, outcome } => {
                    // the check cannot say whether the machine would have it
                    known &= ended != Some(number);
                    Told {
                        channel: Channel::Completion,
                        attempt: Some(attempt),
                        said: outcome,
                        decided: None,
                    }
                }
                Line::Undone {
                    after,
                    input,
                    decided,
                    why,
                } => {
                    let (said, _) = Told::of(input, Some(decided)).recorded(inputs, *number);
                    let step = turns.get(after).copied();
                    reviewed.undone.push(Undone {
                        step: step.unwrap_or(reviewed.recorded.len() - 1),
                        why: why.clone(),
                        said,
                    });
                    continue;
                }
                Line::Sent {
                    turn,
                    command,
                    attempt,
                } => {
                    let step = turns.get(turn).copied();
                    if let Some((step, place)) = step.zip(command.checked_sub(1)) {
                        attempts.insert(attempt.clone(), Command { step, place });
                        reviewed.recorded[step].sent.push(Sent {
                            place,
                            attempt: attempt.clone(),
                        });
                    }
                    continue;
                }
                Line::Gap(why) => {
                    known = false;
                    reviewed.recorded.push(Recorded {
                        line: Some(*number),
                        left_out: vec![why.clone()],
                        ..Recorded::default()
                    });
                    continue;
                }
                Line::End { .. } => continue,
            };
            let (recorded, term) = told.recorded(inputs, *number);
            let of = told.attempt.map(|name| attempts.get(name).copied());
            // without this input nobody knows the state that the next one met
            known &= term.is_some() && of != Some(None);
            if let (true, Some(term)) = (known, term) {
                reviewed.choices.push(Choice {
                    of: of.flatten(),
                    free: false,
                    input: given(&term),
                });
            }
            reviewed.recorded.push(recorded);
        }
        reviewed
    }

    /// The step that this line is a part of, or else that the lines up to it
    /// lead to. The model does something else there.
    fn differs_in(&mut self, line: usize) -> usize {
        let mut undone = self.undone.iter_mut();
        if let Some(one) = undone.find(|one| one.said.line == Some(line)) {
            one.said.differs = true;
            return one.step;
        }
        self.step_of(line)
    }

    /// The step that the lines up to this one lead to.
    fn step_of(&self, line: usize) -> usize {
        let last = (self.recorded.iter()).rposition(|one| one.line.is_some_and(|at| at <= line));
        last.unwrap_or(0)
    }

    /// Marks where the model does something else. The check of a trace, if there
    /// was one, knows more of the lines that it came to, and nothing of others.
    pub fn compare(&mut self, inputs: Inputs<'_>, run: &Simulated, checked: Option<&Checked>) {
        let inputs = inputs.open();
        let (same, first) = match checked.map(|checked| (&checked.verdict, checked.agreed)) {
            None | Some((Verdict::Broken { .. }, _)) => (0, None),
            Some((Verdict::Conforms, _)) => return,
            Some((Verdict::Incomplete { .. }, agreed)) => (self.step_of(agreed) + 1, None),
            Some((Verdict::Differs(it), _)) => {
                let first = self.differs_in(it.line);
                (first, Some(first))
            }
        };
        let begins = (&Answer::Accepted, moment(inputs, &run.shown), Vec::new());
        let steps = run.steps.iter().map(|Step { own, .. }| {
            let commands = texts(inputs, &own.commands);
            (&own.answer, moment(inputs, &own.shown), commands)
        });
        let made = once(begins).chain(steps).skip(same);
        for (recorded, made) in self.recorded.iter_mut().skip(same).zip(made) {
            recorded.wrong = recorded.wrong(&made);
            recorded.differs = recorded.wrong != Wrong::default();
        }
        // it may be in what became of a command, which no step says
        if let Some(first) = first {
            self.recorded[first].differs = true;
        }
    }
}

/// What a line says of one input.
#[derive(Clone, Copy)]
struct Told<'t> {
    channel: Channel,
    attempt: Option<&'t String>,
    said: &'t Said,
    /// None for an input that the program kept from the machine.
    decided: Option<&'t Decided>,
}

impl<'t> Told<'t> {
    const fn of(input: &'t Input, decided: Option<&'t Decided>) -> Self {
        let (channel, attempt, said) = match input {
            Input::Event(said) => (Channel::Event, None, said),
            Input::Outcome { attempt, was } => (Channel::Completion, Some(attempt), was),
        };
        Told {
            channel,
            attempt,
            said,
            decided,
        }
    }

    /// The same for a view, with the input if the machine has such a one.
    fn recorded(self, inputs: Inputs<'_>, line: usize) -> (Recorded, Option<Term>) {
        let machine = inputs.machine;
        let mut recorded = Recorded {
            line: Some(line),
            attempt: self.attempt.cloned(),
            ..Recorded::default()
        };
        let ty = match self.channel {
            Channel::Completion => &machine.completion,
            _ => &machine.event,
        };
        let value = recorded.value(inputs, ty, self.said);
        recorded.input = value.as_ref().map(|(_, text)| text.clone());
        recorded.decided(inputs, self.decided);
        (recorded, value.and_then(|(term, _)| term))
    }
}

impl Moment {
    /// The names of what is not the same in `other`.
    fn unlike(&self, other: &Moment) -> Vec<String> {
        let is_none = |held: &Held| held.label.is_empty();
        if self.fields.iter().any(is_none) {
            return vec![String::new()];
        }
        let value = |of: &Moment, label: &str| {
            let held = of.fields.iter().find(|held| held.label == label);
            held.map(|held| held.value.clone())
        };
        let phase = (self.phase != other.phase).then(|| "phase".to_owned());
        let all = self.fields.iter().chain(&other.fields);
        let fields: BTreeSet<_> = (all.map(|held| &held.label))
            .filter(|label| value(self, label) != value(other, label))
            .cloned()
            .chain(phase)
            .collect();
        fields.into_iter().collect()
    }
}

impl Recorded {
    fn of_step(inputs: Inputs<'_>, step: &Taken) -> Recorded {
        let commands = texts(inputs, &step.commands);
        Recorded {
            input: Some(inputs.seen(&step.input).to_string()),
            answer: Some(Answer::Accepted),
            after: Some(moment(inputs, &step.after.shown)),
            commands: commands.into_iter().map(Some).collect(),
            ..Recorded::default()
        }
    }

    /// A value of the file with its text, if the machine has such a one. What
    /// the file leaves out is noted.
    fn value(
        &mut self,
        inputs: Inputs<'_>,
        ty: &TypeRef,
        said: &Said,
    ) -> Option<(Option<Term>, String)> {
        match said {
            Said::Redacted(why) => {
                self.left_out.push(why.clone());
                None
            }
            Said::Shown(text) => {
                let term = shown(inputs.machine, ty, text);
                let known = term.as_ref().map(|term| inputs.seen(term).to_string());
                Some((term, known.unwrap_or_else(|| text.clone())))
            }
        }
    }

    fn decided(&mut self, inputs: Inputs<'_>, decided: Option<&Decided>) {
        let machine: &Machine = inputs.machine;
        let Some(decided) = decided else {
            self.answer = Some(Answer::Late { why: "" });
            return;
        };
        match decided {
            Decided::Took { view, commands } => {
                self.answer = Some(Answer::Accepted);
                let view = self.value(inputs, &machine.view, view);
                self.after = view.map(|(term, text)| match term {
                    Some(term) => moment(inputs, &term),
                    None => Moment {
                        phase: String::new(),
                        fields: vec![Held {
                            label: String::new(),
                            value: text,
                        }],
                    },
                });
                for command in commands {
                    let command = self.value(inputs, &machine.command, command);
                    self.commands.push(command.map(|(_, text)| text));
                }
            }
            Decided::Refused(Said::Shown(text)) => {
                let why = refusal(machine, text).unwrap_or_else(|| text.clone());
                self.answer = Some(Answer::Rejected { why });
            }
            Decided::Refused(Said::Redacted(why)) => {
                self.left_out.push(why.clone());
                self.answer = Some(Answer::Rejected { why: String::new() });
            }
        }
    }

    /// What of the file is not what the model does, as far as the file says.
    fn wrong(&self, (answer, after, commands): &(&Answer, Moment, Vec<String>)) -> Wrong {
        let same = match (&self.answer, answer) {
            // a machine that waits for no outcome may refuse one, as well as
            // never see it
            (None, _)
            | (Some(Answer::Late { .. }), Answer::Late { .. } | Answer::Rejected { .. }) => true,
            (Some(Answer::Rejected { why }), answer) => {
                (answer.refusal()).is_some_and(|own| why.is_empty() || own == why)
            }
            (Some(recorded), answer) => recorded == *answer,
        };
        let count = match self.answer {
            Some(Answer::Accepted) => self.commands.len().max(commands.len()),
            _ => 0,
        };
        let other = |place: &usize| match (self.commands.get(*place), commands.get(*place)) {
            (Some(None), Some(_)) => false,
            (recorded, made) => recorded.and_then(Option::as_ref) != made,
        };
        Wrong {
            answer: !same,
            fields: (self.after.as_ref()).map_or_else(Vec::new, |own| own.unlike(after)),
            commands: (0..count).filter(other).collect(),
        }
    }
}
