//! What a program recorded of its own run, against the rules of the machine
//! that it is meant to follow. The rules decide each recorded input again;
//! nothing here runs the program or repeats an effect.
//!
//! A file is one JSON object a line, as `Machine.Trace` of the package writes
//! them: a [`Start`], then a [`Line`] for each thing the program saw or did, in
//! the order it did, then an end. The values are the text that `show` gives.
//! The file says only what its writer, the adapter, put there: that all of it
//! agrees says nothing of another run.

mod decided;
mod file;

use std::collections::BTreeMap;

use flick_ir::TypeRef;
use flick_spec::{Channel, Machine, Reader, Term};
use serde::{Deserialize, Serialize};

use crate::awaited::{Awaited, Here};
use crate::explored::Explored;
use crate::form::Inputs;
use crate::record::{Evidence, Tool};
use crate::scenario::{Answer, Occurrence};
use crate::simulate::{HELD, LONGEST, held};
use crate::steps::{Step, walk};
use crate::value::shown;

pub use file::{Decided, FORMAT, Input, Line, Model, Said, Start, Trace, VERSION};
use file::{NO_END, left_out};

/// What a trace came to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Checked {
    pub verdict: Verdict,
    /// The last line that is as the machine has it.
    pub agreed: usize,
    pub seen: Seen,
    /// The recorded inputs up to there, as the machine decides them.
    pub occurrences: Vec<Occurrence>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// The machine decides every recorded input as the program did, and the
    /// file has them all.
    Conforms,
    /// The first line where the program did something else.
    Differs(Difference),
    /// Nothing differs as far as the file says, and it does not say all.
    Incomplete { line: usize, why: String },
    /// The lines cannot be of one run, or not of this machine.
    Broken { line: usize, why: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Difference {
    pub line: usize,
    pub turn: usize,
    /// The rule that decides the input, as `Writing+Append`. None when the
    /// machine never got it.
    pub transition: Option<String>,
    pub what: String,
    pub recorded: String,
    /// What the machine does there.
    pub expected: String,
}

/// How much of a run the file tells of. A command that was asked for is not
/// one that was sent, and one that was sent is not one that succeeded.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Seen {
    pub turns: usize,
    pub rejected: usize,
    /// The commands of the accepted turns.
    pub commands: usize,
    pub sent: usize,
    /// The outcomes that came after the last one an attempt can have.
    pub late: usize,
    /// The decisions that the program did not keep.
    #[serde(default, skip_serializing_if = "is_none")]
    pub undone: usize,
    /// The values that the adapter left out.
    pub redacted: usize,
    /// The attempts that no recorded outcome settled.
    pub open: Vec<String>,
}

#[expect(clippy::trivially_copy_pass_by_ref, reason = "serde gives a reference")]
const fn is_none(count: &usize) -> bool {
    *count == 0
}

/// A command of an accepted turn.
struct Asked {
    command: Term,
    /// The name of the try to run it.
    attempt: Option<String>,
    /// Whether the record has an outcome of it, which may be a late one.
    came: bool,
    outcomes: Awaited,
}

struct Checker<'m> {
    machine: &'m Machine,
    /// What the texts of a difference may tell of the machine.
    inputs: Inputs<'m>,
    /// How many inputs may be decided, and how much memory their states take.
    left: Option<(usize, usize)>,
    state: Term,
    view: Term,
    /// The state after a turn and what it shows, for the turns that a decision
    /// was made on that the program did not keep.
    past: BTreeMap<usize, Option<(Term, Term)>>,
    turn: usize,
    /// How many lines came before the end.
    lines: usize,
    /// Whether the program wrote more lines than there are.
    lost: bool,
    /// The rule that decided the input of this line.
    transition: Option<String>,
    /// The commands by their turn and their place in it.
    asked: BTreeMap<(usize, usize), Asked>,
    attempts: BTreeMap<String, (usize, usize)>,
    seen: Seen,
    occurrences: Vec<Occurrence>,
}

/// Decides every input of `trace` again, up to the first line that is not as
/// the machine has it.
pub fn check(machine: &Machine, trace: &Trace) -> Checked {
    let inputs = Inputs {
        model: Explored::Machine(machine),
        machine,
        hides: &|_, _| false,
    };
    decide_again(inputs, None, trace)
}

/// The same for a view: it is not told what a type hides, and a run ends where
/// [`crate::simulate::simulate`] ends it.
pub fn check_in_view(inputs: Inputs<'_>, trace: &Trace) -> Checked {
    decide_again(inputs, Some((LONGEST, HELD)), trace)
}

fn decide_again(inputs: Inputs<'_>, left: Option<(usize, usize)>, trace: &Trace) -> Checked {
    let machine = inputs.machine;
    let state = machine.initial.clone();
    let view = machine.show(&state);
    let view = view.unwrap_or(Term::Record(Vec::new()));
    let named = trace.lines.iter().filter_map(|(_, line)| match line {
        Line::Undone { after: 0, .. } => Some((0, Some((state.clone(), view.clone())))),
        Line::Undone { after, .. } => Some((*after, None)),
        _ => None,
    });
    let mut checker = Checker {
        past: named.collect(),
        machine,
        inputs,
        left,
        state,
        view,
        turn: 0,
        lines: 0,
        lost: matches!(trace.lines.last(), Some((_, Line::End { lines, .. })) if *lines >= trace.lines.len()),
        transition: None,
        asked: BTreeMap::new(),
        attempts: BTreeMap::new(),
        seen: Seen::default(),
        occurrences: Vec::new(),
    };
    let started = match Explored::Machine(machine).asked() {
        Ok(commands) => {
            checker.seen.commands = commands.len();
            checker.ask(&commands);
            Ok(())
        }
        Err(why) => Err(Verdict::Incomplete {
            line: 1,
            why: format!("the start of the machine cannot be read: {}", why.what),
        }),
    };
    let mut agreed = 0;
    let ended = started.and_then(|()| trace.in_order()).and_then(|()| {
        (trace.lines.iter()).try_for_each(|(n, line)| {
            checker.line(*n, line)?;
            agreed = *n;
            Ok(())
        })
    });
    let last = trace.lines.last().map_or(1, |(number, _)| *number);
    let incomplete = |why: String| Verdict::Incomplete { line: last, why };
    let verdict = match (ended, trace.lines.last()) {
        (Err(verdict), _) => verdict,
        (Ok(()), Some((_, Line::End { .. }))) => match checker.seen {
            Seen { turns: 0, .. } => incomplete("the run has no turn, so it shows nothing".into()),
            Seen { redacted: 0, .. } => Verdict::Conforms,
            Seen { redacted: n, .. } => incomplete(left_out(n)),
        },
        _ => incomplete(NO_END.into()),
    };
    let is_open = |place: &(usize, usize)| {
        let Asked { came, outcomes, .. } = &checker.asked[place];
        let any = machine.settles.values().any(|of| *of == outcomes.command);
        any && !(*came && outcomes.is_over())
    };
    let open = checker.attempts.iter().filter(|(_, place)| is_open(place));
    checker.seen.open = open.map(|(name, _)| name.clone()).collect();
    Checked {
        verdict,
        agreed,
        seen: checker.seen,
        occurrences: checker.occurrences,
    }
}

impl Checked {
    /// What the trace establishes. None for a file that cannot be of one run.
    pub fn evidence(&self, machine: &Machine, adapter: &Tool) -> Option<Evidence> {
        let mut steps = Vec::new();
        if matches!(self.verdict, Verdict::Differs(_)) {
            let accepted = |one: &&Occurrence| matches!(one.answer, Answer::Accepted(_));
            let way: Vec<_> = self.occurrences.iter().filter(accepted).cloned().collect();
            let walked = walk(Explored::Machine(machine), &mut Reader::new(|_| None), &way);
            steps = walked.map_or_else(Vec::new, |walk| walk.steps);
        }
        self.after(steps, adapter)
    }

    /// The same with the `steps` that lead to a difference.
    pub fn after(&self, steps: Vec<Step>, adapter: &Tool) -> Option<Evidence> {
        let (adapter, seen) = (adapter.clone(), self.seen.clone());
        Some(match &self.verdict {
            Verdict::Conforms => Evidence::Trace { adapter, seen },
            Verdict::Incomplete { line, why } => Evidence::PartialTrace {
                adapter,
                seen,
                line: *line,
                why: why.clone(),
            },
            Verdict::Differs(difference) => Evidence::Divergence {
                adapter,
                seen,
                difference: difference.clone(),
                steps,
            },
            Verdict::Broken { .. } => return None,
        })
    }
}

impl Checker<'_> {
    fn differs(&self, line: usize, what: &str, recorded: &str, expected: &str) -> Verdict {
        Verdict::Differs(Difference {
            line,
            turn: self.turn,
            transition: self.transition.clone(),
            what: what.to_owned(),
            recorded: recorded.to_owned(),
            expected: expected.to_owned(),
        })
    }

    fn line(&mut self, number: usize, line: &Line) -> Result<(), Verdict> {
        self.transition = None;
        if !matches!(line, Line::End { .. }) {
            self.lines += 1;
        }
        let mut incomplete = line.missing(self.turn, self.lines);
        let decides =
            |line: &Line| !matches!(line, Line::Sent { .. } | Line::Gap(_) | Line::End { .. });
        if decides(line) {
            incomplete = incomplete.or_else(|| self.too_large());
        }
        if let Some(why) = incomplete {
            return Err(Verdict::Incomplete { line: number, why });
        }
        match line {
            Line::Turn { input, decided, .. } => self.turn(number, input, decided),
            Line::Sent {
                turn,
                command,
                attempt,
            } => self.sent(number, *turn, *command, attempt),
            Line::Late { attempt, outcome } => {
                let outcome = self.outcome(number, attempt, outcome)?;
                self.told_apart(number, attempt)?;
                if !self.asked[&self.attempts[attempt]].outcomes.is_over() {
                    let recorded = format!("`{outcome}` came late for attempt {attempt}");
                    let expected = "the attempt still waits for its outcome";
                    return Err(self.differs(number, "an outcome", &recorded, expected));
                }
                self.seen.late += 1;
                pay(&mut self.left, &self.state, &[]);
                Ok(())
            }
            Line::Undone {
                after,
                input,
                decided,
                ..
            } => self.undone(number, *after, input, decided),
            Line::Gap(_) | Line::End { .. } => Ok(()),
        }
    }

    /// Why no input after those before is decided, if a view asks. This one
    /// counts from now on.
    fn too_large(&mut self) -> Option<String> {
        let (inputs, bytes) = self.left.as_mut()?;
        if *inputs == 0 || *bytes == 0 {
            return Some(
                "the run is too long or its states are too large for a view, and `flick spec trace` checks all of it".into(),
            );
        }
        *inputs -= 1;
        None
    }

    /// What an outcome says, once it can be one of the attempt.
    fn outcome(&mut self, line: usize, name: &str, said: &Said) -> Result<Term, Verdict> {
        let Some(attempt) = self.attempts.get(name) else {
            if self.lost {
                let why = format!("a line is lost, as the one that says attempt {name} was sent");
                return Err(Verdict::Incomplete { line, why });
            }
            let recorded = format!("an outcome of attempt {name}");
            return Err(self.differs(line, "an outcome", &recorded, "no such attempt was sent"));
        };
        let outcome = self.input(line, &self.machine.completion, said)?;
        let asked = self
            .asked
            .get_mut(attempt)
            .expect("an attempt is of a command");
        asked.came = true;
        let command = &asked.outcomes.command;
        let Term::Con(con, _) = &outcome else {
            unreachable!("a completion is a constructor");
        };
        if self.machine.settles.get(&con.name) == Some(command) {
            return Ok(outcome);
        }
        let why = format!("`{outcome}` is no outcome of `{command}`");
        Err(Verdict::Broken { line, why })
    }

    /// An outcome of an attempt may be one of another command like it under a
    /// wrong name, and the rules tell the two apart only when no other waits.
    fn told_apart(&self, line: usize, name: &str) -> Result<(), Verdict> {
        let place = &self.attempts[name];
        let one = &self.asked[place].outcomes;
        let waits = |(at, other): &(&(usize, usize), &Asked)| {
            let of = &other.outcomes;
            *at != place && of.command == one.command && !of.heard && !of.settled
        };
        let other = self.asked.iter().find(waits).filter(|_| !one.is_over());
        let Some((_, other)) = other else {
            return Ok(());
        };
        let other = if let Some(other) = &other.attempt {
            format!("attempt {other} of the same command")
        } else {
            let command = self.inputs.seen(&other.command);
            format!("`{command}`, which was not sent,")
        };
        let has = if one.heard { "an" } else { "no" };
        let why = format!(
            "attempt {name} has {has} outcome and {other} waits for one, so the rules do not say whether this one is late"
        );
        Err(Verdict::Incomplete { line, why })
    }

    fn input(&self, line: usize, ty: &TypeRef, said: &Said) -> Result<Term, Verdict> {
        match said {
            Said::Shown(text) => shown(self.machine, ty, text).ok_or_else(|| Verdict::Broken {
                line,
                why: format!("the machine has no input `{text}`"),
            }),
            Said::Redacted(why) => Err(Verdict::Incomplete {
                line,
                why: format!("the input is left out: {why}"),
            }),
        }
    }

    fn turn(&mut self, line: usize, input: &Input, decided: &Decided) -> Result<(), Verdict> {
        self.turn += 1;
        let (channel, value, of) = match input {
            Input::Event(said) => {
                let event = self.input(line, &self.machine.event, said)?;
                (Channel::Event, event, None)
            }
            Input::Outcome { attempt: of, was } => {
                let outcome = self.outcome(line, of, was)?;
                let outcomes = &self.asked[&self.attempts[of]].outcomes;
                if outcomes.settled {
                    let recorded = format!("`{outcome}` taken as the outcome of attempt {of}");
                    let expected = format!("it is late: {}", outcomes.why_late());
                    return Err(self.differs(line, "an outcome", &recorded, &expected));
                }
                if outcomes.heard {
                    self.told_apart(line, of)?;
                }
                (Channel::Completion, outcome, Some(of))
            }
        };
        let before = (self.state.clone(), self.view.clone());
        let (answer, state, view) = self.decide(line, channel, before, &value)?;
        self.seen.turns += 1;
        self.occurrences.push(Occurrence {
            channel,
            input: value,
            command: of.map(|of| format!("attempt {of}")),
            before: self.view.clone(),
            after: view.clone(),
            answer: answer.clone(),
            inside: Vec::new(),
        });
        if matches!(
            (&answer, decided),
            (Answer::Rejected(_), Decided::Refused(_))
        ) {
            self.seen.rejected += 1;
        }
        self.compare(line, &answer, &view, decided)?;
        if let Answer::Accepted(commands) = &answer {
            self.seen.commands += commands.len();
        }
        if let Some(past) = self.past.get_mut(&self.turn) {
            *past = Some((state.clone(), view.clone()));
        }
        pay(&mut self.left, &state, answer.commands());
        (self.state, self.view) = (state, view);
        if let Answer::Accepted(commands) = &answer {
            let own = of.map(|of| self.attempts[of]);
            let mut here = Here::new(self.machine, &self.state, &self.view);
            for (place, asked) in &mut self.asked {
                let own = own == Some(*place);
                (asked.outcomes).after(&mut here, commands, own);
            }
            self.ask(commands);
        }
        Ok(())
    }

    /// The machine asked for these in this turn, or at its start.
    fn ask(&mut self, commands: &[Term]) {
        let mut here = Here::new(self.machine, &self.state, &self.view);
        for (command, n) in commands.iter().zip(1..) {
            let Term::Con(con, _) = command else {
                unreachable!("a command is a constructor");
            };
            let name = con.name.clone();
            let asked = Asked {
                command: command.clone(),
                attempt: None,
                came: false,
                outcomes: Awaited::new(&mut here, name),
            };
            self.asked.insert((self.turn, n), asked);
        }
    }

    fn sent(&mut self, line: usize, turn: usize, n: usize, name: &str) -> Result<(), Verdict> {
        if self.attempts.contains_key(name) {
            let why = format!("two attempts have the name {name}");
            return Err(Verdict::Broken { line, why });
        }
        let recorded = format!("attempt {name} runs command {n} of turn {turn}");
        let expected = match self.asked.get_mut(&(turn, n)) {
            Some(asked) if asked.attempt.is_none() => {
                asked.attempt = Some(name.to_owned());
                self.attempts.insert(name.to_owned(), (turn, n));
                self.seen.sent += 1;
                return Ok(());
            }
            Some(_) => "that command was sent before",
            None => "that turn asked for no such command",
        };
        Err(self.differs(line, "a command", &recorded, expected))
    }
}

/// Counts a state and the commands beside it against what is `left`.
fn pay(left: &mut Option<(usize, usize)>, state: &Term, commands: &[Term]) {
    if let Some((_, bytes)) = left {
        *bytes = bytes.saturating_sub(held(state, commands));
    }
}
