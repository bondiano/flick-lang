//! What a program recorded of its own run, against the rules of the machine
//! that it is meant to follow. The rules decide each recorded input again;
//! nothing here runs the program or repeats an effect.
//!
//! A file is one JSON object a line, as `Machine.Trace` of the package writes
//! them: a [`Start`], then a [`Line`] for each thing the program saw or did, in
//! the order it did, then an end. The values are the text that `show` gives.
//! The file says only what its writer, the adapter, put there: that all of it
//! agrees says nothing of another run.

use std::collections::BTreeMap;
use std::mem;

use flick_ir::TypeRef;
use flick_spec::{Channel, Decision, Machine, Term};
use serde::{Deserialize, Serialize};

use crate::record::{Evidence, Tool, steps};
use crate::scenario::{Answer, Occurrence, awaits};
use crate::value::{refusal, shown};

pub const FORMAT: &str = "flick-machine-trace";
pub const VERSION: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Start {
    /// Always [`FORMAT`].
    pub format: String,
    /// Always [`VERSION`]: a reader of another one refuses the file.
    pub version: u32,
    /// The machine that the program was written against.
    pub machine: Model,
    /// The code that wrote the file.
    pub adapter: Tool,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Model {
    /// The module with the block.
    pub name: String,
    /// What `flick inspect --emit machine` gave as its digest.
    pub digest: String,
}

/// A value, or why the adapter left it out.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "_tag", content = "_0", deny_unknown_fields)]
pub enum Said {
    Shown(String),
    Redacted(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "_tag", content = "_0", deny_unknown_fields)]
pub enum Line {
    /// An input that the program decided on, by a number that grows by one.
    Turn {
        turn: usize,
        input: Input,
        decided: Decided,
    },
    /// The program began to run a command of an earlier turn.
    Sent {
        turn: usize,
        /// Its place in what the turn asked for, from 1.
        command: usize,
        /// The name of this try, which no other has.
        attempt: String,
    },
    /// An outcome came for an attempt that has one, and went no further.
    Late { attempt: String, outcome: Said },
    /// Something happened here that the file does not say, for this reason.
    Gap(String),
    /// The program stopped recording after so many turns. Without it, the file
    /// was cut off.
    End(usize),
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "_tag", content = "_0", deny_unknown_fields)]
pub enum Input {
    Event(Said),
    Outcome { attempt: String, was: Said },
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(tag = "_tag", content = "_0", deny_unknown_fields)]
pub enum Decided {
    Took { view: Said, commands: Vec<Said> },
    Refused(Said),
}

/// A file, with the number of each line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trace {
    pub start: Start,
    pub lines: Vec<(usize, Line)>,
}

/// What a trace came to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Checked {
    pub verdict: Verdict,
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
    /// The values that the adapter left out.
    pub redacted: usize,
    /// The attempts that no recorded outcome settled.
    pub open: Vec<String>,
}

/// One try to run a command.
struct Attempt {
    command: String,
    settled: bool,
}

struct Checker<'m> {
    machine: &'m Machine,
    state: Term,
    view: Term,
    turn: usize,
    /// The rule that decided the input of this line.
    transition: Option<String>,
    /// The commands of each accepted turn, and whether each was sent.
    asked: BTreeMap<usize, Vec<(Term, bool)>>,
    attempts: BTreeMap<String, Attempt>,
    seen: Seen,
    occurrences: Vec<Occurrence>,
}

impl Trace {
    /// Reads a file. An error says why it is no trace of this version. A last
    /// line that was cut off is as one that was never written.
    pub fn read(text: &str) -> Result<Trace, String> {
        let mut lines = text
            .split_inclusive('\n')
            .zip(1..)
            .filter(|(line, _)| !line.trim().is_empty());
        let (first, _) = lines.next().ok_or("the file is empty")?;
        let given: serde_json::Value =
            serde_json::from_str(first).map_err(|_| format!("no `{FORMAT}` file"))?;
        if given.get("format").and_then(|it| it.as_str()) != Some(FORMAT) {
            return Err(format!("no `{FORMAT}` file"));
        }
        let version = given.get("version").cloned().unwrap_or_default();
        if version.as_u64() != Some(VERSION.into()) {
            return Err(format!(
                "version {version}; this tool reads version {VERSION}"
            ));
        }
        let start = serde_json::from_str(first).map_err(|e| format!("line 1: {e}"))?;
        let mut read = Vec::new();
        for (line, number) in lines {
            match serde_json::from_str(line) {
                Ok(line) => read.push((number, line)),
                Err(e) if e.is_eof() && !line.ends_with('\n') => {}
                Err(e) => return Err(format!("line {number}: {e}")),
            }
        }
        Ok(Trace { start, lines: read })
    }
}

/// Decides every input of `trace` again, up to the first line that is not as
/// the machine has it.
pub fn check(machine: &Machine, trace: &Trace) -> Checked {
    let view = machine.show(&machine.initial);
    let mut checker = Checker {
        machine,
        state: machine.initial.clone(),
        view: view.unwrap_or(Term::Record(Vec::new())),
        turn: 0,
        transition: None,
        asked: BTreeMap::new(),
        attempts: BTreeMap::new(),
        seen: Seen::default(),
        occurrences: Vec::new(),
    };
    let ended = in_order(&trace.lines)
        .and_then(|()| (trace.lines.iter()).try_for_each(|(n, line)| checker.line(*n, line)));
    let last = trace.lines.last().map_or(1, |(number, _)| *number);
    let incomplete = |why: String| Verdict::Incomplete { line: last, why };
    let verdict = match (ended, trace.lines.last()) {
        (Err(verdict), _) => verdict,
        (Ok(()), Some((_, Line::End(_)))) => match checker.seen.redacted {
            0 => Verdict::Conforms,
            n => incomplete(format!("the adapter left out {n} of the values")),
        },
        _ => incomplete("the file has no end, so the run may have gone on".into()),
    };
    let open = (checker.attempts.into_iter()).filter(|(_, attempt)| !attempt.settled);
    checker.seen.open = open.map(|(name, _)| name).collect();
    Checked {
        verdict,
        seen: checker.seen,
        occurrences: checker.occurrences,
    }
}

impl Checked {
    /// What the trace establishes. None for a file that cannot be of one run.
    pub fn evidence(&self, machine: &Machine, adapter: &Tool) -> Option<Evidence> {
        let (adapter, seen) = (adapter.clone(), self.seen.clone());
        Some(match &self.verdict {
            Verdict::Conforms => Evidence::Trace { adapter, seen },
            Verdict::Incomplete { line, why } => Evidence::PartialTrace {
                adapter,
                seen,
                line: *line,
                why: why.clone(),
            },
            Verdict::Differs(difference) => {
                let accepted = |one: &&Occurrence| matches!(one.answer, Answer::Accepted(_));
                let way: Vec<_> = self.occurrences.iter().filter(accepted).cloned().collect();
                Evidence::Divergence {
                    adapter,
                    seen,
                    difference: difference.clone(),
                    steps: steps(machine, &way).unwrap_or_default(),
                }
            }
            Verdict::Broken { .. } => return None,
        })
    }
}

/// The turns of one run have numbers that grow, and nothing is after its end.
fn in_order(lines: &[(usize, Line)]) -> Result<(), Verdict> {
    let mut last = 0;
    let mut ended = false;
    for (line, of) in lines {
        let broken = |why: String| Err(Verdict::Broken { line: *line, why });
        if ended {
            return broken("there is more after the end".into());
        }
        match of {
            Line::Turn { turn, .. } if *turn <= last => {
                return broken(format!("turn {turn} comes after turn {last}"));
            }
            Line::Turn { turn, .. } => last = *turn,
            Line::End(turns) if *turns != last => {
                return broken(format!("the file ends after {turns} turns, but has {last}"));
            }
            Line::End(_) => ended = true,
            _ => {}
        }
    }
    Ok(())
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
        match line {
            Line::Turn { turn, .. } if *turn != self.turn + 1 => Err(Verdict::Incomplete {
                line: number,
                why: format!("turn {turn} comes after turn {}", self.turn),
            }),
            Line::Turn { input, decided, .. } => self.turn(number, input, decided),
            Line::Sent {
                turn,
                command,
                attempt,
            } => self.sent(number, *turn, *command, attempt),
            Line::Late { attempt, outcome } => {
                let outcome = self.outcome(number, attempt, outcome)?;
                if !self.attempts.get(attempt).is_some_and(|one| one.settled) {
                    let recorded = format!("`{outcome}` came late for attempt {attempt}");
                    let expected = "the attempt still waits for its outcome";
                    return Err(self.differs(number, "an outcome", &recorded, expected));
                }
                self.seen.late += 1;
                Ok(())
            }
            Line::Gap(why) => Err(Verdict::Incomplete {
                line: number,
                why: why.clone(),
            }),
            Line::End(_) => Ok(()),
        }
    }

    /// What an outcome says, once it can be one of the attempt.
    fn outcome(&self, line: usize, name: &str, said: &Said) -> Result<Term, Verdict> {
        let Some(attempt) = self.attempts.get(name) else {
            let recorded = format!("an outcome of attempt {name}");
            return Err(self.differs(line, "an outcome", &recorded, "no such attempt was sent"));
        };
        let outcome = self.input(line, &self.machine.completion, said)?;
        let Term::Con(con, _) = &outcome else {
            unreachable!("a completion is a constructor");
        };
        if self.machine.settles.get(&con.name) == Some(&attempt.command) {
            return Ok(outcome);
        }
        let why = format!("`{outcome}` is no outcome of `{}`", attempt.command);
        Err(Verdict::Broken { line, why })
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
                if self.attempts[of].settled {
                    let recorded = format!("`{outcome}` taken as the outcome of attempt {of}");
                    let expected = "the attempt has its outcome, so this one is late";
                    return Err(self.differs(line, "an outcome", &recorded, expected));
                }
                (Channel::Completion, outcome, Some(of))
            }
        };
        let unsupported = |what: String| Verdict::Incomplete {
            line,
            why: format!("the machine cannot be read there: {what}"),
        };
        let rule = self.machine.rule(channel, &self.view, &value);
        self.transition = rule.map(|rule| format!("{}+{}", rule.phase, rule.input));
        let decision = self.machine.decide(channel, &self.state, &value);
        let (answer, state, view) = match decision.map_err(|why| unsupported(why.what))? {
            Decision::Accepted { state, commands } => {
                let view = (self.machine.show(&state)).map_err(|why| unsupported(why.what))?;
                (Answer::Accepted(commands), state, view)
            }
            Decision::Rejected(why) => {
                let (state, view) = (self.state.clone(), self.view.clone());
                (Answer::Rejected(why), state, view)
            }
        };
        self.seen.turns += 1;
        self.occurrences.push(Occurrence {
            channel,
            input: value,
            command: of.map(|of| format!("attempt {of}")),
            before: self.view.clone(),
            after: view.clone(),
            answer: answer.clone(),
        });
        match (&answer, decided) {
            (
                Answer::Accepted(expected),
                Decided::Took {
                    view: seen,
                    commands,
                },
            ) => {
                self.same(line, "the new state", seen, &self.machine.view, &view)?;
                self.commands(line, commands, expected)?;
            }
            (Answer::Rejected(why), Decided::Refused(reason)) => {
                self.seen.rejected += 1;
                self.reason(line, reason, why)?;
            }
            (Answer::Rejected(why), Decided::Took { .. }) => {
                let expected = format!("rejected as `{why}`");
                return Err(self.differs(line, "the decision", "accepted", &expected));
            }
            (_, Decided::Refused(_)) => {
                return Err(self.differs(line, "the decision", "rejected", "accepted"));
            }
            (Answer::Stale, Decided::Took { .. }) => unreachable!("no decision is stale"),
        }
        (self.state, self.view) = (state, view);
        if let (Some(of), Answer::Accepted(_)) = (of, &answer) {
            let attempt = self.attempts.get_mut(of).expect("found above");
            attempt.settled = !awaits(self.machine, &self.view, &attempt.command);
        }
        Ok(())
    }

    /// Whether a recorded value is what the machine has there.
    fn same(
        &mut self,
        line: usize,
        what: &str,
        said: &Said,
        ty: &TypeRef,
        expected: &Term,
    ) -> Result<(), Verdict> {
        match said {
            Said::Redacted(_) => self.seen.redacted += 1,
            Said::Shown(text) if shown(self.machine, ty, text).as_ref() == Some(expected) => {}
            Said::Shown(text) => {
                return Err(self.differs(line, what, text, &expected.to_string()));
            }
        }
        Ok(())
    }

    fn reason(&mut self, line: usize, said: &Said, why: &Term) -> Result<(), Verdict> {
        let Said::Shown(text) = said else {
            self.seen.redacted += 1;
            return Ok(());
        };
        let same = matches!((refusal(self.machine, text), why),
            (Some((name, reason)), Term::Con(con, given))
                if name == con.name && reason.as_ref() == given.first());
        if same {
            Ok(())
        } else {
            Err(self.differs(line, "the reason", text, &why.to_string()))
        }
    }

    fn commands(&mut self, line: usize, said: &[Said], asked: &[Term]) -> Result<(), Verdict> {
        if said.len() != asked.len() {
            let [recorded, expected] = [said.len(), asked.len()].map(|n| n.to_string());
            return Err(self.differs(line, "the number of commands", &recorded, &expected));
        }
        for (i, (said, asked)) in said.iter().zip(asked).enumerate() {
            let what = format!("command {}", i + 1);
            self.same(line, &what, said, &self.machine.command, asked)?;
        }
        self.seen.commands += asked.len();
        let asked = asked.iter().map(|command| (command.clone(), false));
        self.asked.insert(self.turn, asked.collect());
        Ok(())
    }

    fn sent(&mut self, line: usize, turn: usize, n: usize, name: &str) -> Result<(), Verdict> {
        if self.attempts.contains_key(name) {
            let why = format!("two attempts have the name {name}");
            return Err(Verdict::Broken { line, why });
        }
        let command = (self.asked.get_mut(&turn))
            .and_then(|asked| asked.get_mut(n.checked_sub(1)?))
            .map(|(command, sent)| (command.clone(), mem::replace(sent, true)));
        let recorded = format!("attempt {name} runs command {n} of turn {turn}");
        let command = match command {
            Some((Term::Con(command, _), false)) => command.name,
            Some(_) => {
                let expected = "that command was sent before";
                return Err(self.differs(line, "a command", &recorded, expected));
            }
            None => {
                let expected = "that turn asked for no such command";
                return Err(self.differs(line, "a command", &recorded, expected));
            }
        };
        // no outcome is due for a command that has none
        let settled = !self.machine.settles.values().any(|of| *of == command);
        self.seen.sent += 1;
        self.attempts
            .insert(name.to_owned(), Attempt { command, settled });
        Ok(())
    }
}
