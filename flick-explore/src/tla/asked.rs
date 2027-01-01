//! What a spec asks, as definitions of a module.

use std::fmt::Write as _;

use flick_spec::{Channel, Given, Reader, Term};

use super::value::{BEYOND, expression, is_computed, measured};
use super::{Exposed, Left, Stops, rules};
use crate::explored::{Explored, opened};
use crate::inputs::Inputs;
use crate::search::{Finding, Move, Reached, Search};
use crate::spec::{Fair, Property, Rule, Spec, Where, given, is_like};

/// A module as it is written, with what its names mean.
pub struct Writer<'f, 'r, 'a> {
    /// What the module lists. None for a module of rules, which lists nothing.
    pub found: Option<&'f Search>,
    /// What the states show that the conditions are tried on: all that there
    /// are, or the first one.
    pub shown: &'f [Term],
    pub given: &'f Inputs,
    /// How many steps from the start no input comes any more.
    pub depth: Option<usize>,
    pub reader: &'r mut Reader<'a>,
    /// The definitions of the properties.
    pub body: String,
    pub config: String,
    pub properties: Vec<Exposed>,
    pub left: Vec<Left>,
    pub stops: Vec<Stops>,
}

impl Writer<'_, '_, '_> {
    /// Writes what a property asks. An error says why the module cannot ask it.
    pub fn property(
        &mut self,
        model: Explored<'_>,
        spec: &Spec,
        n: usize,
        property: &Property,
    ) -> Result<(), String> {
        match self.found.map(|found| &found.findings[n - 1]) {
            Some(Finding::Vacuous) => {
                return Err("`vacuous`: no state is one that it starts in".to_owned());
            }
            Some(Finding::Error(why)) => return Err(why.clone()),
            Some(Finding::Unsupported(why)) => return Err(why.what.clone()),
            _ => {}
        }
        let is_part = self.given.is_part();
        let why = match &property.rule {
            Rule::Settles => Some("the module has no rules inside a step"),
            Rule::GoesOn if is_part => Some("an input that was not tried may lead on"),
            Rule::Eventually(_) | Rule::LeadsTo(..) if self.depth.is_some() => {
                Some("a run may go on after `max_depth`")
            }
            Rule::Eventually(_) | Rule::LeadsTo(..) if is_part && !spec.fairness.is_empty() => {
                Some("an input that was not tried may be one that is fair")
            }
            _ => None,
        };
        if let Some(why) = why {
            return Err(why.to_owned());
        }
        let mut listed = None;
        let (kind, formula) = match &property.rule {
            Rule::Always(ways) => ("INVARIANT", self.like(ways, &mut listed)?),
            Rule::Eventually(ways) => ("PROPERTY", format!("<>{}", self.like(ways, &mut listed)?)),
            Rule::LeadsTo(from, to) => {
                let from = self.like(from, &mut listed)?;
                (
                    "PROPERTY",
                    format!("{from} ~> {}", self.like(to, &mut listed)?),
                )
            }
            Rule::Each(holds) => ("INVARIANT", self.each(property, holds, n, &mut listed)?),
            Rule::GoesOn => {
                listed = (self.found).map(|_| "`done` is of the whole state".to_owned());
                ("INVARIANT", self.goes_on(model)?)
            }
            Rule::Settles => return Ok(()),
        };
        let name = format!("Asked_{n}");
        // a name of the user may end a comment line and nothing else
        let said = property.name.replace(char::is_control, " ");
        write!(self.body, "\\* {said}\n{name} == {formula}\n\n").expect("a string");
        writeln!(self.config, "{kind} {name}").expect("a string");
        self.properties.push(Exposed {
            name,
            property: property.name.clone(),
            form: property.rule.form(),
            listed,
        });
        Ok(())
    }

    /// What a condition asks of values that are not known. A table has each
    /// value, and lists them where the condition needs the length of a list.
    fn formula(&mut self, holds: &Term, given: Vec<Term>) -> Term {
        match self.found {
            Some(_) => self.reader.holds(holds, given),
            None => opened(self.reader, |reader| reader.holds(holds, given.clone())),
        }
    }

    /// That a state is like one of `ways`: a formula of what it shows, or the
    /// list of these states.
    fn like(&mut self, ways: &[Where], listed: &mut Option<String>) -> Result<String, String> {
        let states = self.shown;
        let formula = ways.iter().map(|way| match way {
            Where::Phase(phase) => Ok(format!(
                "(shown.phase = {})",
                expression(self.reader, phase, "")?
            )),
            Where::Such(holds) => {
                let holds = self.formula(holds, vec![Term::Given(Given::State)]);
                let parts = measured(&holds);
                if !states.iter().all(|state| is_computed(&parts, state)) {
                    return Err(BEYOND.to_owned());
                }
                expression(self.reader, &holds, "shown")
            }
        });
        let why = match formula.collect::<Result<Vec<_>, _>>() {
            Ok(formula) => return Ok(format!("({})", formula.join(" \\/ "))),
            Err(why) => why,
        };
        if self.found.is_none() {
            return Err(why);
        }
        let states = (states.iter().zip(1..)).filter_map(|(shown, n)| {
            match is_like(self.reader, ways, shown).as_bool() {
                Some(true) => Some(Ok(n)),
                Some(false) => None,
                None => Some(Err(why.clone())),
            }
        });
        let states = states.collect::<Result<Vec<usize>, _>>()?;
        listed.get_or_insert(why);
        Ok(format!("(at \\in {})", set(&states)))
    }

    /// That a condition holds of the step before, the same way.
    fn each(
        &mut self,
        property: &Property,
        holds: &Term,
        n: usize,
        listed: &mut Option<String>,
    ) -> Result<String, String> {
        let part = |name: &str| Term::Given(Given::State).field(name);
        let parts = ["before", "event", "after", "commands"].map(part);
        let formula = self.formula(holds, parts.into());
        let inputs = &self.given.all;
        let event =
            |(channel, input): &(Channel, Term)| given(&property.module, *channel, input.clone());
        let events = (inputs.iter()).map(|input| expression(self.reader, &event(input), ""));
        let reached = self.found.map(|found| &found.reached);
        let given = |reached: &Reached, step: &Move| {
            [
                reached.states[step.from].clone(),
                event(&inputs[step.input]),
                reached.states[step.to].clone(),
                Term::List(step.commands.clone()),
            ]
        };
        let names = ["before", "event", "after", "commands"].map(str::to_owned);
        let parts = measured(&formula);
        let whole = |given: [Term; 4]| Term::record(names.clone().into_iter().zip(given).collect());
        let computed = parts.is_empty()
            || match reached {
                Some(reached) => (reached.steps.iter())
                    .all(|step| is_computed(&parts, &whole(given(reached, step)))),
                None => inputs.iter().all(|input| {
                    let [before, after] = [0; 2].map(|first| self.shown[first].clone());
                    let none = Term::List(Vec::new());
                    is_computed(&parts, &whole([before, event(input), after, none]))
                }),
            };
        let written = if computed {
            expression(self.reader, &formula, "step")
        } else {
            Err(BEYOND.to_owned())
        };
        let written = written.and_then(|formula| {
            let events: Vec<String> = events.collect::<Result<_, _>>()?;
            Ok((formula, events.join(", ")))
        });
        let why = match written {
            Ok((formula, events)) => {
                let given =
                    format!("Event_{n} == <<{events}>>\nStep_{n}(step) ==\n  {formula}\n\n");
                self.body.push_str(&given);
                return Ok(if reached.is_some() {
                    format!(
                        "last = <<>> \\/\n  LET taken == Out[last[1]][last[2]] IN Step_{n}([before |-> Shown[last[1]],\n    event |-> Event_{n}[taken[1]], after |-> Shown[taken[2]], commands |-> taken[3]])"
                    )
                } else {
                    format!(
                        "last = <<>> \\/\n  Step_{n}([before |-> last[1], event |-> Event_{n}[last[2]], after |-> shown,\n    commands |-> last[3]])"
                    )
                });
            }
            Err(why) => why,
        };
        let Some(reached) = reached else {
            return Err(why);
        };
        let mut place = vec![0; reached.states.len()];
        let mut steps = vec!["<<>>".to_owned()];
        for step in &reached.steps {
            place[step.from] += 1;
            match self
                .reader
                .holds(holds, given(reached, step).into())
                .as_bool()
            {
                Some(true) => steps.push(format!("<<{}, {}>>", step.from + 1, place[step.from])),
                Some(false) => {}
                None => return Err(why),
            }
        }
        *listed = Some(why);
        Ok(format!("last \\in {{{}}}", steps.join(", ")))
    }

    /// That a step leads on from each state where something has to happen.
    fn goes_on(&mut self, model: Explored<'_>) -> Result<String, String> {
        let done = |reader: &mut Reader<'_>, state: &Term| match model {
            Explored::System(system) => system.done(reader, state),
            Explored::Machine(_) => Term::bool(true),
        };
        let Some(reached) = self.found.map(|found| &found.reached) else {
            let state = Term::Given(Given::State);
            let done = opened(self.reader, |reader| done(reader, &state));
            let (given, formula, whys) = rules::goes_on(
                self.reader,
                &done,
                model.initial(),
                self.depth,
                self.given.all.len(),
            );
            self.body.push_str(&given);
            if !whys.is_empty() {
                self.stops.push(Stops { input: None, whys });
            }
            return Ok(formula);
        };
        let mut ends = Vec::new();
        for (i, state) in reached.whole.iter().enumerate() {
            let done = done(self.reader, state);
            // nothing was tried in a state at `max_depth`
            match done.as_bool() {
                Some(true) => ends.push(i + 1),
                _ if i >= reached.tried => ends.push(i + 1),
                Some(false) => {}
                None => {
                    let why = done.unknown().map(|why| why.what.clone());
                    return Err(why.unwrap_or_else(|| format!("`done`, which is {done}")));
                }
            }
        }
        let ends = set(&ends);
        Ok(format!(
            "at \\in {ends} \\/ \\E n \\in 1..Len(Out[at]) : Out[at][n][2] # at"
        ))
    }

    /// What no run puts off for ever: the inputs of each clause.
    pub fn fairness(&mut self, all: &[Fair]) -> Result<String, String> {
        let mut text = String::new();
        for fair in all {
            let mut takes = Vec::new();
            for (i, (channel, input)) in self.given.all.iter().enumerate() {
                let is = fair.is(self.reader, *channel, input.clone());
                match is.as_bool() {
                    Some(true) => takes.push(i + 1),
                    Some(false) => {}
                    None => return Err(format!("`{}`, which nothing decides", fair.name)),
                }
            }
            let kind = if fair.strong { "SF" } else { "WF" };
            write!(text, "\n  /\\ {kind}_changes(Take({}))", set(&takes)).expect("a string");
        }
        Ok(text)
    }
}

pub fn set(all: &[usize]) -> String {
    let all: Vec<String> = all.iter().map(ToString::to_string).collect();
    format!("{{{}}}", all.join(", "))
}
