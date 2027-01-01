//! What a spec asks, as definitions of a module.

use std::fmt::Write as _;

use flick_spec::{Channel, Given, Reader, Term};

use super::value::{BEYOND, expression, is_computed, measured};
use super::{Exposed, Left};
use crate::explored::Explored;
use crate::search::{Finding, Move, Search, Stop};
use crate::spec::{Fair, Property, Rule, Spec, Where, given, is_like};

/// A module as it is written, with what its names mean.
pub struct Writer<'f, 'r, 'a> {
    pub found: &'f Search,
    pub reader: &'r mut Reader<'a>,
    /// The definitions of the properties.
    pub body: String,
    pub config: String,
    pub properties: Vec<Exposed>,
    pub left: Vec<Left>,
}

/// What a search does not give of all that there is.
pub struct Part {
    pub sampled: bool,
    pub untried: Vec<String>,
}

impl Writer<'_, '_, '_> {
    /// Writes what a property asks. An error says why the module cannot ask it.
    pub fn property(
        &mut self,
        model: Explored<'_>,
        spec: &Spec,
        part: &Part,
        n: usize,
        property: &Property,
    ) -> Result<(), String> {
        match &self.found.findings[n - 1] {
            Finding::Vacuous => {
                return Err("`vacuous`: no state is one that it starts in".to_owned());
            }
            Finding::Error(why) => return Err(why.clone()),
            Finding::Unsupported(why) => return Err(why.what.clone()),
            _ => {}
        }
        let is_part = part.sampled || !part.untried.is_empty();
        let why = match &property.rule {
            Rule::Settles => Some("the module has no rules inside a step"),
            Rule::GoesOn if is_part => Some("an input that was not tried may lead on"),
            Rule::Eventually(_) | Rule::LeadsTo(..) if self.found.stop == Stop::Depth => {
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
                listed = Some("`done` is of the whole state".to_owned());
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

    /// That a state is like one of `ways`: a formula of what it shows, or the
    /// list of these states.
    fn like(&mut self, ways: &[Where], listed: &mut Option<String>) -> Result<String, String> {
        let states = &self.found.reached.states;
        let formula = ways.iter().map(|way| match way {
            Where::Phase(phase) => Ok(format!(
                "(shown.phase = {})",
                expression(self.reader, phase, "")?
            )),
            Where::Such(holds) => {
                let holds = self.reader.holds(holds, vec![Term::Given(Given::State)]);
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
        let formula = self.reader.holds(holds, parts.into());
        let reached = &self.found.reached;
        let event =
            |(channel, input): &(Channel, Term)| given(&property.module, *channel, input.clone());
        let events = reached
            .inputs
            .iter()
            .map(|input| expression(self.reader, &event(input), ""));
        let given = |step: &Move| {
            [
                reached.states[step.from].clone(),
                event(&reached.inputs[step.input]),
                reached.states[step.to].clone(),
                Term::List(step.commands.clone()),
            ]
        };
        let names = ["before", "event", "after", "commands"].map(str::to_owned);
        let parts = measured(&formula);
        let whole = |step| Term::record(names.clone().into_iter().zip(given(step)).collect());
        let computed = parts.is_empty()
            || (reached.steps.iter()).all(|step| is_computed(&parts, &whole(step)));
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
                return Ok(format!(
                    "last = <<>> \\/\n  LET taken == Out[last[1]][last[2]] IN Step_{n}([before |-> Shown[last[1]],\n    event |-> Event_{n}[taken[1]], after |-> Shown[taken[2]], commands |-> taken[3]])"
                ));
            }
            Err(why) => why,
        };
        let mut place = vec![0; reached.states.len()];
        let mut steps = vec!["<<>>".to_owned()];
        for step in &reached.steps {
            place[step.from] += 1;
            match self.reader.holds(holds, given(step).into()).as_bool() {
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
        let reached = &self.found.reached;
        let mut ends = Vec::new();
        for (i, state) in reached.whole.iter().enumerate() {
            let done = match model {
                Explored::System(system) => system.done(self.reader, state),
                Explored::Machine(_) => Term::bool(true),
            };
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
            for (i, (channel, input)) in self.found.reached.inputs.iter().enumerate() {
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
