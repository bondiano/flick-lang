//! Runs that never come to where a property says every run comes. What the
//! search finds here is checked again from the start, by the decisions of the
//! machine alone, as is what a file says.

use flick_spec::{Channel, Decision, Reader, Term, Unsupported};
use serde::{Deserialize, Serialize};

use super::{Edge, Finding, Searcher, Stop};
use crate::explored::Explored;
use crate::inputs::inputs;
use crate::runs::{Due, Lasso, Runs};
use crate::scenario::{Occurrence, undecided};
use crate::spec::{Fair, Property, Rule, Spec, Where, is_like};
use crate::steps::walk;

/// A run without an end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Wait {
    pub way: Vec<Occurrence>,
    /// How many steps are before those that it repeats for ever. With none
    /// after them it stays in the last state.
    pub again: usize,
    /// Why it puts off nothing that is fair, for each clause of the spec.
    pub fair: Vec<Met>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Met {
    /// As the clause has it: `Deliver _`.
    pub action: String,
    pub how: How,
}

/// Why a run does not put off an action.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum How {
    /// This step, one of those that it repeats, takes it.
    Taken(usize),
    /// It cannot be taken after this step, and the run comes there again and
    /// again. 0 is the start.
    NotAfter(usize),
    /// It can be taken in none of the states that the run comes to again and
    /// again.
    Never,
}

/// The states that `rule` starts in, if not in the first, and those that a
/// run has to come to.
fn ends(rule: &Rule) -> Option<(Option<&[Where]>, &[Where])> {
    match rule {
        Rule::Eventually(ends) => Some((None, ends)),
        Rule::LeadsTo(starts, ends) => Some((Some(starts), ends)),
        _ => None,
    }
}

impl Searcher<'_, '_, '_> {
    /// Looks for a run that breaks a property of runs.
    pub(super) fn wait(&mut self, stop: Stop, spec: &Spec) {
        let mut of_runs = self.properties.iter().filter_map(|p| ends(&p.rule));
        // without a decision for each input nothing is known of what is fair
        if of_runs.next().is_none() || self.gap.is_some() || self.nodes.is_empty() {
            return;
        }
        let due = self.due(&spec.fairness);
        for (i, property) in self.properties.iter().enumerate() {
            let Some((starts, ends)) = ends(&property.rule) else {
                continue;
            };
            let found = match &due {
                Ok(due) => self.waiting(stop, spec, (property, starts, ends), due),
                Err(finding) => Ok(Some(finding.clone())),
            };
            self.findings[i] = found.unwrap_or_else(|why| Some(Finding::Unsupported(why)));
        }
    }

    fn waiting(
        &mut self,
        stop: Stop,
        spec: &Spec,
        (property, starts, ends): (&Property, Option<&[Where]>, &[Where]),
        due: &[Due],
    ) -> Result<Option<Finding>, Unsupported> {
        let mut like = |ways: &[Where]| -> Result<Vec<bool>, Unsupported> {
            let nodes = self.nodes.iter();
            let like = nodes.map(|node| {
                let like = is_like(self.reader, ways, &node.shown);
                (like.as_bool()).ok_or_else(|| undecided(&like, property.at))
            });
            like.collect()
        };
        let starts = starts.map(&mut like).transpose()?;
        let ends = like(ends)?;
        let edges: Vec<_> = self.steps.iter().map(|step| (step.from, step.to)).collect();
        let without = |due: &[Due]| {
            Runs::new(self.nodes.len(), &edges, due).without(starts.as_deref(), &ends)
        };
        if let Some(run) = without(due) {
            let way = self.occurrences(&run);
            let wait = waits(self.model, self.reader, spec, property, way, run.again);
            return Ok(Some(wait.map_or_else(Finding::Error, Finding::Waits)));
        }
        if stop == Stop::Depth {
            let what = "a run may go on after `max_depth`, and where it comes to is not known";
            return Ok(Some(Finding::Inconclusive(what.into())));
        }
        // as if the values that were not tried did nothing
        let mut tried = due.to_vec();
        for due in &mut tried {
            let given = due.able.iter_mut().take(self.given);
            given.for_each(|able| *able = Some(*able == Some(true)));
        }
        if stop == Stop::Finished && without(&tried).is_some() {
            let what = "with the values that were tried a run never comes there, but another one may let what is fair happen";
            return Ok(Some(Finding::Inconclusive(what.into())));
        }
        let begins = starts.is_none_or(|starts| starts.contains(&true));
        Ok((stop == Stop::Finished && !begins).then_some(Finding::Vacuous))
    }

    /// What is fair, on the states and the steps of the search.
    fn due(&mut self, fair: &[Fair]) -> Result<Vec<Due>, Finding> {
        let mut all = Vec::new();
        for fair in fair {
            let mut is = Vec::new();
            for (channel, input) in &self.inputs.all {
                let one = fair.is(self.reader, *channel, input.clone());
                is.push(
                    (one.as_bool())
                        .ok_or_else(|| Finding::Unsupported(undecided(&one, fair.at)))?,
                );
            }
            // it may be one whose values are not tried
            let some = is.contains(&true);
            if !some && self.inputs.missing.is_empty() && self.inputs.crowded.is_empty() {
                let what = format!("no input that was tried is `{}` of `fairness`", fair.name);
                return Err(Finding::Error(what));
            }
            let steps = self.steps.iter();
            let taken: Vec<_> = steps
                .map(|step| is[step.input] && (step.from != step.to || !step.commands.is_empty()))
                .collect();
            let whole = some && self.inputs.has_all_like(&is);
            let known = |node| (whole && node < self.given).then_some(false);
            let mut able: Vec<_> = (0..self.nodes.len()).map(known).collect();
            for (step, _) in self.steps.iter().zip(&taken).filter(|(_, taken)| **taken) {
                able[step.from] = Some(true);
            }
            all.push(Due {
                strong: fair.strong,
                taken,
                able,
            });
        }
        Ok(all)
    }

    fn occurrences(&self, run: &Lasso) -> Vec<Occurrence> {
        let steps = run.way.iter().map(|&i| &self.steps[i]);
        steps
            .map(|step| {
                let edge = Edge {
                    node: step.from,
                    input: step.input,
                    commands: step.commands.clone(),
                };
                self.explained(&self.nodes[step.to].shown, &edge)
            })
            .collect()
    }
}

/// Checks that the run which repeats the steps of `way` after the first
/// `again` breaks `property` and puts off nothing that is fair. An error says
/// what is wrong with it.
pub fn waits(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    spec: &Spec,
    property: &Property,
    way: Vec<Occurrence>,
    again: usize,
) -> Result<Wait, String> {
    let walked = walk(model, reader, &way).ok_or("its steps are not those of the machine")?;
    let states = &walked.states;
    if again > way.len() || states[again] != states[way.len()] {
        return Err("its last step does not lead back to what it repeats".into());
    }
    let (starts, ends) = ends(&property.rule).ok_or("the property is not of runs")?;
    let mut like = |ways: &[Where], state: &Term| {
        let shown = model.show(reader, state).ok()?;
        is_like(reader, ways, &shown).as_bool()
    };
    let mut waits = starts.is_none();
    for state in states {
        match like(ends, state) {
            Some(true) => waits = false,
            Some(false) => {
                waits |= starts.is_some_and(|starts| like(starts, state) == Some(true));
            }
            None => return Err("nothing says whether it comes there".into()),
        }
    }
    let mut around = states[again..].iter();
    if !waits || !around.all(|state| like(ends, state) == Some(false)) {
        return Err("it comes to where it has to".into());
    }
    let inputs = inputs(model, &spec.domains);
    let mut met = Vec::new();
    for fair in &spec.fairness {
        let mut is = |channel: Channel, input: &Term| {
            fair.is(reader, channel, input.clone()).as_bool() == Some(true)
        };
        let taken = (again..way.len()).find(|&i| {
            let (step, moved) = (&walked.steps[i], states[i] != states[i + 1]);
            (moved || !step.commands.is_empty()) && is(step.channel, &step.input)
        });
        let own = (inputs.all.iter()).map(|(channel, input)| is(*channel, input));
        let own: Vec<bool> = own.collect();
        let whole = own.contains(&true) && inputs.has_all_like(&own);
        let mut able = |state: &Term| {
            let mut own = inputs.all.iter().zip(&own).filter(|(_, own)| **own);
            own.any(
                |((channel, input), _)| match model.decide(reader, *channel, state, input) {
                    Ok(Decision::Accepted {
                        state: next,
                        commands,
                    }) => next != *state || !commands.is_empty(),
                    Ok(Decision::Rejected(_)) => false,
                    Err(_) => true,
                },
            )
        };
        let how = if let Some(i) = taken {
            How::Taken(i + 1)
        } else if !whole {
            return Err(format!("nothing says whether `{}` can be taken", fair.name));
        } else if fair.strong {
            if states[again..].iter().any(&mut able) {
                return Err(format!("it puts off `{}` for ever", fair.name));
            }
            How::Never
        } else {
            let unable = (again..states.len()).find(|&i| !able(&states[i]));
            How::NotAfter(unable.ok_or_else(|| format!("it puts off `{}` for ever", fair.name))?)
        };
        met.push(Met {
            action: fair.name.clone(),
            how,
        });
    }
    Ok(Wait {
        way,
        again,
        fair: met,
    })
}
