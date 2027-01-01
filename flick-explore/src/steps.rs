//! The steps of a run, each made again by the decisions of the machine.

use flick_spec::{Channel, Decision, Machine, Reader, Term, Unsupported};
use serde::{Deserialize, Serialize};

use crate::explored::Explored;
use crate::inputs::fits;
use crate::inside::Inner;
use crate::record::digest;
use crate::scenario::{Answer, Occurrence};

/// One input that the machine took. The same input in the same state is
/// another occurrence each time.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    /// From 1, with none left out.
    pub occurrence: usize,
    pub channel: Channel,
    /// The transition of the graph, as `Writing+Append`.
    pub transition: String,
    pub input: Term,
    pub before: Moment,
    pub after: Moment,
    pub commands: Vec<Term>,
    /// The rules that ran for it, one after another, when there are several.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inside: Vec<Inner>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Moment {
    /// Of the whole state, also of what the machine does not show.
    pub state: String,
    pub shown: Term,
}

impl Moment {
    /// None when the view of the machine cannot be read.
    pub(crate) fn of(model: Explored<'_>, reader: &mut Reader<'_>, state: &Term) -> Option<Moment> {
        Some(Moment {
            state: digest(state),
            shown: model.show(reader, state).ok()?,
        })
    }

    pub(crate) fn new(machine: &Machine, state: &Term) -> Result<Moment, Unsupported> {
        Ok(Moment {
            state: digest(state),
            shown: machine.show(state)?,
        })
    }
}

impl Step {
    pub(crate) fn given(&self) -> Occurrence {
        Occurrence {
            channel: self.channel,
            input: self.input.clone(),
            command: None,
            before: self.before.shown.clone(),
            after: self.after.shown.clone(),
            answer: Answer::Accepted(self.commands.clone()),
            inside: self.inside.clone(),
        }
    }
}

/// The steps of a run with the whole states around them: one more than steps.
pub struct Walk {
    pub steps: Vec<Step>,
    pub states: Vec<Term>,
}

/// The steps that the model makes of these inputs. None when it refuses one.
pub fn walk(model: Explored<'_>, reader: &mut Reader<'_>, way: &[Occurrence]) -> Option<Walk> {
    walk_while(model, reader, way, |_, _, _| true)
}

/// The same, and none as soon as `keeps` does not hold of a step and the state
/// after it.
pub fn walk_while(
    model: Explored<'_>,
    reader: &mut Reader<'_>,
    way: &[Occurrence],
    mut keeps: impl FnMut(&Reader<'_>, &Step, &Term) -> bool,
) -> Option<Walk> {
    let moment = |state: &Term, reader: &mut Reader<'_>| Moment::of(model, reader, state);
    let mut state = model.initial().clone();
    let mut before = moment(&state, reader)?;
    let (mut made, mut states) = (Vec::new(), Vec::new());
    for (given, occurrence) in way.iter().zip(1..) {
        let mut inputs = model.inputs().into_iter();
        let (_, ty) = inputs.find(|(channel, _)| *channel == given.channel)?;
        if !fits(model.types(), ty, &given.input) {
            return None;
        }
        let transition = model.transition(given.channel, &before.shown, &given.input)?;
        let decided = model.decide(reader, given.channel, &state, &given.input);
        let Ok(Decision::Accepted {
            state: next,
            commands,
        }) = decided
        else {
            return None;
        };
        let after = moment(&next, reader)?;
        made.push(Step {
            occurrence,
            channel: given.channel,
            transition,
            input: given.input.clone(),
            before,
            after: after.clone(),
            commands,
            inside: model.inside(given.channel, &state, &given.input),
        });
        if !made.last().is_some_and(|step| keeps(reader, step, &next)) {
            return None;
        }
        states.push(state);
        (state, before) = (next, after);
    }
    states.push(state);
    Some(Walk {
        steps: made,
        states,
    })
}
