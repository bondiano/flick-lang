//! The steps of a run, each made again by the decisions of the machine.

use flick_spec::{Channel, Decision, Reader, Term};
use serde::{Deserialize, Serialize};

use crate::explored::Explored;
use crate::inputs::fits;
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
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Moment {
    /// Of the whole state, also of what the machine does not show.
    pub state: String,
    pub shown: Term,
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
    let moment = |state: &Term, reader: &mut Reader<'_>| {
        Some(Moment {
            state: digest(state),
            shown: model.show(reader, state).ok()?,
        })
    };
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
        });
        states.push(state);
        (state, before) = (next, after);
    }
    states.push(state);
    Some(Walk {
        steps: made,
        states,
    })
}
