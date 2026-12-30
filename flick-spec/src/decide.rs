//! What a machine does with values: the rules of a description for a state
//! and an input that are known.

use crate::machine::{Channel, Machine, Outcome, Rule};
use crate::term::{Given, Place, Term, Unsupported};
use crate::text::Path;

/// What the machine makes of one input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Decision {
    Accepted {
        state: Term,
        commands: Vec<Term>,
    },
    /// Why, as a `Refusal`. The state stays.
    Rejected(Term),
}

impl Machine {
    /// What the machine shows of a state.
    pub fn show(&self, state: &Term) -> Result<Term, Unsupported> {
        known(self.observe.clone().given(Given::State, state))
    }

    /// The rule for an input in the phase of a shown state.
    pub fn rule(&self, channel: Channel, shown: &Term, input: &Term) -> Option<&Rule> {
        found(&self.rules, channel, shown, input)
    }

    /// Decides an input as the program does.
    pub fn decide(
        &self,
        channel: Channel,
        state: &Term,
        input: &Term,
    ) -> Result<Decision, Unsupported> {
        let shown = self.show(state)?;
        one_rule(&self.rules, channel, &shown, state, input).map(|(decision, _)| decision)
    }
}

fn found<'a>(rules: &'a [Rule], channel: Channel, shown: &Term, input: &Term) -> Option<&'a Rule> {
    let Term::Con(input, _) = input else {
        return None;
    };
    let phase = Path(&shown.clone().field("phase")).to_string();
    (rules.iter())
        .find(|rule| rule.channel == channel && rule.phase == phase && rule.input == input.name)
}

/// What the one of `rules` for an input decides, with what it raises. `shown`
/// is what the machine shows of the state.
pub fn one_rule(
    rules: &[Rule],
    channel: Channel,
    shown: &Term,
    state: &Term,
    input: &Term,
) -> Result<(Decision, Vec<Term>), Unsupported> {
    let nothing = || Unsupported {
        what: "an input that no rule of the machine names".into(),
        at: Place::default(),
    };
    let value = |term: &Term| {
        let term = term.clone().given(Given::State, state);
        known(term.given(Given::Input, input))
    };
    let all = |term: &Term| match value(term)? {
        Term::List(items) => Ok(items),
        _ => Err(nothing()),
    };
    'cases: for case in &found(rules, channel, shown, input)
        .ok_or_else(nothing)?
        .cases
    {
        // a condition may ask only what those before it leave open
        for condition in &case.when {
            if value(condition)?.as_bool() != Some(true) {
                continue 'cases;
            }
        }
        let decision = match &case.outcome {
            Outcome::Accepted {
                state, commands, ..
            } => Decision::Accepted {
                commands: all(commands)?,
                state: value(state)?,
            },
            Outcome::Rejected(reason) => Decision::Rejected(value(reason)?),
            Outcome::Unsupported(why) => return Err(why.clone()),
        };
        return Ok((decision, all(&case.raised)?));
    }
    Err(nothing())
}

/// The term, when it is a value.
pub fn known(term: Term) -> Result<Term, Unsupported> {
    if term.is_value() {
        return Ok(term);
    }
    Err(term.unknown().cloned().unwrap_or_else(|| Unsupported {
        what: "an operator whose result the backends may give differently".into(),
        at: Place::default(),
    }))
}
