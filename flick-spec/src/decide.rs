//! What a machine does with values: the rules of a description for a state
//! and an input that are known.

use crate::machine::{Channel, Machine, Outcome, Rule};
use crate::term::{Given, Place, Term, Unsupported};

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
        let (Term::Con(phase, _), Term::Con(input, _)) = (shown.clone().field("phase"), input)
        else {
            return None;
        };
        (self.rules.iter()).find(|rule| {
            rule.channel == channel && rule.phase == phase.name && rule.input == input.name
        })
    }

    /// Decides an input as the program does.
    pub fn decide(
        &self,
        channel: Channel,
        state: &Term,
        input: &Term,
    ) -> Result<Decision, Unsupported> {
        let nothing = || Unsupported {
            what: "an input that no rule of the machine names".into(),
            at: Place::default(),
        };
        let shown = self.show(state)?;
        let rule = (self.rule(channel, &shown, input)).ok_or_else(nothing)?;
        let value = |term: &Term| {
            let term = term.clone().given(Given::State, state);
            known(term.given(Given::Input, input))
        };
        'cases: for case in &rule.cases {
            // a condition may ask only what those before it leave open
            for condition in &case.when {
                if value(condition)?.as_bool() != Some(true) {
                    continue 'cases;
                }
            }
            return match &case.outcome {
                Outcome::Accepted {
                    state, commands, ..
                } => match value(commands)? {
                    Term::List(commands) => Ok(Decision::Accepted {
                        state: value(state)?,
                        commands,
                    }),
                    _ => Err(nothing()),
                },
                Outcome::Rejected(reason) => Ok(Decision::Rejected(value(reason)?)),
                Outcome::Unsupported(why) => Err(why.clone()),
            };
        }
        Err(nothing())
    }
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
