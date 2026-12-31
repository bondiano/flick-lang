//! What a machine does with values: the rules of a description for a state
//! and an input that are known.

use crate::machine::{Channel, Machine, Outcome, Rule};
use crate::term::{Given, Place, Term, Unsupported};
use crate::text::phase_of;

/// A value that takes more bytes than this is not computed further: one that
/// doubles in each step would soon fill the memory.
const LARGEST: usize = 100_000_000;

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
        known(
            self.observe.clone().given(Given::State, state),
            Place::default(),
        )
    }

    /// The rule for an input in the phase of a shown state.
    pub fn rule(&self, channel: Channel, shown: &Term, input: &Term) -> Option<&Rule> {
        found((&self.rules, &self.phases), channel, shown, input)
    }

    /// Decides an input as the program does.
    pub fn decide(
        &self,
        channel: Channel,
        state: &Term,
        input: &Term,
    ) -> Result<Decision, Unsupported> {
        let shown = self.show(state)?;
        let decided = one_rule((&self.rules, &self.phases), channel, &shown, state, input);
        match (decided, &self.chart) {
            (Ok((decision, _)), _) => Ok(decision),
            // a long chain of internal events is no one term
            (Err(why), Some(chart)) => {
                let inside = chart.inside(self, channel, state, input)?;
                inside.accepted().ok_or(why)
            }
            (Err(why), None) => Err(why),
        }
    }
}

fn found<'a>(
    (rules, phases): (&'a [Rule], &[String]),
    channel: Channel,
    shown: &Term,
    input: &Term,
) -> Option<&'a Rule> {
    let Term::Con(input, _) = input else {
        return None;
    };
    let phase = phase_of(phases, &shown.clone().field("phase"));
    (rules.iter())
        .find(|rule| rule.channel == channel && rule.phase == phase && rule.input == input.name)
}

/// What the one of `rules` for an input decides, with what it raises. The
/// rules go with the names of the phases, and `shown` is what the machine
/// shows of the state.
pub fn one_rule(
    rules: (&[Rule], &[String]),
    channel: Channel,
    shown: &Term,
    state: &Term,
    input: &Term,
) -> Result<(Decision, Vec<Term>), Unsupported> {
    let nothing = || Unsupported {
        what: "an input that no rule of the machine names".into(),
        at: Place::default(),
    };
    let value = |term: &Term, at: Place| {
        let term = term.clone().given(Given::State, state);
        known(term.given(Given::Input, input), at)
    };
    let all = |term: &Term, at: Place| match value(term, at)? {
        Term::List(items) => Ok(items),
        _ => Err(nothing()),
    };
    'cases: for case in &found(rules, channel, shown, input)
        .ok_or_else(nothing)?
        .cases
    {
        // a condition may ask only what those before it leave open
        for condition in &case.when {
            if value(condition, case.at)?.as_bool() != Some(true) {
                continue 'cases;
            }
        }
        let decision = match &case.outcome {
            Outcome::Accepted {
                state, commands, ..
            } => Decision::Accepted {
                commands: all(commands, case.at)?,
                state: value(state, case.at)?,
            },
            Outcome::Rejected(reason) => Decision::Rejected(value(reason, case.at)?),
            Outcome::Unsupported(why) => return Err(why.clone()),
        };
        return Ok((decision, all(&case.raised, case.at)?));
    }
    Err(nothing())
}

/// The term that the code at `at` gives, when it is a value. One of too many
/// parts inside each other would end the stack of whoever walks over it.
pub fn known(term: Term, at: Place) -> Result<Term, Unsupported> {
    let large = term.is_value() && term.is_flat() && term.bytes() > LARGEST;
    if term.is_value() && term.is_flat() && !large {
        return Ok(term);
    }
    let what = if large {
        "a value of more than 100 MB"
    } else if term.is_value() {
        "a value of too many parts inside each other"
    } else if term.holds_function() {
        "a function as a part of a value"
    } else {
        "an operator whose result the backends may give differently"
    };
    Err(term.unknown().cloned().unwrap_or_else(|| Unsupported {
        what: what.into(),
        at,
    }))
}

#[cfg(test)]
mod tests {
    use flick_ir::Lit;

    use super::*;

    #[test]
    fn a_value_that_fills_the_memory_is_not_computed() {
        let of = |letters| Term::Lit(Lit::String("a".repeat(letters)));
        let at = Place::default;
        assert!(known(of(LARGEST - 100), at()).is_ok());
        let refused = known(of(LARGEST), at()).expect_err("too large");
        assert_eq!(refused.what, "a value of more than 100 MB");
    }
}
