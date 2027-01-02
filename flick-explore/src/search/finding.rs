//! What is known of a property, and why a search ended.

use flick_spec::{Place, Unsupported};

use super::Wait;
use crate::inside::Unsettled;
use crate::scenario::Occurrence;

/// Why a search ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stop {
    /// Every input was given in every state that was reached.
    Finished,
    /// The states at `max_depth` got no input.
    Depth,
    /// There are more states than `max_states`.
    States,
    /// The states are too large to keep them all.
    Size,
    /// Every property has a counterexample.
    Settled,
    /// The search has a limit that it cannot have, or the machine starts in a
    /// state that no term says.
    Unstarted,
}

/// What is known of a property, from the most to the least.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Finding {
    /// It holds in every state the machine can reach, or for every step.
    VerifiedFinite,
    /// It holds in every state of every run, or of every step there, whatever
    /// the values: shown by induction, for which these other conditions hold
    /// as well. No search was made.
    Proved(Vec<String>),
    /// It holds up to `max_depth`, and for the values that the spec gives.
    CheckedWithinBounds,
    /// It may or may not hold: the search was not complete, for this reason.
    Inconclusive(String),
    /// No proof was found, for this reason. That is no fault of the machine:
    /// a step that breaks it may start where no run comes.
    Unproved(String, Place),
    /// Code that no term says decides it.
    Unsupported(Unsupported),
    /// The spec asks what no search can do.
    Error(String),
    /// No state is one that it starts in, so it says nothing.
    Vacuous,
    /// These inputs, one after another, lead to where it does not hold.
    Counterexample(Vec<Occurrence>),
    /// This run never comes to where it has to.
    Waits(Wait),
    /// The machine cannot decide this input.
    Unsettled(Box<Unsettled>),
}

impl Finding {
    /// Whether it holds of every state and every input.
    pub const fn is_complete(&self) -> bool {
        matches!(self, Finding::VerifiedFinite | Finding::Proved(_))
    }

    /// Whether nothing that is found later says more: an input that leads to
    /// where the property does not hold.
    pub(super) const fn is_last(&self) -> bool {
        matches!(self, Finding::Counterexample(_) | Finding::Unsettled(_))
    }

    /// Whether nothing is wrong as far as the spec asks to look.
    pub const fn is_good(&self) -> bool {
        self.is_complete() || matches!(self, Finding::CheckedWithinBounds)
    }
}
