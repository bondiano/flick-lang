//! The premises of a scheme besides its facts of regions.

use std::slice;

use super::{Scheme, Type};
use crate::ownership::capabilities::Given;

/// A premise of a scheme that passes no evidence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Premise {
    /// A right-biased record union: both operands and the result.
    Overlay(Box<[Type; 3]>),
    /// What everything a value of the type or the code under a capture row
    /// reaches must have (`docs/formal/capabilities.md`).
    Holds(Given, Type),
    /// The same of every error of a row.
    ErrorsHold(Given, Type),
}

impl Premise {
    pub(crate) fn map(&self, mut f: impl FnMut(&Type) -> Type) -> Self {
        match self {
            Self::Overlay(parts) => Self::Overlay(Box::new(parts.each_ref().map(&mut f))),
            Self::Holds(given, t) => Self::Holds(*given, f(t)),
            Self::ErrorsHold(given, t) => Self::ErrorsHold(*given, f(t)),
        }
    }

    pub(crate) fn types(&self) -> &[Type] {
        match self {
            Self::Overlay(parts) => &**parts,
            Self::Holds(_, t) | Self::ErrorsHold(_, t) => slice::from_ref(t),
        }
    }
}

impl Scheme {
    pub(crate) fn map_premises(&self, f: impl Fn(&Type) -> Type) -> Vec<Premise> {
        self.premises.iter().map(|p| p.map(&f)).collect()
    }

    /// The types its premises are about.
    pub(crate) fn premise_types(&self) -> impl Iterator<Item = &Type> {
        self.premises.iter().flat_map(Premise::types)
    }

    /// Whether it has a premise on a record union.
    pub(crate) fn has_overlay(&self) -> bool {
        (self.premises.iter()).any(|p| matches!(p, Premise::Overlay(_)))
    }
}
