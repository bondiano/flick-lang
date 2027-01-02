//! That one machine of a program decides as another one does, in a form that a
//! file can keep and another process can check.

use std::fmt;

use flick_explore::Subject;
use flick_explore::sim::{Simulation, Unlike};
use serde::{Deserialize, Serialize};

use crate::canonical::address::ArtifactHash;

/// Two machines of a program, and the states of them that stand for each other.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MachineSim {
    /// The version of what a step means.
    pub semantics: u32,
    pub reference: Subject,
    /// A `machine` block or a `Machine.Model`, which may have other states.
    pub candidate: Subject,
    pub simulation: Simulation,
}

impl MachineSim {
    /// What a search for the candidate was given: the code of the reference.
    pub fn input(&self) -> ArtifactHash {
        let digest = self.reference.digest.as_deref().unwrap_or_default();
        ArtifactHash::from_payload(digest.as_bytes())
    }
}

/// Why one machine is not known to decide as another.
#[derive(Debug, Clone, PartialEq)]
pub enum NotSimulated {
    /// The program has no such value, or none that is a machine.
    Unknown(String),
    /// The claim is about other code, by the name of what changed.
    Stale(String),
    Unlike(Unlike),
}

impl fmt::Display for NotSimulated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unknown(name) => write!(f, "{name} is no machine of this program"),
            Self::Stale(what) => write!(f, "{what} changed since then"),
            Self::Unlike(why) => why.fmt(f),
        }
    }
}
