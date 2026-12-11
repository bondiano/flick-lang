//! The bundles of named dictionaries a module declares, which a module
//! contract's `proof name where lawful C T from value` requirement matches.

use serde::{Deserialize, Serialize};

use crate::types::{Bundle, GoalType, ProofInfo, Type};

/// `proof name where lawful C T from value` of the module: `head` is the
/// constraint `C T`, and `value` the top-level value of the module whose
/// dictionary the proof certifies. Whether it checks is decided where a
/// contract asks for it, by replaying it against the module's definitions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Certificate {
    pub proof: String,
    pub head: Type,
    pub module: String,
    pub value: String,
}

/// The certificates among `proofs`: each bundle of a named dictionary.
pub fn certificates(proofs: &[ProofInfo]) -> Vec<Certificate> {
    (proofs.iter())
        .filter_map(|proof| match &proof.goal {
            GoalType::Lawful(Bundle {
                head,
                subject: Some((module, value)),
                ..
            }) => Some(Certificate {
                proof: proof.name.clone(),
                head: head.clone(),
                module: module.clone(),
                value: value.clone(),
            }),
            _ => None,
        })
        .collect()
}
