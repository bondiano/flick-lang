//! What the IR plugins of a build did, one after another.

use super::certified::Claim;
use crate::ir::identity::{ArtifactHash, CborValue, FactHash, encode_frame};
use crate::logic::rewrite::Basis;

const DOMAIN: &str = "flick:ir-chain:v1";

/// The steps of a build, in the order in which they ran.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Chain {
    /// The program before the first one.
    start: ArtifactHash,
    steps: Vec<Step>,
}

/// One plugin that gave another program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    /// The package of the plugin.
    pub plugin: String,
    /// The digest of its component.
    pub component: ArtifactHash,
    /// The program that it gave.
    pub output: ArtifactHash,
    /// What it changed, each part with evidence that was checked. `None` for a
    /// program without evidence.
    pub claims: Option<Vec<Claim>>,
}

impl Chain {
    pub fn new(start: ArtifactHash) -> Self {
        let steps = Vec::new();
        Self { start, steps }
    }

    pub fn push(&mut self, step: Step) {
        self.steps.push(step);
    }

    pub fn steps(&self) -> &[Step] {
        &self.steps
    }

    /// The steps up to the first one without evidence. What a later one claims
    /// is about the program that this one left, and not about the source.
    pub fn certified(&self) -> &[Step] {
        let end = self.steps.iter().position(|step| step.claims.is_none());
        &self.steps[..end.unwrap_or(self.steps.len())]
    }

    /// The digest of the steps with all that they claim, in their order.
    pub fn digest(&self) -> FactHash {
        let steps = self.steps.iter().map(|step| {
            let claims = step.claims.as_ref().map_or(CborValue::Null, |claims| {
                CborValue::Array(claims.iter().map(claimed).collect())
            });
            CborValue::Array(vec![
                step.plugin.as_str().into(),
                CborValue::semantic_ref(step.component),
                CborValue::semantic_ref(step.output),
                claims,
            ])
        });
        let payload = CborValue::Array(vec![
            CborValue::semantic_ref(self.start),
            CborValue::Array(steps.collect()),
        ]);
        let frame = encode_frame(DOMAIN, 1, &payload).expect("a domain and a version");
        FactHash::from_payload(&frame)
    }
}

fn claimed(claim: &Claim) -> CborValue {
    let (basis, count) = match claim.basis {
        Basis::Kernel => ("kernel", 0),
        Basis::Cases(n) => ("cases", n),
        Basis::Folds(n) => ("folds", n),
        Basis::Linear => ("linear", 0),
    };
    CborValue::Array(vec![
        claim.module.as_str().into(),
        claim.function.as_str().into(),
        CborValue::Array(claim.path.iter().map(|step| (*step).into()).collect()),
        claim.profile.name.into(),
        claim.profile.version.into(),
        basis.into(),
        CborValue::Unsigned(u64::try_from(count).unwrap_or(u64::MAX)),
        CborValue::semantic_ref(claim.key),
    ])
}
