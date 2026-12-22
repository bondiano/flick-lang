//! Preflight progress evaluation and JSON capability report generation (`#1291`).

use serde_json::{Value, json};

use super::{
    AtomicOperation, AtomicProfile, AtomicRepr, PreflightOutcome, ProgressClaim, ProgressGuarantee,
    ProgressRequirement, claim_for,
};

impl ProgressClaim {
    #[must_use]
    pub fn to_json(&self) -> Value {
        let conditional_requires = match self.progress {
            ProgressGuarantee::Conditional(req) => Some(req),
            _ => None,
        };
        json!({
            "profile": self.profile.id(),
            "execution_model": self.profile.execution_model(),
            "operation": self.operation.name(),
            "representation": self.representation.name(),
            "width_bits": self.width_bits,
            "alignment_bytes": self.alignment_bytes,
            "lowered_order": self.lowered_order,
            "semantic_atomicity": self.semantic_atomicity,
            "progress": self.progress.kind_name(),
            "conditional_requires": conditional_requires,
            "cost_factors": self.cost_factors,
            "assumptions": self.assumptions,
            "evidence": self.evidence,
        })
    }
}

/// Evaluates a caller/build progress requirement BEFORE execution.
#[must_use]
pub fn preflight(
    profile: AtomicProfile,
    operation: AtomicOperation,
    repr: AtomicRepr,
    requirement: ProgressRequirement,
) -> PreflightOutcome {
    let claim = claim_for(profile, operation, repr);
    if !claim.semantic_atomicity || claim.progress == ProgressGuarantee::Unsupported {
        return PreflightOutcome::Rejected {
            reason: format!(
                "`{}` on `{}` is unsupported on profile `{}`",
                operation.name(),
                repr.name(),
                profile.id()
            ),
            claim,
        };
    }
    match requirement {
        ProgressRequirement::SemanticAtomic => PreflightOutcome::Satisfied(claim),
        ProgressRequirement::LockFreeStrict => match claim.progress {
            ProgressGuarantee::LockFree => PreflightOutcome::Satisfied(claim),
            ProgressGuarantee::CooperativeAtomic => PreflightOutcome::Rejected {
                reason: format!(
                    "explicit lock-free guarantee rejected on cooperative single-threaded profile `{}` for `{}` (`{}`)",
                    profile.id(),
                    operation.name(),
                    repr.name()
                ),
                claim,
            },
            ProgressGuarantee::BlockingFallback => PreflightOutcome::Rejected {
                reason: format!(
                    "explicit lock-free guarantee rejected: `{}` uses a blocking fallback on `{}`",
                    operation.name(),
                    profile.id()
                ),
                claim,
            },
            ProgressGuarantee::Conditional(why) => PreflightOutcome::Rejected {
                reason: format!(
                    "explicit lock-free guarantee rejected for `{}` on `{}`: {why}",
                    operation.name(),
                    profile.id()
                ),
                claim,
            },
            ProgressGuarantee::Unsupported => unreachable!("handled above"),
        },
        ProgressRequirement::LockFreeOrFallback => match claim.progress {
            ProgressGuarantee::LockFree => PreflightOutcome::Satisfied(claim),
            ProgressGuarantee::CooperativeAtomic => PreflightOutcome::SatisfiedWithFallback {
                notice: format!(
                    "fallback notice: `{}` on `{}` provides cooperative single-threaded atomicity, not preemptive hardware lock-free progress",
                    operation.name(),
                    profile.id()
                ),
                claim,
            },
            ProgressGuarantee::BlockingFallback => PreflightOutcome::SatisfiedWithFallback {
                notice: format!(
                    "fallback notice: `{}` on `{}` uses a blocking fallback",
                    operation.name(),
                    profile.id()
                ),
                claim,
            },
            ProgressGuarantee::Conditional(why) => PreflightOutcome::SatisfiedWithFallback {
                notice: format!(
                    "fallback notice: `{}` on `{}` is conditional ({why})",
                    operation.name(),
                    profile.id()
                ),
                claim,
            },
            ProgressGuarantee::Unsupported => unreachable!("handled above"),
        },
    }
}

/// Builds the full machine-readable progress report JSON for a backend profile.
#[must_use]
pub fn profile_report_json(profile: AtomicProfile) -> Value {
    let mut claims = Vec::new();
    for op in AtomicOperation::ALL {
        let reprs: &[AtomicRepr] = if op.is_snapshot() {
            &[AtomicRepr::SnapshotPointer]
        } else if op == AtomicOperation::ScalarFetchAddSub {
            &[
                AtomicRepr::Int8,
                AtomicRepr::Int16,
                AtomicRepr::Int32,
                AtomicRepr::Int64,
                AtomicRepr::UInt8,
                AtomicRepr::UInt16,
                AtomicRepr::UInt32,
                AtomicRepr::UInt64,
            ]
        } else {
            &[
                AtomicRepr::Bool,
                AtomicRepr::Int8,
                AtomicRepr::Int16,
                AtomicRepr::Int32,
                AtomicRepr::Int64,
                AtomicRepr::UInt8,
                AtomicRepr::UInt16,
                AtomicRepr::UInt32,
                AtomicRepr::UInt64,
            ]
        };
        for &repr in reprs {
            claims.push(claim_for(profile, op, repr).to_json());
        }
    }
    json!({
        "profile": profile.id(),
        "execution_model": profile.execution_model(),
        "descriptor_capabilities": profile.required_descriptor_capabilities(),
        "claims": claims,
    })
}
