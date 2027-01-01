//! The log of the release inliner: what it tried at each call, and why it
//! took it or not.

use flick_ir::Span;
use serde_json::{Value as JsonValue, json};

/// Which release inlining policy tier evaluated a call site.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InlinePolicy {
    Projection,
    Small,
    SingleUsePrivate,
    Shaped,
    HintAlways,
    KnownCase,
    OptimizeSpeed,
    OptimizeSize,
    CostTrial,
}

impl InlinePolicy {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Projection => "projection",
            Self::Small => "small",
            Self::SingleUsePrivate => "single_use_private",
            Self::Shaped => "shaped",
            Self::HintAlways => "hint_always",
            Self::KnownCase => "known_case",
            Self::OptimizeSpeed => "optimize_speed",
            Self::OptimizeSize => "optimize_size",
            Self::CostTrial => "cost_trial",
        }
    }
}

/// Outcome of a top-level release inlining decision.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InlineDecisionOutcome {
    Accepted,
    DeclinedHintNever,
    DeclinedIneligible,
    DeclinedRecursive,
    DeclinedCost,
    DeclinedSizeBudget,
    DeclinedWorkBudget,
}

impl InlineDecisionOutcome {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Accepted => "accepted",
            Self::DeclinedHintNever => "declined_hint_never",
            Self::DeclinedIneligible => "declined_ineligible",
            Self::DeclinedRecursive => "declined_recursive",
            Self::DeclinedCost => "declined_cost",
            Self::DeclinedSizeBudget => "declined_size_budget",
            Self::DeclinedWorkBudget => "declined_work_budget",
        }
    }
}

/// Per-call-site inlining decision record captured by [`InlineTelemetry`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineDecision {
    pub span: Span,
    pub callee: String,
    pub policy: InlinePolicy,
    pub outcome: InlineDecisionOutcome,
    pub before_nodes: u32,
    pub after_nodes: Option<u32>,
    pub boundary_cost_saved: u32,
}

/// Deterministic call-site inlining decision log aggregated across a module.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InlineTelemetry {
    pub decisions: Vec<InlineDecision>,
}

impl InlineTelemetry {
    #[inline(never)]
    pub(crate) fn record(&mut self, decision: InlineDecision) {
        let static_decline = matches!(
            decision.outcome,
            InlineDecisionOutcome::DeclinedHintNever
                | InlineDecisionOutcome::DeclinedIneligible
                | InlineDecisionOutcome::DeclinedRecursive
        );
        if static_decline
            && self.decisions.iter().any(|d| {
                d.span == decision.span
                    && d.callee == decision.callee
                    && d.outcome == decision.outcome
            })
        {
            return;
        }
        self.decisions.push(decision);
    }

    #[must_use]
    pub fn to_json(&self) -> JsonValue {
        let decisions: Vec<JsonValue> = self
            .decisions
            .iter()
            .map(|d| {
                json!({
                    "file": d.span.file.index(),
                    "start": d.span.start,
                    "end": d.span.end,
                    "callee": d.callee,
                    "policy": d.policy.as_str(),
                    "outcome": d.outcome.as_str(),
                    "before_nodes": d.before_nodes,
                    "after_nodes": d.after_nodes,
                    "boundary_cost_saved": d.boundary_cost_saved,
                })
            })
            .collect();
        json!({ "decisions": decisions })
    }
}
