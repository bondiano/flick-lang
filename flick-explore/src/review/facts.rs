//! What a file says as a whole, without its steps.

use flick_spec::Term;
use serde::Serialize;

use crate::record::{Evidence, Graph};
use crate::search::{How, Met};
use crate::trace::{Difference, Seen};

/// What evidence says besides its steps.
#[derive(Debug, Clone, Default, Serialize)]
pub struct Facts {
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub graph: Option<Graph>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_depth: Option<usize>,
    /// The fields that got some values of their type, as `Append.count: 1, 2`.
    pub sampled: Vec<String>,
    /// Why a run without an end does all that is fair.
    pub fair: Vec<Fair>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub seen: Option<Seen>,
    /// Where a program did something else than the machine.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub difference: Option<Difference>,
    /// The line that the check of a file ended at that does not say all.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub why: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Fair {
    pub action: String,
    pub is: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub step: Option<usize>,
}

impl Facts {
    pub fn new(evidence: &Evidence) -> Facts {
        let of = |kind| Facts {
            kind,
            ..Facts::default()
        };
        match evidence {
            Evidence::FiniteGraph { graph } => Facts {
                graph: Some(graph.clone()),
                ..of("finite-graph")
            },
            Evidence::BoundedSearch {
                graph,
                max_depth,
                sampled,
            } => Facts {
                graph: Some(graph.clone()),
                max_depth: *max_depth,
                sampled: (sampled.iter())
                    .map(|one| {
                        let values: Vec<_> = one.values.iter().map(Term::to_string).collect();
                        format!("{}: {}", one.field, values.join(", "))
                    })
                    .collect(),
                ..of("bounded-search")
            },
            Evidence::Counterexample { .. } => of("counterexample"),
            Evidence::Lasso { fairness, .. } => Facts {
                fair: fairness.iter().map(Fair::new).collect(),
                ..of("lasso")
            },
            Evidence::Unsettled { .. } => of("unsettled"),
            Evidence::Vacuous { graph } => Facts {
                graph: Some(graph.clone()),
                ..of("vacuous")
            },
            Evidence::Trace { seen, .. } => Facts {
                seen: Some(seen.clone()),
                ..of("trace")
            },
            Evidence::PartialTrace {
                seen, line, why, ..
            } => Facts {
                seen: Some(seen.clone()),
                line: Some(*line),
                why: Some(why.clone()),
                ..of("partial-trace")
            },
            Evidence::Divergence {
                seen, difference, ..
            } => Facts {
                seen: Some(seen.clone()),
                difference: Some(difference.clone()),
                ..of("divergence")
            },
            Evidence::Inductive { .. } => of("inductive"),
            Evidence::Unproved { why } => Facts {
                why: Some(why.clone()),
                ..of("unproved")
            },
            Evidence::Inconclusive { why } => Facts {
                why: Some(why.clone()),
                ..of("inconclusive")
            },
            Evidence::Unsupported { what } => Facts {
                why: Some(what.clone()),
                ..of("unsupported")
            },
            Evidence::Error { why } => Facts {
                why: Some(why.clone()),
                ..of("error")
            },
        }
    }
}

impl Fair {
    fn new(met: &Met) -> Fair {
        let (is, step) = match met.how {
            How::Taken(step) => ("taken", Some(step)),
            How::NotAfter(step) => ("not-after", Some(step)),
            How::Never => ("never", None),
        };
        Fair {
            action: met.action.clone(),
            is,
            step,
        }
    }
}
