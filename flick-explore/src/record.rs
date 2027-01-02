//! What a check found of each property of a spec, as a file for other tools
//! and for later. A record says which statement it is about and of which
//! machine, what was tried and where that ends.
//!
//! There is no field for success: what a record establishes is its kind of
//! evidence. A reader that did not make the file must still run it again on
//! the machine and the spec, since a file can say anything.

use std::fmt;

use flick_spec::{Channel, Reader, Term};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::claim::{Claim, Form};
use crate::explored::Explored;
use crate::inside::{Fault, Inner};
use crate::search::{Finding, Met, Search, Stop, asked, waits};
use crate::simulate::{HELD, held};
use crate::spec::{Property, Rule, Spec, is_like};
use crate::steps::{Moment, Step, walk, walk_while};
use crate::theorem::Theorem;
use crate::trace::{Difference, Seen};

pub const FORMAT: &str = "flick-evidence";
pub const VERSION: u32 = 1;

const LOST: &str = "the steps of the search do not lead there again";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
pub struct Report {
    /// Always [`FORMAT`].
    pub format: String,
    /// Always [`VERSION`]: a reader of another one refuses the file.
    pub version: u32,
    /// What made the file.
    pub tool: Tool,
    /// The checker outside Flick that was asked, when one was.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub checker: Option<Checker>,
    /// The specs that nothing was checked of.
    pub unread: Vec<Unread>,
    pub records: Vec<Record>,
    /// What provers outside Flick accepted. Nothing here counts as checked.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub theorems: Vec<Theorem>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Unread {
    pub module: String,
    pub spec: String,
    pub why: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Tool {
    pub name: String,
    pub version: String,
}

/// A program that answered for Flick, with all that its answer depends on
/// beside the module it was given.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Checker {
    pub name: String,
    /// As it says itself.
    pub version: String,
    /// The SHA-256 of its file.
    pub digest: String,
    /// What it runs on, as `openjdk version "21.0.5"`.
    pub runtime: String,
    pub options: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Record {
    pub claim: Claim,
    pub evidence: Evidence,
    /// Where the source has the property. It is no part of the claim.
    pub at: Option<At>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    rename_all = "kebab-case",
    rename_all_fields = "kebab-case"
)]
#[serde(deny_unknown_fields)]
pub enum Evidence {
    /// The property holds: every input was given in every state that the
    /// machine can reach.
    FiniteGraph { graph: Graph },
    /// It holds in every state of every run, of any length and with any
    /// values: shown by induction, for which these other conditions hold in
    /// every state as well.
    Inductive { with: Vec<String> },
    /// It holds as far as the search went.
    BoundedSearch {
        graph: Graph,
        /// The states at this many steps got no input.
        max_depth: Option<usize>,
        /// The fields that got some values of their type.
        sampled: Vec<Sample>,
    },
    /// It does not hold after these steps, or of the last one.
    Counterexample {
        steps: Vec<Step>,
        /// The first state, when no step has it.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        start: Option<Moment>,
    },
    /// A run does not come where it has to. After the steps it repeats those
    /// from the step `again` on for ever, or stays where it is.
    Lasso {
        steps: Vec<Step>,
        again: Option<usize>,
        /// Why it does what is fair, for each clause.
        fairness: Vec<Met>,
    },
    /// After these steps the machine cannot decide this input, since its
    /// internal events come to no good end.
    Unsettled {
        steps: Vec<Step>,
        channel: Channel,
        input: Term,
        /// The rules that run for it, one after another. Those past the limit
        /// of the machine show where they would lead.
        inside: Vec<Inner>,
        fault: Fault,
    },
    /// No state that was reached is one that the property starts in, so it
    /// says nothing of this machine.
    Vacuous { graph: Graph },
    /// The machine decides every input of a recorded run as the program did.
    /// It says nothing of another run.
    Trace { adapter: Tool, seen: Seen },
    /// The same up to this line, and the file does not say all.
    PartialTrace {
        adapter: Tool,
        seen: Seen,
        line: usize,
        why: String,
    },
    /// The program did something else than the machine, after these steps.
    Divergence {
        adapter: Tool,
        seen: Seen,
        difference: Difference,
        steps: Vec<Step>,
    },
    /// Nothing is known, for this reason.
    Inconclusive { why: String },
    /// The prover has no proof, for this reason. It is nothing against the
    /// machine: a step that breaks the condition may start where no run comes.
    Unproved { why: String },
    /// Code that no description says decides it.
    Unsupported { what: String },
    /// The spec asks what cannot be done.
    Error { why: String },
}

/// The states and the steps of a search.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Graph {
    /// How many inputs each state got.
    pub inputs: usize,
    pub states: usize,
    pub steps: usize,
    pub depth: usize,
    /// Of all states and steps in their order.
    pub digest: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sample {
    /// As `Append.count`.
    pub field: String,
    pub values: Vec<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct At {
    pub file: String,
    pub line: u32,
    pub column: u32,
}

/// Of the JSON of a value, which is one for each value.
pub fn digest(value: &impl Serialize) -> String {
    let json = serde_json::to_vec(value).expect("a term has a form in JSON");
    format!("{:x}", Sha256::digest(json))
}

impl Evidence {
    /// What `search` found of the property with this number.
    pub fn new(
        model: Explored<'_>,
        reader: &mut Reader<'_>,
        spec: &Spec,
        search: &Search,
        property: usize,
    ) -> Evidence {
        let graph = || Graph {
            inputs: search.reached.inputs.len(),
            states: search.reached.states.len(),
            steps: search.reached.steps.len(),
            depth: search.reached.depth,
            digest: search.reached.digest.clone(),
        };
        match &search.findings[property] {
            Finding::VerifiedFinite => Evidence::FiniteGraph { graph: graph() },
            Finding::CheckedWithinBounds => Evidence::BoundedSearch {
                graph: graph(),
                max_depth: (spec.depth)
                    .filter(|_| search.stop == Stop::Depth)
                    .and_then(|depth| depth.try_into().ok()),
                sampled: (search.given.iter())
                    .filter(|given| !given.complete)
                    .map(|given| Sample {
                        field: given.field.clone(),
                        values: given.values.clone(),
                    })
                    .collect(),
            },
            Finding::Proved(with) => Evidence::Inductive { with: with.clone() },
            Finding::Inconclusive(why) => Evidence::Inconclusive { why: why.clone() },
            Finding::Unproved(why, _) => Evidence::Unproved { why: why.clone() },
            Finding::Unsupported(why) => Evidence::Unsupported {
                what: why.what.clone(),
            },
            Finding::Error(why) => Evidence::Error { why: why.clone() },
            Finding::Vacuous => Evidence::Vacuous { graph: graph() },
            Finding::Counterexample(way) => match walk(model, reader, way) {
                Some(walk) => Evidence::Counterexample {
                    start: (walk.steps.is_empty())
                        .then(|| Moment::of(model, reader, model.initial()))
                        .flatten(),
                    steps: walk.steps,
                },
                None => Evidence::Error { why: LOST.into() },
            },
            Finding::Unsettled(found) => match walk(model, reader, &found.way) {
                Some(walk) => Evidence::Unsettled {
                    steps: walk.steps,
                    channel: found.channel,
                    input: found.input.clone(),
                    inside: found.inside.clone(),
                    fault: found.fault.clone(),
                },
                None => Evidence::Error { why: LOST.into() },
            },
            Finding::Waits(wait) => match walk(model, reader, &wait.way) {
                Some(walk) => Evidence::Lasso {
                    again: (wait.again < walk.steps.len()).then_some(wait.again + 1),
                    steps: walk.steps,
                    fairness: wait.fair.clone(),
                },
                None => Evidence::Error { why: LOST.into() },
            },
        }
    }

    /// What of the evidence contradicts itself.
    fn flaw(&self, form: Form) -> Option<&'static str> {
        match self {
            Evidence::FiniteGraph { graph } | Evidence::Vacuous { graph } => graph.flaw(),
            Evidence::BoundedSearch {
                graph,
                max_depth,
                sampled,
            } => {
                if max_depth.is_none() && sampled.is_empty() {
                    return Some("a bounded search without a bound");
                }
                if max_depth.is_some_and(|most| most != graph.depth) {
                    return Some("a search that ended before its bound, or after it");
                }
                graph.flaw()
            }
            Evidence::Counterexample { steps, .. }
            | Evidence::Lasso { steps, .. }
            | Evidence::Unsettled { steps, .. } => {
                let numbered = (steps.iter().zip(1..)).all(|(step, n)| step.occurrence == n);
                let joined = steps.windows(2).all(|two| two[0].after == two[1].before);
                if !numbered || !joined {
                    return Some("steps that do not follow one another");
                }
                if matches!(self, Evidence::Counterexample { start: Some(_), steps } if !steps.is_empty())
                {
                    return Some("a first state apart from its steps");
                }
                if let Evidence::Lasso { again, .. } = self {
                    let from = again.map(|n| n.checked_sub(1).and_then(|i| steps.get(i)));
                    let closed = from.is_none_or(|from| {
                        from.is_some_and(|from| {
                            Some(&from.before) == steps.last().map(|s| &s.after)
                        })
                    });
                    return (!closed).then_some("steps that do not lead back to what they repeat");
                }
                (form == Form::EveryStep && steps.is_empty())
                    .then_some("a step that breaks the property, but no step")
            }
            _ => None,
        }
    }

    /// The steps that a replay makes again.
    fn steps(&self) -> Option<&[Step]> {
        match self {
            Evidence::Counterexample { steps, .. }
            | Evidence::Lasso { steps, .. }
            | Evidence::Unsettled { steps, .. } => Some(steps),
            _ => None,
        }
    }

    /// Whether the states of its steps take more memory than a view has for a
    /// run. The file may show little of them.
    pub fn is_large(&self, model: Explored<'_>, reader: &mut Reader<'_>) -> bool {
        let steps = self.steps().unwrap_or_default();
        let way: Vec<_> = steps.iter().map(Step::given).collect();
        let mut taken = 0;
        walk_while(model, reader, &way, |_, step, state| {
            taken += held(state, &step.commands);
            taken < HELD
        });
        taken >= HELD
    }

    /// Whether it shows that something does not hold.
    #[must_use]
    pub const fn is_against(&self) -> bool {
        matches!(
            self,
            Evidence::Counterexample { .. }
                | Evidence::Lasso { .. }
                | Evidence::Unsettled { .. }
                | Evidence::Divergence { .. }
        )
    }

    /// Whether a counterexample still leads to where `property` does not
    /// hold, by the same decisions. None for evidence that only another search
    /// can repeat: of another kind, or that nothing leads on from a state.
    pub fn replays(
        &self,
        model: Explored<'_>,
        reader: &mut Reader<'_>,
        spec: &Spec,
        property: &Property,
    ) -> Option<bool> {
        if matches!(self, Evidence::Counterexample { .. }) && matches!(property.rule, Rule::GoesOn)
        {
            return None;
        }
        if let Evidence::Counterexample { start, .. } = self
            && start.is_some()
            && *start != Moment::of(model, reader, model.initial())
        {
            return Some(false);
        }
        let known = self.steps()?;
        let way: Vec<_> = known.iter().map(Step::given).collect();
        // the first other step ends it, so the work grows with the file only
        let same =
            |_: &Reader<'_>, step: &Step, _: &Term| known.get(step.occurrence - 1) == Some(step);
        let Some(walked) = walk_while(model, reader, &way, same) else {
            return Some(false);
        };
        if let Evidence::Unsettled {
            channel,
            input,
            inside,
            fault,
            ..
        } = self
        {
            let followed = model.followed(*channel, walked.states.last()?, input);
            return Some(followed.is_some_and(|followed| {
                followed.is_ok_and(|found| {
                    found.inside == *inside && found.fault.as_ref() == Some(fault)
                })
            }));
        }
        if let Evidence::Lasso {
            again, fairness, ..
        } = self
        {
            let again = again.map_or(way.len(), |n| n - 1);
            let wait = waits(model, reader, spec, property, way, again);
            return Some(wait.is_ok_and(|wait| wait.fair == *fairness));
        }
        let holds = match (&property.rule, way.last()) {
            (Rule::Always(ways), last) => {
                let shown = match last {
                    Some(last) => last.after.clone(),
                    None => model.show(reader, model.initial()).ok()?,
                };
                is_like(reader, ways, &shown)
            }
            (Rule::Each(holds), Some(last)) => reader.holds(holds, asked(property, last)),
            _ => return Some(false),
        };
        Some(holds.as_bool() == Some(false))
    }
}

impl Graph {
    fn flaw(&self) -> Option<&'static str> {
        let reached = self.depth < self.states && self.states <= self.steps.saturating_add(1);
        (!reached).then_some("more states than its steps can reach")
    }
}

impl fmt::Display for Tool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", self.name, self.version)
    }
}

impl Report {
    pub fn new(tool: Tool, records: Vec<Record>) -> Report {
        Report {
            format: FORMAT.to_owned(),
            version: VERSION,
            tool,
            checker: None,
            unread: Vec::new(),
            records,
            theorems: Vec::new(),
        }
    }

    /// Reads a file. An error says why it is no report of this version, or
    /// what in it contradicts itself. That it is true, only a replay shows.
    pub fn read(text: &str) -> Result<Report, String> {
        let file: Value = serde_json::from_str(text).map_err(|e| format!("no JSON: {e}"))?;
        if file.get("format").and_then(Value::as_str) != Some(FORMAT) {
            return Err(format!("no `{FORMAT}` file"));
        }
        let version = file.get("version").cloned().unwrap_or_default();
        if version.as_u64() != Some(VERSION.into()) {
            return Err(format!(
                "version {version}; this tool reads version {VERSION}"
            ));
        }
        // from the text, where a field that is there twice is an error
        let report: Report = serde_json::from_str(text).map_err(|e| e.to_string())?;
        for record in &report.records {
            if let Some(flaw) = record.evidence.flaw(record.claim.property.form) {
                let name = &record.claim.property.name;
                return Err(format!("the record of `{name}` has {flaw}"));
            }
        }
        for theorem in &report.theorems {
            if let Some(flaw) = theorem.flaw() {
                return Err(format!("the theorem `{}` has {flaw}", theorem.name));
            }
        }
        Ok(report)
    }
}
