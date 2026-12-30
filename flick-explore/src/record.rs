//! What a check found of each property of a spec, as a file for other tools
//! and for later. A record says which statement it is about and of which
//! machine, what was tried and where that ends.
//!
//! There is no field for success: what a record establishes is its kind of
//! evidence. A reader that did not make the file must still run it again on
//! the machine and the spec, since a file can say anything.

use flick_spec::{Given, Reader, SEMANTICS, Term};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::explored::Explored;
use crate::search::{Finding, Met, Search, Stop, asked, waits};
use crate::spec::{Property, Rule, Spec, Where, is_like};
use crate::steps::{Step, walk};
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
    /// The specs that nothing was checked of.
    pub unread: Vec<Unread>,
    pub records: Vec<Record>,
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Record {
    pub claim: Claim,
    pub evidence: Evidence,
    /// Where the source has the property. It is no part of the claim.
    pub at: Option<At>,
}

/// What the evidence is about.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    pub machine: Subject,
    /// What the machine is checked in as a part, when it is not checked alone.
    pub system: Option<Subject>,
    pub property: Statement,
    /// What no run is taken to put off for ever, where the property is of runs.
    pub fairness: Vec<Fairness>,
    /// The version of what a description of a machine means.
    pub semantics: u32,
    pub assumptions: Vec<Assumption>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Subject {
    pub module: String,
    pub name: String,
    /// Of what it does. None when it calls code that has no address, and then
    /// the claim is about no other build.
    pub digest: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Statement {
    pub module: String,
    pub spec: String,
    pub name: String,
    pub form: Form,
    /// Of what the condition says of the values it gets.
    pub digest: Option<String>,
}

/// A `fairness` clause.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fairness {
    pub action: String,
    pub strong: bool,
    /// Of what it says of an input.
    pub digest: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Form {
    /// It holds in every state.
    EveryState,
    /// It holds of every accepted input.
    EveryStep,
    /// Every run comes to such a state.
    Eventually,
    /// After such a state every run comes to another such one.
    LeadsTo,
    /// Some action leads on from every state where something has to happen.
    NoDeadlock,
    /// The machine decides every input of one recorded run as the program did.
    RecordedRun,
}

/// What the machine is taken to be used like.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Assumption {
    /// Any outcome of any command may come in any state, once or more often.
    AnyCompletionAnyTime,
    /// The actions of the system are all that its parts and what is around
    /// them can do.
    ActionsTellAll,
    /// The adapter wrote what the program did, in that order, and marked what
    /// it left out.
    AdapterTellsAll,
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
    /// It holds as far as the search went.
    BoundedSearch {
        graph: Graph,
        /// The states at this many steps got no input.
        max_depth: Option<usize>,
        /// The fields that got some values of their type.
        sampled: Vec<Sample>,
    },
    /// It does not hold after these steps, or of the last one.
    Counterexample { steps: Vec<Step> },
    /// A run does not come where it has to. After the steps it repeats those
    /// from the step `again` on for ever, or stays where it is.
    Lasso {
        steps: Vec<Step>,
        again: Option<usize>,
        /// Why it does what is fair, for each clause.
        fairness: Vec<Met>,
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

impl Claim {
    /// The claim that `property` holds of a machine, which may be a part of a
    /// system. `of` is the name of its spec, with the digest of all that the
    /// spec says.
    pub fn new(
        (machine, system): (Subject, Option<Subject>),
        (of, spec): (&Subject, &Spec),
        property: &Property,
        reader: &mut Reader<'_>,
    ) -> Claim {
        let assumed = match system {
            None => Assumption::AnyCompletionAnyTime,
            Some(_) => Assumption::ActionsTellAll,
        };
        let mut fairness = Vec::new();
        if matches!(property.rule, Rule::Eventually(_) | Rule::LeadsTo(..)) {
            fairness.extend(spec.fairness.iter().map(|fair| {
                Fairness {
                    action: fair.name.clone(),
                    strong: fair.strong,
                    digest: said(&reader.holds(&fair.takes, vec![Term::Given(Given::State)]))
                        .or_else(|| of.digest.clone()),
                }
            }));
        }
        Claim {
            machine,
            system,
            fairness,
            property: Statement {
                module: of.module.clone(),
                spec: of.name.clone(),
                name: property.name.clone(),
                form: property.rule.form(),
                digest: statement(property, reader).or_else(|| of.digest.clone()),
            },
            semantics: SEMANTICS,
            assumptions: vec![assumed],
        }
    }

    /// The claim that the run of the trace `file` is one of the machine.
    /// `digest` is of the text of the file.
    pub fn of_trace(machine: Subject, file: &str, digest: String) -> Claim {
        Claim {
            property: Statement {
                module: machine.module.clone(),
                spec: machine.name.clone(),
                name: file.to_owned(),
                form: Form::RecordedRun,
                digest: Some(digest),
            },
            machine,
            system: None,
            fairness: Vec::new(),
            semantics: SEMANTICS,
            assumptions: vec![Assumption::AdapterTellsAll],
        }
    }

    /// What of `now` is not what this claim is about. Names are how a reader
    /// finds a claim, and no part of what it says.
    pub fn changed(&self, now: &Claim) -> Option<&'static str> {
        let same = |a: &Option<String>, b: &Option<String>| a.is_some() && a == b;
        let system = match (&self.system, &now.system) {
            (Some(then), Some(now)) => same(&then.digest, &now.digest),
            (then, now) => then.is_none() && now.is_none(),
        };
        if self.semantics != now.semantics {
            Some("the meaning of a description")
        } else if !same(&self.machine.digest, &now.machine.digest) {
            Some("the machine")
        } else if !system {
            Some("the system")
        } else if !same(&self.property.digest, &now.property.digest)
            || self.property.form != now.property.form
        {
            Some("the property")
        } else if self.fairness.len() != now.fairness.len()
            || !(self.fairness.iter().zip(&now.fairness))
                .all(|(then, now)| then.strong == now.strong && same(&then.digest, &now.digest))
        {
            Some("the fairness")
        } else if self.assumptions != now.assumptions {
            Some("the assumptions")
        } else {
            None
        }
    }
}

/// The digest of what a condition says of the state, or of a step, that it is
/// given. Names of locals and helpers are no part of it, and what a helper
/// computes is. None where no term says it, as of the parts of a list that is
/// not known.
fn statement(property: &Property, reader: &mut Reader<'_>) -> Option<String> {
    let mut like = |ways: &[Where]| -> Option<Vec<String>> {
        let given = || vec![Term::Given(Given::State)];
        let ways = ways.iter().map(|way| match way {
            Where::Phase(phase) => Some(digest(&("phase", phase))),
            Where::Such(holds) => said(&reader.holds(holds, given())),
        });
        ways.collect()
    };
    match &property.rule {
        Rule::Always(ways) | Rule::Eventually(ways) => Some(digest(&like(ways)?)),
        Rule::LeadsTo(from, to) => Some(digest(&(like(from)?, like(to)?))),
        Rule::Each(holds) => {
            let part = |name: &str| Term::Given(Given::State).field(name);
            let given = ["before", "event", "after", "commands"].map(part);
            said(&reader.holds(holds, given.into()))
        }
        // the system says where it ends
        Rule::GoesOn => Some(digest(&property.rule.form())),
    }
}

fn said(term: &Term) -> Option<String> {
    term.unknown().is_none().then(|| digest(term))
}

impl Rule {
    /// What it says of a machine.
    pub const fn form(&self) -> Form {
        match self {
            Rule::Always(_) => Form::EveryState,
            Rule::Each(_) => Form::EveryStep,
            Rule::Eventually(_) => Form::Eventually,
            Rule::LeadsTo(..) => Form::LeadsTo,
            Rule::GoesOn => Form::NoDeadlock,
        }
    }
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
            Finding::Inconclusive(why) => Evidence::Inconclusive { why: why.clone() },
            Finding::Unsupported(why) => Evidence::Unsupported {
                what: why.what.clone(),
            },
            Finding::Error(why) => Evidence::Error { why: why.clone() },
            Finding::Vacuous => Evidence::Vacuous { graph: graph() },
            Finding::Counterexample(way) => match walk(model, reader, way) {
                Some(walk) => Evidence::Counterexample { steps: walk.steps },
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
            Evidence::Counterexample { steps } | Evidence::Lasso { steps, .. } => {
                let numbered = (steps.iter().zip(1..)).all(|(step, n)| step.occurrence == n);
                let joined = steps.windows(2).all(|two| two[0].after == two[1].before);
                if !numbered || !joined {
                    return Some("steps that do not follow one another");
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
        let known = match self {
            Evidence::Counterexample { .. } if matches!(property.rule, Rule::GoesOn) => {
                return None;
            }
            Evidence::Counterexample { steps } | Evidence::Lasso { steps, .. } => steps,
            _ => return None,
        };
        let way: Vec<_> = known.iter().map(Step::given).collect();
        if walk(model, reader, &way).is_none_or(|found| found.steps != *known) {
            return Some(false);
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

impl Report {
    pub fn new(tool: Tool, records: Vec<Record>) -> Report {
        Report {
            format: FORMAT.to_owned(),
            version: VERSION,
            tool,
            unread: Vec::new(),
            records,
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
        Ok(report)
    }
}
