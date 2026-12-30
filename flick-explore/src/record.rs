//! What a check found of each property of a spec, as a file for other tools
//! and for later. A record says which statement it is about and of which
//! machine, what was tried and where that ends.
//!
//! There is no field for success: what a record establishes is its kind of
//! evidence. A reader that did not make the file must still run it again on
//! the machine and the spec, since a file can say anything.

use flick_spec::{Channel, Decision, Given, Machine, Reader, SEMANTICS, Term};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::inputs::fits;
use crate::scenario::{Answer, Occurrence};
use crate::search::{Finding, Search, Stop, asked};
use crate::spec::{Property, Rule, Spec};
use crate::trace::{Difference, Seen};

pub const FORMAT: &str = "flick-evidence";
pub const VERSION: u32 = 1;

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
    pub property: Statement,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Form {
    /// It holds in every state.
    EveryState,
    /// It holds of every accepted input.
    EveryStep,
    /// The machine decides every input of one recorded run as the program did.
    RecordedRun,
}

/// What the machine is taken to be used like.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Assumption {
    /// Any outcome of any command may come in any state, once or more often.
    AnyCompletionAnyTime,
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

/// One input that the machine took. The same input in the same state is
/// another occurrence each time.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    /// From 1, with none left out.
    pub occurrence: usize,
    pub channel: Channel,
    /// The transition of the graph, as `Writing+Append`.
    pub transition: String,
    pub input: Term,
    pub before: Moment,
    pub after: Moment,
    pub commands: Vec<Term>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Moment {
    /// Of the whole state, also of what the machine does not show.
    pub state: String,
    pub shown: Term,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct At {
    pub file: String,
    pub line: u32,
    pub column: u32,
}

impl Claim {
    /// The claim that `property` holds of `machine`. `of` is its spec, with
    /// the digest of all that the spec says.
    pub fn new(
        machine: Subject,
        of: &Subject,
        property: &Property,
        reader: &mut Reader<'_>,
    ) -> Claim {
        Claim {
            machine,
            property: Statement {
                module: of.module.clone(),
                spec: of.name.clone(),
                name: property.name.clone(),
                form: match property.rule {
                    Rule::Always(_) => Form::EveryState,
                    Rule::Each(_) => Form::EveryStep,
                },
                digest: statement(property, reader).or_else(|| of.digest.clone()),
            },
            semantics: SEMANTICS,
            assumptions: vec![Assumption::AnyCompletionAnyTime],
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
            semantics: SEMANTICS,
            assumptions: vec![Assumption::AdapterTellsAll],
        }
    }

    /// What of `now` is not what this claim is about. Names are how a reader
    /// finds a claim, and no part of what it says.
    pub fn changed(&self, now: &Claim) -> Option<&'static str> {
        let same = |a: &Option<String>, b: &Option<String>| a.is_some() && a == b;
        if self.semantics != now.semantics {
            Some("the meaning of a description")
        } else if !same(&self.machine.digest, &now.machine.digest) {
            Some("the machine")
        } else if !same(&self.property.digest, &now.property.digest)
            || self.property.form != now.property.form
        {
            Some("the property")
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
    let said = match &property.rule {
        Rule::Always(holds) => reader.holds(holds, vec![Term::Given(Given::State)]),
        Rule::Each(holds) => {
            let part = |name: &str| Term::Given(Given::State).field(name);
            let given = ["before", "event", "after", "commands"].map(part);
            reader.holds(holds, given.into())
        }
    };
    said.unknown().is_none().then(|| digest(&said))
}

/// Of the JSON of a value, which is one for each value.
pub fn digest(value: &impl Serialize) -> String {
    let json = serde_json::to_vec(value).expect("a term has a form in JSON");
    format!("{:x}", Sha256::digest(json))
}

impl Evidence {
    /// What `search` found of the property with this number.
    pub fn new(machine: &Machine, spec: &Spec, search: &Search, property: usize) -> Evidence {
        let graph = || Graph {
            inputs: search.inputs,
            states: search.states,
            steps: search.steps,
            depth: search.depth,
            digest: search.graph.clone(),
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
            Finding::Counterexample(way) => match steps(machine, way) {
                Some(steps) => Evidence::Counterexample { steps },
                None => Evidence::Error {
                    why: "the steps of the search do not lead there again".into(),
                },
            },
        }
    }

    /// What of the evidence contradicts itself.
    fn flaw(&self, form: Form) -> Option<&'static str> {
        match self {
            Evidence::FiniteGraph { graph } => graph.flaw(),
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
            Evidence::Counterexample { steps } => {
                let numbered = (steps.iter().zip(1..)).all(|(step, n)| step.occurrence == n);
                let joined = steps.windows(2).all(|two| two[0].after == two[1].before);
                if !numbered || !joined {
                    return Some("steps that do not follow one another");
                }
                (form == Form::EveryStep && steps.is_empty())
                    .then_some("a step that breaks the property, but no step")
            }
            _ => None,
        }
    }

    /// Whether a counterexample still leads to where `property` does not
    /// hold, by the same decisions. None for evidence of another kind.
    pub fn replays(
        &self,
        machine: &Machine,
        reader: &mut Reader<'_>,
        property: &Property,
    ) -> Option<bool> {
        let Evidence::Counterexample { steps: known } = self else {
            return None;
        };
        let way: Vec<_> = known.iter().map(Step::given).collect();
        if steps(machine, &way).is_none_or(|found| found != *known) {
            return Some(false);
        }
        let (holds, given) = match (&property.rule, way.last()) {
            (Rule::Always(holds), Some(last)) => (holds, vec![last.after.clone()]),
            (Rule::Always(holds), None) => (holds, vec![machine.show(&machine.initial).ok()?]),
            (Rule::Each(holds), Some(last)) => (holds, asked(property, last)),
            (Rule::Each(_), None) => return Some(false),
        };
        Some(reader.holds(holds, given).as_bool() == Some(false))
    }
}

impl Graph {
    fn flaw(&self) -> Option<&'static str> {
        let reached = self.depth < self.states && self.states <= self.steps.saturating_add(1);
        (!reached).then_some("more states than its steps can reach")
    }
}

impl Step {
    fn given(&self) -> Occurrence {
        Occurrence {
            channel: self.channel,
            input: self.input.clone(),
            command: None,
            before: self.before.shown.clone(),
            after: self.after.shown.clone(),
            answer: Answer::Accepted(self.commands.clone()),
        }
    }
}

/// The steps that the machine makes of these inputs. None when it refuses
/// one.
pub fn steps(machine: &Machine, way: &[Occurrence]) -> Option<Vec<Step>> {
    let moment = |state: &Term| {
        Some(Moment {
            state: digest(state),
            shown: machine.show(state).ok()?,
        })
    };
    let mut state = machine.initial.clone();
    let mut before = moment(&state)?;
    let mut made = Vec::new();
    for (given, occurrence) in way.iter().zip(1..) {
        let ty = match given.channel {
            Channel::Event => &machine.event,
            Channel::Completion => &machine.completion,
        };
        if !fits(machine, ty, &given.input) {
            return None;
        }
        let rule = machine.rule(given.channel, &before.shown, &given.input)?;
        let transition = format!("{}+{}", rule.phase, rule.input);
        let decided = machine.decide(given.channel, &state, &given.input);
        let Ok(Decision::Accepted {
            state: next,
            commands,
        }) = decided
        else {
            return None;
        };
        let after = moment(&next)?;
        made.push(Step {
            occurrence,
            channel: given.channel,
            transition,
            input: given.input.clone(),
            before,
            after: after.clone(),
            commands,
        });
        (state, before) = (next, after);
    }
    Some(made)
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
