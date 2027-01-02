//! What a record of a check is about: which condition of which machine, taken
//! to be used how.

use flick_spec::{Given, Reader, SEMANTICS, Term};
use serde::{Deserialize, Serialize};

use crate::record::digest;
use crate::spec::{Fair, Property, Rule, Spec, Where};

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

impl Fairness {
    /// The clauses of `spec`, which `of` names.
    pub fn all(of: &Subject, spec: &Spec, reader: &mut Reader<'_>) -> Vec<Fairness> {
        let mut clause = |fair: &Fair| Fairness {
            action: fair.name.clone(),
            strong: fair.strong,
            digest: said(&reader.holds(&fair.takes, vec![Term::Given(Given::State)]))
                .or_else(|| of.digest.clone()),
        };
        spec.fairness.iter().map(&mut clause).collect()
    }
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
    /// The internal events of every input come to an end within the limits.
    Settles,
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
            fairness = Fairness::all(of, spec, reader);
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
        // the system says where it ends, and the machine what its limits are
        Rule::GoesOn | Rule::Settles => Some(digest(&property.rule.form())),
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
            Rule::Settles => Form::Settles,
        }
    }
}
