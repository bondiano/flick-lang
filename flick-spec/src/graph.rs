//! What a machine shows of itself without its code: where each input leads
//! from each phase, what is asked for on the way and how it may be refused.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::machine::{Channel, Machine, Outcome};
use crate::term::Term;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Graph {
    pub phases: Vec<Phase>,
    pub events: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub completions: Vec<Completion>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub commands: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reasons: Vec<String>,
    pub transitions: Vec<Transition>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Phase {
    pub name: String,
    #[serde(default, skip_serializing_if = "is_false")]
    pub initial: bool,
    /// No input is accepted here.
    #[serde(default, skip_serializing_if = "is_false")]
    pub terminal: bool,
}

/// What may become of a command.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Completion {
    pub name: String,
    /// The command it is of.
    pub of: String,
}

/// What one input may do in one phase. An input that the phase always
/// refuses has none.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Transition {
    /// The phase and the input, `Writing+Append`: the same as long as both
    /// have their names.
    pub id: String,
    pub from: String,
    pub channel: Channel,
    pub input: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub accepted: Vec<Accepted>,
    /// The refusals, those of the machine by their own names.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rejected: Vec<String>,
    /// What of the decision is not known.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsupported: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Accepted {
    pub to: String,
    /// The commands in their order; none where their number is not known.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub commands: Option<Vec<String>>,
}

#[allow(clippy::trivially_copy_pass_by_ref)]
const fn is_false(value: &bool) -> bool {
    !*value
}

impl Machine {
    /// The graph. A constructor `shown` answers no for has its place among
    /// those of its type for a name, `_2`.
    pub fn graph(&self, shown: &dyn Fn(&str) -> bool) -> Graph {
        let name = |all: &[String], name: &str| {
            if shown(name) {
                return name.to_owned();
            }
            let place = all.iter().position(|one| one == name);
            place.map_or_else(|| "_".to_owned(), |i| format!("_{}", i + 1))
        };
        let own = self
            .chart
            .as_ref()
            .map_or(&self.reason, |chart| &chart.reason);
        let [events, completions, commands, reasons] =
            [&self.event, &self.completion, &self.command, own].map(|ty| {
                let made = self.constructors(ty).map(|made| made.name.clone());
                made.collect::<Vec<_>>()
            });
        // the reason of a machine that may not settle holds one of its own or
        // a fault, whose names every reader knows
        let stops = own != &self.reason;
        let held =
            (self.constructors(&self.reason).filter(|_| stops)).flat_map(|made| &made.fields);
        let faults: Vec<String> = (held.flat_map(|ty| self.constructors(ty)))
            .map(|made| made.name.clone())
            .collect();
        let of = |all: &[String], term: &Term| match term {
            Term::Con(con, _) => name(all, &con.name),
            _ => "_".to_owned(),
        };
        let reason = |why: &Term| match why {
            Term::Con(_, held) if stops => match held.first() {
                Some(Term::Con(fault, _)) if faults.contains(&fault.name) => fault.name.clone(),
                Some(why) => of(&reasons, why),
                None => "_".to_owned(),
            },
            why => of(&reasons, why),
        };
        let mut left = BTreeSet::new();
        let mut transitions = Vec::new();
        for rule in &self.rules {
            let inputs = match rule.channel {
                Channel::Completion => &completions,
                _ => &events,
            };
            let from = name(&self.phases, &rule.phase);
            let input = name(inputs, &rule.input);
            let mut found = Transition {
                id: format!("{from}+{input}"),
                from,
                channel: rule.channel,
                input,
                accepted: Vec::new(),
                rejected: Vec::new(),
                unsupported: Vec::new(),
            };
            for case in &rule.cases {
                if let Some(why) = case.unsupported() {
                    push_new(&mut found.unsupported, why.what.clone());
                }
                match &case.outcome {
                    Outcome::Accepted {
                        phase,
                        commands: asked,
                        ..
                    } => {
                        let asked = match asked {
                            Term::List(items) => {
                                Some(items.iter().map(|one| of(&commands, one)).collect())
                            }
                            _ => None,
                        };
                        let to = name(&self.phases, phase);
                        push_new(
                            &mut found.accepted,
                            Accepted {
                                to,
                                commands: asked,
                            },
                        );
                    }
                    Outcome::Rejected(Term::Con(refusal, held)) => {
                        let why = held.first();
                        let why = why.map_or_else(|| refusal.name.clone(), reason);
                        push_new(&mut found.rejected, why);
                    }
                    Outcome::Rejected(_) => push_new(&mut found.rejected, "_".to_owned()),
                    Outcome::Unsupported(_) => {}
                }
            }
            if !found.accepted.is_empty() || !found.unsupported.is_empty() {
                left.insert(rule.phase.as_str());
                transitions.push(found);
            }
        }
        let initial = self.initial_phase();
        let public = |all: &[String]| -> Vec<_> { all.iter().map(|one| name(all, one)).collect() };
        Graph {
            phases: (self.phases.iter())
                .map(|phase| Phase {
                    name: name(&self.phases, phase),
                    initial: initial == Some(phase),
                    terminal: !left.contains(phase.as_str()),
                })
                .collect(),
            events: public(&events),
            completions: (completions.iter())
                .map(|one| Completion {
                    name: name(&completions, one),
                    of: (self.settles.get(one)).map_or_else(String::new, |of| name(&commands, of)),
                })
                .collect(),
            commands: public(&commands),
            reasons: public(&reasons).into_iter().chain(faults).collect(),
            transitions,
        }
    }
}

fn push_new<T: PartialEq>(all: &mut Vec<T>, one: T) {
    if !all.contains(&one) {
        all.push(one);
    }
}
