//! What a machine shows of itself without its code: where each input leads
//! from each phase, what is asked for on the way and how it may be refused.

use std::collections::BTreeSet;

use flick_ir::TypeRef;
use serde::{Deserialize, Serialize};

use crate::machine::{Channel, Machine, Outcome, Rule};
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

/// The names of a machine, as a reader of its graph sees them.
struct Names<'m> {
    shown: &'m dyn Fn(&str) -> bool,
    phases: &'m [String],
    events: Vec<String>,
    completions: Vec<String>,
    commands: Vec<String>,
    reasons: Vec<String>,
    /// Whether a reason of the machine holds one of its own, or a fault.
    stops: bool,
    /// The faults of such a machine, whose names every reader knows.
    faults: Vec<String>,
}

impl<'m> Names<'m> {
    fn new(machine: &'m Machine, shown: &'m dyn Fn(&str) -> bool) -> Self {
        let made = |ty: &TypeRef| {
            let made = machine.constructors(ty).map(|made| made.name.clone());
            made.collect::<Vec<_>>()
        };
        let own = (machine.chart.as_ref()).map_or(&machine.reason, |chart| &chart.reason);
        let stops = own != &machine.reason;
        let reasons = machine.constructors(&machine.reason).filter(|_| stops);
        Names {
            shown,
            phases: &machine.phases,
            events: made(&machine.event),
            completions: made(&machine.completion),
            commands: made(&machine.command),
            reasons: made(own),
            stops,
            faults: reasons.flat_map(|one| &one.fields).flat_map(made).collect(),
        }
    }

    fn name(&self, all: &[String], name: &str) -> String {
        if (self.shown)(name) {
            return name.to_owned();
        }
        let place = all.iter().position(|one| one == name);
        place.map_or_else(|| "_".to_owned(), |i| format!("_{}", i + 1))
    }

    fn all(&self, all: &[String]) -> Vec<String> {
        all.iter().map(|one| self.name(all, one)).collect()
    }

    fn of(&self, all: &[String], term: &Term) -> String {
        match term {
            Term::Con(con, _) => self.name(all, &con.name),
            _ => "_".to_owned(),
        }
    }

    fn reason(&self, why: &Term) -> String {
        match why {
            Term::Con(_, held) if self.stops => match held.first() {
                Some(Term::Con(fault, _)) if self.faults.contains(&fault.name) => {
                    fault.name.clone()
                }
                Some(why) => self.of(&self.reasons, why),
                None => "_".to_owned(),
            },
            why => self.of(&self.reasons, why),
        }
    }

    fn transition(&self, rule: &Rule) -> Transition {
        let inputs = match rule.channel {
            Channel::Completion => &self.completions,
            _ => &self.events,
        };
        let from = self.name(self.phases, &rule.phase);
        let input = self.name(inputs, &rule.input);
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
                    phase, commands, ..
                } => {
                    let commands = match commands {
                        Term::List(items) => {
                            let of = |one| self.of(&self.commands, one);
                            Some(items.iter().map(of).collect())
                        }
                        _ => None,
                    };
                    let to = self.name(self.phases, phase);
                    push_new(&mut found.accepted, Accepted { to, commands });
                }
                Outcome::Rejected(Term::Con(refusal, held)) => {
                    let why = held.first();
                    let why = why.map_or_else(|| refusal.name.clone(), |why| self.reason(why));
                    push_new(&mut found.rejected, why);
                }
                Outcome::Rejected(_) => push_new(&mut found.rejected, "_".to_owned()),
                Outcome::Unsupported(_) => {}
            }
        }
        found
    }
}

impl Machine {
    /// The graph. A constructor `shown` answers no for has its place among
    /// those of its type for a name, `_2`.
    pub fn graph(&self, shown: &dyn Fn(&str) -> bool) -> Graph {
        let names = Names::new(self, shown);
        let mut left = BTreeSet::new();
        let mut transitions = Vec::new();
        for rule in &self.rules {
            let found = names.transition(rule);
            if !found.accepted.is_empty() || !found.unsupported.is_empty() {
                left.insert(rule.phase.as_str());
                transitions.push(found);
            }
        }
        let initial = self.initial_phase();
        let of = |one: &String| {
            let command = self.settles.get(one);
            command.map_or_else(String::new, |of| names.name(&names.commands, of))
        };
        Graph {
            phases: (self.phases.iter())
                .map(|phase| Phase {
                    name: names.name(&self.phases, phase),
                    initial: initial == Some(phase),
                    terminal: !left.contains(phase.as_str()),
                })
                .collect(),
            events: names.all(&names.events),
            completions: (names.completions.iter())
                .map(|one| Completion {
                    name: names.name(&names.completions, one),
                    of: of(one),
                })
                .collect(),
            commands: names.all(&names.commands),
            reasons: [names.all(&names.reasons), names.faults.clone()].concat(),
            transitions,
        }
    }
}

fn push_new<T: PartialEq>(all: &mut Vec<T>, one: T) {
    if !all.contains(&one) {
        all.push(one);
    }
}
