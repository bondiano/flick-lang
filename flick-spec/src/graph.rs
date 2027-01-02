//! What a machine shows of itself without its code: its states, its rules by
//! their names, and what each input may come to in each phase.

use std::collections::BTreeSet;

use flick_ir::{ConstructorDecl, IrType, TypeRef};
use serde::{Deserialize, Serialize};

use crate::machine::{Channel, Machine, Outcome, Rule};
use crate::outline::{self, Ask, State, Target};
use crate::term::Term;

/// The version of the form of a graph. A reader refuses another one.
pub const GRAPH: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Graph {
    pub version: u32,
    /// The name of the block of the machine.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    /// The phase the machine starts in.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub start: Option<String>,
    /// Each before those inside it, else in the order of the source.
    pub states: Vec<State>,
    pub events: Vec<Named>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub completions: Vec<Named>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub internal: Vec<Named>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub commands: Vec<Named>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reasons: Vec<Named>,
    /// The rules as the block has them.
    pub rules: Vec<outline::Rule>,
    /// What an input comes to with all the rules it runs.
    pub transitions: Vec<Transition>,
}

/// An input, a command or a reason.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Named {
    pub name: String,
    /// The command that a completion is of.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub of: Option<String>,
    /// The types of what it holds.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub holds: Vec<String>,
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

/// The names of a machine, as a reader of its graph sees them.
struct Names<'m> {
    shown: &'m dyn Fn(&str) -> bool,
    states: &'m [State],
    /// The events, the completions and the internal events: a hidden one has
    /// its place among them all, as an id does not say which of them it is.
    inputs: Vec<String>,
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
        let stops = machine.own_reason() != &machine.reason;
        let reasons = machine.constructors(&machine.reason).filter(|_| stops);
        Names {
            shown,
            states: &machine.outline.states,
            inputs: [&machine.event, &machine.completion]
                .into_iter()
                .chain(machine.chart.iter().map(|chart| &chart.internal))
                .flat_map(made)
                .collect(),
            commands: made(&machine.command),
            reasons: made(machine.own_reason()),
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

    /// The name of a state, that of each part of its path by its place among
    /// the states beside it.
    fn state(&self, path: &str) -> String {
        let (around, name) = match path.rsplit_once('.') {
            Some((around, name)) => (Some(around), name),
            None => (None, path),
        };
        let beside = (self.states.iter()).filter(|state| state.parent.as_deref() == around);
        let beside: Vec<String> = beside
            .map(|state| state.name.rsplit('.').next().unwrap_or_default().to_owned())
            .collect();
        let name = self.name(&beside, name);
        around.map_or_else(
            || name.clone(),
            |around| format!("{}.{name}", self.state(around)),
        )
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

    fn asks(&self, asks: &[Ask]) -> Vec<Ask> {
        let one = |ask: &Ask| match ask {
            Ask::Emit(name) => Ask::Emit(self.name(&self.commands, name)),
            Ask::Raise(name) => Ask::Raise(self.name(&self.inputs, name)),
        };
        asks.iter().map(one).collect()
    }

    fn place(&self, state: &State) -> State {
        State {
            name: self.state(&state.name),
            parent: state.parent.as_deref().map(|around| self.state(around)),
            entry: self.asks(&state.entry),
            exit: self.asks(&state.exit),
            ..state.clone()
        }
    }

    fn rule(&self, rule: &outline::Rule) -> outline::Rule {
        let state = self.state(&rule.state);
        let input = self.name(&self.inputs, &rule.input);
        outline::Rule {
            id: format!("{state}+{input}"),
            state,
            input,
            target: match &rule.target {
                Target::Enter(to) => Target::Enter(self.state(to)),
                Target::Reenter(to) => Target::Reenter(self.state(to)),
                same => same.clone(),
            },
            asks: self.asks(&rule.asks),
            ..rule.clone()
        }
    }

    fn transition(&self, rule: &Rule) -> Transition {
        let from = self.state(&rule.phase);
        let input = self.name(&self.inputs, &rule.input);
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
                    let to = self.state(phase);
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
    /// The type of the reasons of its rules. That of its decisions is another
    /// one when an input may also end in a fault.
    pub fn own_reason(&self) -> &TypeRef {
        (self.chart.as_ref()).map_or(&self.reason, |chart| &chart.reason)
    }

    /// The graph. A constructor `shown` answers no for has its place among
    /// those of its type for a name, `_2`, an input that among all inputs, and
    /// does not say what it holds.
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
        let is_last = |state: &State| {
            self.phases.contains(&state.name) && !left.contains(state.name.as_str())
        };
        let all = |ty: &TypeRef, own: &[String]| -> Vec<Named> {
            let tell = |made: &ConstructorDecl| Named {
                name: names.name(own, &made.name),
                of: (self.settles.get(&made.name)).map(|of| names.name(&names.commands, of)),
                holds: (made.fields.iter())
                    .filter(|_| shown(&made.name))
                    .map(written)
                    .collect(),
            };
            self.constructors(ty).map(tell).collect()
        };
        let mut reasons = all(self.own_reason(), &names.reasons);
        reasons.extend(names.faults.iter().map(|fault| Named {
            name: fault.clone(),
            of: None,
            holds: Vec::new(),
        }));
        let internal = self.chart.as_ref().map(|chart| &chart.internal);
        Graph {
            version: GRAPH,
            name: self.outline.name.clone(),
            start: self.initial_phase().map(|phase| names.state(phase)),
            states: (self.outline.states.iter())
                .map(|state| State {
                    terminal: is_last(state),
                    ..names.place(state)
                })
                .collect(),
            events: all(&self.event, &names.inputs),
            completions: all(&self.completion, &names.inputs),
            internal: internal.map_or_else(Vec::new, |ty| all(ty, &names.inputs)),
            commands: all(&self.command, &names.commands),
            reasons,
            rules: self
                .outline
                .rules
                .iter()
                .map(|rule| names.rule(rule))
                .collect(),
            transitions,
        }
    }
}

/// A type as the source has it, without the modules of its names.
fn written(ty: &TypeRef) -> String {
    let all = |types: &[TypeRef]| types.iter().map(written).collect::<Vec<_>>();
    match &**ty {
        IrType::Named { name, args, .. } if args.is_empty() => name.clone(),
        IrType::Named { name, args, .. } => {
            let args = args.iter().map(|ty| match &**ty {
                IrType::Named { args, .. } if !args.is_empty() => format!("({})", written(ty)),
                _ => written(ty),
            });
            format!("{name} {}", args.collect::<Vec<_>>().join(" "))
        }
        IrType::Tuple(items) => format!("({})", all(items).join(", ")),
        IrType::Record { fields, .. } => {
            let fields = fields
                .iter()
                .map(|(label, ty)| format!("{label} : {}", written(ty)));
            format!("{{ {} }}", fields.collect::<Vec<_>>().join("; "))
        }
        other => other.to_string(),
    }
}

fn push_new<T: PartialEq>(all: &mut Vec<T>, one: T) {
    if !all.contains(&one) {
        all.push(one);
    }
}
