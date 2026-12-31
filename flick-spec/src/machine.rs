//! The description of a machine: its values and the rule for each pair of a
//! phase and an input.
//!
//! A value of the marked type is a constructor over a record of
//!
//! - `model`, a constructor over a record of `initial`, `asked`, `step` and
//!   `observe`
//! - `complete`, the decision on what became of a command
//! - `settles`, the name of the command a completion is of
//! - `publish`, whether another package may read the bodies
//!
//! and the arguments of the type are the types of the state, the event, the
//! completion, the command, the reason and what `observe` gives, in this
//! order. `observe` gives a record whose `phase` is a part of the state. A
//! phase that holds others is a constructor over the type of these.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{ConstructorDecl, IrType, ItemKind, Lit, Span, TypeDecl, TypeRef};
use serde::{Deserialize, Serialize};

use crate::chart::Chart;
use crate::layout::{Layout, kept};
use crate::outline::{Outline, State};
use crate::read::Reader;
use crate::term::{Con, Given, Place, Term, Unsupported};
use crate::text::phase_of;

/// How an input reaches the machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Channel {
    /// What any caller may ask.
    Event,
    /// What became of a command: only what ran it may say so.
    Completion,
    /// What the machine tells itself while it decides one of the others.
    Internal,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Machine {
    pub state: TypeRef,
    pub event: TypeRef,
    pub completion: TypeRef,
    pub command: TypeRef,
    pub reason: TypeRef,
    pub view: TypeRef,
    /// The declarations of these types and of those they hold, each with the
    /// module that declares it.
    pub types: Vec<(String, TypeDecl)>,
    pub initial: Term,
    /// The commands that the machine asks for when it starts.
    #[serde(default = "none", skip_serializing_if = "is_none")]
    pub asked: Term,
    /// What the machine shows of the state it is given.
    pub observe: Term,
    /// The phases in the order of their declaration. One inside another is
    /// `Open.Dirty`, and the one around it is none.
    pub phases: Vec<String>,
    /// The states and the rules by their names, which the graph tells.
    pub outline: Outline,
    /// The command each completion is of.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub settles: BTreeMap<String, String>,
    pub rules: Vec<Rule>,
    /// The single rules inside the decisions, where one may run several.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub chart: Option<Chart>,
    /// Whether another package may read the terms.
    pub publish: bool,
}

/// No commands and no events.
pub const fn none() -> Term {
    Term::List(Vec::new())
}

pub fn is_none(term: &Term) -> bool {
    matches!(term, Term::List(items) if items.is_empty())
}

/// What the machine decides on one input in one phase.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Rule {
    pub phase: String,
    pub channel: Channel,
    pub input: String,
    /// The conditions of two cases never hold together, and those of one
    /// always do.
    pub cases: Vec<Case>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub struct Case {
    /// All of them hold.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub when: Vec<Term>,
    pub outcome: Outcome,
    /// What a single rule tells the machine itself.
    #[serde(default = "none", skip_serializing_if = "is_none")]
    pub raised: Term,
    /// Where the source gives the outcome.
    #[serde(skip)]
    pub at: Place,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Outcome {
    Accepted {
        phase: String,
        state: Term,
        commands: Term,
    },
    Rejected(Term),
    Unsupported(Unsupported),
}

/// Reads the machine that `name` of `module` is. `chart` is the module and the
/// name of the value that holds its single rules, which one that is no block
/// has not. An error says what of the machine as a whole has no description.
pub fn machine(
    reader: &mut Reader<'_>,
    (module, name): (&str, &str),
    chart: Option<(&str, &str)>,
) -> Result<Machine, Unsupported> {
    let (ty, at) = declared(reader, module, name)
        .ok_or_else(|| missing("a machine whose type the program does not say", None))?;
    let [state, event, completion, command, reason, view] = &ty[..] else {
        return Err(missing("a machine of other types than six", Some(at)));
    };
    reader.refresh();
    let parts = reader.global(module, name, at).part_of_one();
    let [initial, step, observe, asked] = parts.clone().field("model").model();
    let complete = parts.clone().field("complete");
    let observe = reader.apply(observe, Term::Given(Given::State), at);
    let phase = match observe.clone().field("phase") {
        Term::Part(state, made, index) if *state == Term::Given(Given::State) => (made, index),
        other => {
            return Err(other.unknown().cloned().unwrap_or_else(|| {
                missing(
                    "an `observe` whose `phase` is no part of the state",
                    Some(at),
                )
            }));
        }
    };
    let mut outline = Outline::default();
    let single = match chart {
        Some((module, name)) => {
            let (types, at) = declared(reader, module, name)
                .ok_or_else(|| missing("rules of a type that is not known", Some(at)))?;
            let chart = reader.global(module, name, at);
            let parts = chart.part_of_one().part_of_one();
            let named = |ty: &TypeRef, input: &str| {
                let mut all = constructors(reader, ty).into_iter();
                all.any(|(con, _)| con.name == input)
            };
            let channel = |input: &str| match input {
                input if named(event, input) => Channel::Event,
                input if named(completion, input) => Channel::Completion,
                _ => Channel::Internal,
            };
            outline = Outline::new(&parts, channel, at)?;
            Some((types, parts, at))
        }
        None => None,
    };
    let layout = Layout::new(reader, &outline, state, phase)
        .ok_or_else(|| missing("a state without phases of its own", Some(at)))?;
    if single.is_none() {
        outline.states = layout
            .names()
            .iter()
            .map(|name| State::flat(name))
            .collect();
    }

    let settled = parts.clone().field("settles");
    let mut settles = BTreeMap::new();
    for made in constructors(reader, completion) {
        let given = parts_of(&Term::Given(Given::Input), &made);
        let value = Term::Con(made.0.clone(), given);
        if let Term::Lit(Lit::String(of)) = reader.apply(settled.clone(), value, at) {
            settles.insert(made.0.name, of);
        }
    }

    for input in [event, completion] {
        if constructors(reader, input).is_empty() && !is_never(input) {
            let what = "a type of events or completions without constructors of its own";
            return Err(missing(what, Some(at)));
        }
    }

    let rules = layout.rules(
        reader,
        &[
            (Channel::Event, &step, event),
            (Channel::Completion, &complete, completion),
        ],
        at,
    );
    let single = single.filter(|(types, ..)| types.get(3).is_some_and(|ty| !is_never(ty)));
    let chart = single.map(|(types, parts, at)| Chart::new(reader, &layout, &types, parts, at));
    let chart = chart.transpose()?;
    let mut types = vec![state, event, completion, command, reason, view];
    types.extend(chart.iter().map(|chart| &chart.internal));
    Ok(Machine {
        state: state.clone(),
        event: event.clone(),
        completion: completion.clone(),
        command: command.clone(),
        reason: reason.clone(),
        view: view.clone(),
        types: reached(reader, &types),
        initial: kept(initial, Place(Some(at))),
        asked: kept(asked, Place(Some(at))),
        observe: kept(observe, Place(Some(at))),
        phases: layout.names().to_vec(),
        outline,
        settles,
        rules,
        chart,
        publish: parts.field("publish") == Term::Lit(Lit::Bool(true)),
    })
}

impl Machine {
    /// The phase the machine starts in.
    pub fn initial_phase(&self) -> Option<&str> {
        let shown = self.observe.clone().given(Given::State, &self.initial);
        let name = phase_of(&self.phases, &shown.field("phase"));
        let phase = self.phases.iter().find(|phase| **phase == name);
        phase.map(String::as_str)
    }

    /// The constructors of one of the types the machine reaches.
    pub fn constructors(&self, ty: &TypeRef) -> impl Iterator<Item = &ConstructorDecl> {
        let named = match &**ty {
            IrType::Named { module, name, .. } => Some((module, name)),
            _ => None,
        };
        let declared =
            (self.types.iter()).find(|(module, decl)| Some((module, &decl.name)) == named);
        declared
            .into_iter()
            .flat_map(|(_, decl)| &decl.constructors)
    }

    /// The rules that have all code of the machine: the single ones where one
    /// decision may run several, which need not be one term.
    pub fn written(&self) -> &[Rule] {
        self.chart
            .as_ref()
            .map_or(&self.rules, |chart| &chart.rules)
    }

    /// The first code of the machine that no term says.
    pub fn unsupported(&self) -> Option<&Unsupported> {
        (self.initial.unknown())
            .or_else(|| self.asked.unknown())
            .or_else(|| self.observe.unknown())
            .or_else(|| {
                let mut rules = self.written().iter();
                rules.find_map(|rule| rule.cases.iter().find_map(Case::unsupported))
            })
    }
}

impl Case {
    /// The first code of the case that no term says.
    pub fn unsupported(&self) -> Option<&Unsupported> {
        let when = self.when.iter().find_map(Term::unknown);
        when.or_else(|| match &self.outcome {
            Outcome::Accepted {
                state, commands, ..
            } => state.unknown().or_else(|| commands.unknown()),
            Outcome::Rejected(reason) => reason.unknown(),
            Outcome::Unsupported(why) => Some(why),
        })
        .or_else(|| self.raised.unknown())
    }
}

fn is_never(ty: &TypeRef) -> bool {
    matches!(&**ty, IrType::Named { name, .. } if name == "Never")
}

pub fn missing(what: &str, at: Option<Span>) -> Unsupported {
    Unsupported {
        what: what.into(),
        at: Place(at),
    }
}

impl Term {
    /// The one field of a value whose constructor holds a record.
    #[must_use]
    pub fn part_of_one(self) -> Term {
        match self {
            Term::Con(_, mut fields) if fields.len() == 1 => fields.remove(0),
            other => other,
        }
    }

    /// The `initial`, `step` and `observe` of a `Model`, and what it asks for
    /// when it starts.
    #[must_use]
    pub fn model(self) -> [Term; 4] {
        let asks = !matches!(&self, Term::Con(con, _) if con.name == "Model");
        let parts = self.part_of_one();
        let [initial, step, observe, asked] =
            ["initial", "step", "observe", "asked"].map(|label| parts.clone().field(label));
        [initial, step, observe, if asks { asked } else { none() }]
    }
}

/// Whether two values, each by its module and its name, are marked with one
/// `model`: the same code over the same values.
pub fn same_model(reader: &mut Reader<'_>, left: (&str, &str), right: (&str, &str)) -> bool {
    let [left, right] = [left, right].map(|(module, name)| {
        let (_, at) = declared(reader, module, name)?;
        reader.refresh();
        Some((reader.global(module, name, at).part_of_one()).field("model"))
    });
    (left.zip(right)).is_some_and(|(left, right)| reader.is_same(&left, &right))
}

/// The arguments of the type of a value, and where it is defined.
pub fn declared(reader: &Reader<'_>, module: &str, name: &str) -> Option<(Vec<TypeRef>, Span)> {
    (reader.module(module)?.items.iter()).find_map(|item| match &item.kind {
        ItemKind::Value {
            name: n,
            ty: Some(ty),
            ..
        } if n == name => match &**ty {
            IrType::Named { args, .. } => Some((args.clone(), item.span)),
            _ => None,
        },
        _ => None,
    })
}

/// The constructors of a type, each with the number of its fields.
pub fn constructors(reader: &Reader<'_>, ty: &TypeRef) -> Vec<(Con, usize)> {
    let IrType::Named { module, name, .. } = &**ty else {
        return Vec::new();
    };
    let declared = reader.declaration(module, name);
    (declared.into_iter().flat_map(|decl| &decl.constructors))
        .map(|made| {
            let con = Con {
                module: module.clone(),
                ty: name.clone(),
                name: made.name.clone(),
                at: Place::default(),
            };
            (con, made.fields.len())
        })
        .collect()
}

pub fn parts_of(value: &Term, (con, fields): &(Con, usize)) -> Vec<Term> {
    (0..*fields).map(|i| value.clone().part(con, i)).collect()
}

/// The declarations of `types` and of the types their values hold.
pub fn reached(reader: &Reader<'_>, types: &[&TypeRef]) -> Vec<(String, TypeDecl)> {
    let mut seen = BTreeSet::new();
    let mut found = Vec::new();
    let mut waiting: Vec<TypeRef> = types.iter().rev().map(|&ty| ty.clone()).collect();
    while let Some(ty) = waiting.pop() {
        match &*ty {
            IrType::Named { module, name, args } => {
                waiting.extend(args.iter().rev().cloned());
                if let Some(decl) = reader.declaration(module, name)
                    && seen.insert((module.clone(), name.clone()))
                {
                    let fields = decl.constructors.iter().flat_map(|c| &c.fields);
                    waiting.extend(fields.chain(&decl.alias).cloned());
                    found.push((module.clone(), decl.clone()));
                }
            }
            IrType::Tuple(items) => waiting.extend(items.iter().cloned()),
            IrType::Record { fields, .. } => {
                waiting.extend(fields.iter().map(|(_, ty)| ty.clone()));
            }
            _ => {}
        }
    }
    found
}
