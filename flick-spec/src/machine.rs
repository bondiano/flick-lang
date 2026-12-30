//! The description of a machine: its values and the rule for each pair of a
//! phase and an input.
//!
//! A value of the marked type is a constructor over a record of
//!
//! - `model`, a constructor over a record of `initial`, `step` and `observe`
//! - `complete`, the decision on what became of a command
//! - `settles`, the name of the command a completion is of
//! - `publish`, whether another package may read the bodies
//!
//! and the arguments of the type are the types of the state, the event, the
//! completion, the command, the reason and what `observe` gives, in this
//! order. `observe` gives a record whose `phase` is a part of the state.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{ConstructorDecl, IrType, ItemKind, Lit, Span, TypeDecl, TypeRef};
use serde::{Deserialize, Serialize};

use crate::read::Reader;
use crate::term::{Con, Given, Place, Term, Unsupported};

/// How an input reaches the machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Channel {
    /// What any caller may ask.
    Event,
    /// What became of a command: only what ran it may say so.
    Completion,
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
    /// What the machine shows of the state it is given.
    pub observe: Term,
    /// The phases in the order of their declaration.
    pub phases: Vec<String>,
    /// The command each completion is of.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub settles: BTreeMap<String, String>,
    pub rules: Vec<Rule>,
    /// Whether another package may read the terms.
    pub publish: bool,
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

/// Reads the machine that `name` of `module` is. An error says what of the
/// machine as a whole has no description.
pub fn machine(reader: &mut Reader<'_>, module: &str, name: &str) -> Result<Machine, Unsupported> {
    let (ty, at) = declared(reader, module, name)
        .ok_or_else(|| missing("a machine whose type the program does not say", None))?;
    let [state, event, completion, command, reason, view] = &ty[..] else {
        return Err(missing("a machine of other types than six", Some(at)));
    };
    reader.refresh();
    let parts = reader.global(module, name, at).part_of_one();
    let model = parts.clone().field("model").part_of_one();
    let [initial, step, observe] =
        ["initial", "step", "observe"].map(|label| model.clone().field(label));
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
    let layout = Layout::new(reader, state, phase)
        .ok_or_else(|| missing("a state without phases of its own", Some(at)))?;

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
        let none = matches!(&**input, IrType::Named { name, .. } if name == "Never");
        if constructors(reader, input).is_empty() && !none {
            let what = "a type of events or completions without constructors of its own";
            return Err(missing(what, Some(at)));
        }
    }

    let mut rules = Vec::new();
    for phase in &layout.phases {
        let from = layout.state(phase);
        for (channel, decide, input) in [
            (Channel::Event, &step, event),
            (Channel::Completion, &complete, completion),
        ] {
            for made in constructors(reader, input) {
                let given = parts_of(&Term::Given(Given::Input), &made);
                let input = Term::Con(made.0.clone(), given);
                let decision = reader.decide(decide.clone(), from.clone(), input, at);
                let mut cases = Vec::new();
                layout.cases(decision, Vec::new(), &mut cases);
                rules.push(Rule {
                    phase: phase.0.name.clone(),
                    channel,
                    input: made.0.name,
                    cases,
                });
            }
        }
    }
    let types = [state, event, completion, command, reason, view];
    Ok(Machine {
        state: state.clone(),
        event: event.clone(),
        completion: completion.clone(),
        command: command.clone(),
        reason: reason.clone(),
        view: view.clone(),
        types: reached(reader, &types),
        initial: kept(initial, Place(Some(at))),
        observe: kept(observe, Place(Some(at))),
        phases: layout
            .phases
            .iter()
            .map(|(con, _)| con.name.clone())
            .collect(),
        settles,
        rules,
        publish: parts.field("publish") == Term::Lit(Lit::Bool(true)),
    })
}

impl Machine {
    /// The phase the machine starts in.
    pub fn initial_phase(&self) -> Option<&str> {
        let shown = self.observe.clone().given(Given::State, &self.initial);
        let Term::Con(con, _) = shown.field("phase") else {
            return None;
        };
        (self.phases.iter())
            .find(|phase| **phase == con.name)
            .map(String::as_str)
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

    /// The first code of the machine that no term says.
    pub fn unsupported(&self) -> Option<&Unsupported> {
        (self.initial.unknown())
            .or_else(|| self.observe.unknown())
            .or_else(|| {
                (self.rules.iter()).find_map(|rule| rule.cases.iter().find_map(Case::unsupported))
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
    }
}

fn missing(what: &str, at: Option<Span>) -> Unsupported {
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
fn constructors(reader: &Reader<'_>, ty: &TypeRef) -> Vec<(Con, usize)> {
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

fn parts_of(value: &Term, (con, fields): &(Con, usize)) -> Vec<Term> {
    (0..*fields).map(|i| value.clone().part(con, i)).collect()
}

/// Where a state holds its phase.
struct Layout {
    made: (Con, usize),
    index: usize,
    phases: Vec<(Con, usize)>,
}

impl Layout {
    fn new(reader: &Reader<'_>, state: &TypeRef, (made, index): (Con, usize)) -> Option<Self> {
        let IrType::Named { module, name, .. } = &**state else {
            return None;
        };
        let [of] = &reader.declaration(module, name)?.constructors[..] else {
            return None;
        };
        let phases = constructors(reader, of.fields.get(index)?);
        (!phases.is_empty()).then_some(Self {
            made: (made, of.fields.len()),
            index,
            phases,
        })
    }

    /// The given state, when its phase is this one.
    fn state(&self, phase: &(Con, usize)) -> Term {
        let mut fields = parts_of(&Term::Given(Given::State), &self.made);
        let held = parts_of(&fields[self.index], phase);
        fields[self.index] = Term::Con(phase.0.clone(), held);
        Term::Con(self.made.0.clone(), fields)
    }

    /// The cases of a decision, one for each way its conditions go.
    fn cases(&self, decision: Term, when: Vec<Term>, out: &mut Vec<Case>) {
        let under = |condition: Term| {
            let mut when = when.clone();
            when.push(condition);
            when
        };
        let (outcome, at) = match decision {
            Term::If(test, yes, no) => {
                self.cases(*yes, under((*test).clone()), out);
                return self.cases(*no, under(test.negated()), out);
            }
            Term::Con(con, fields) => match (con.name.as_str(), &fields[..]) {
                ("Accepted", [state, commands]) => {
                    match state.clone().part(&self.made.0, self.index) {
                        Term::If(test, ..) => {
                            for holds in [true, false] {
                                let state = state.clone().branch(&test, holds);
                                let commands = match test.unknown() {
                                    Some(_) => commands.clone(),
                                    None => commands.clone().assume(&test, holds),
                                };
                                let way = Term::Con(con.clone(), vec![state, commands]);
                                let test = (*test).clone();
                                let test = if holds { test } else { test.negated() };
                                self.cases(way, under(test), out);
                            }
                            return;
                        }
                        Term::Con(phase, _) => {
                            let outcome = Outcome::Accepted {
                                phase: phase.name,
                                state: kept(state.clone(), con.at),
                                commands: kept(commands.clone(), con.at),
                            };
                            (outcome, con.at)
                        }
                        other => (unread(&other), con.at),
                    }
                }
                ("Rejected", [reason]) => (Outcome::Rejected(kept(reason.clone(), con.at)), con.at),
                _ => (unread(&Term::Con(con.clone(), fields)), con.at),
            },
            other => (
                unread(&other),
                other.unknown().map_or_else(Place::default, |why| why.at),
            ),
        };
        let when = when.into_iter().map(|term| kept(term, at)).collect();
        out.push(Case { when, outcome, at });
    }
}

/// The term, when a file can hold it. A function has no form there.
fn kept(term: Term, at: Place) -> Term {
    let term = term.rebuilt(&mut |term| match term {
        Term::Function(_) => Some(Term::Unsupported(Unsupported {
            what: "a function as a part of a value".into(),
            at,
        })),
        _ => None,
    });
    if !term.is_flat() {
        return Term::Unsupported(Unsupported {
            what: "a value or a condition of too many nested steps".into(),
            at,
        });
    }
    term
}

fn unread(term: &Term) -> Outcome {
    let why = term.unknown().cloned();
    Outcome::Unsupported(why.unwrap_or_else(|| missing("a decision that is not known", None)))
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
