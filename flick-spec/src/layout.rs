//! Where a state holds its phase, and the rules for each phase it can have.

use flick_ir::{IrType, Span, TypeRef};

use crate::machine::{Case, Channel, Outcome, Rule, constructors, missing, none, parts_of};
use crate::read::Reader;
use crate::term::{Con, Given, Place, Term, Unsupported};
use crate::text::{Path, inside};

pub struct Layout {
    /// What a state is made with, and which of its fields is the phase.
    made: (Con, usize),
    index: usize,
    /// Each phase with those around it, from the outermost one.
    phases: Vec<Vec<(Con, usize)>>,
}

impl Layout {
    pub fn new(reader: &Reader<'_>, state: &TypeRef, (made, index): (Con, usize)) -> Option<Self> {
        let IrType::Named { module, name, .. } = &**state else {
            return None;
        };
        let [of] = &reader.declaration(module, name)?.constructors[..] else {
            return None;
        };
        let phases = phases(reader, of.fields.get(index)?, &[]);
        (!phases.is_empty()).then_some(Self {
            made: (made, of.fields.len()),
            index,
            phases,
        })
    }

    pub fn names(&self) -> Vec<String> {
        self.phases.iter().map(|path| named(path)).collect()
    }

    /// The rule for each phase and each input of these types, by the function
    /// that decides it.
    pub fn rules(
        &self,
        reader: &mut Reader<'_>,
        inputs: &[(Channel, &Term, &TypeRef)],
        at: Span,
    ) -> Vec<Rule> {
        let mut rules = Vec::new();
        for phase in &self.phases {
            let from = self.state(phase);
            for (channel, decide, input) in inputs {
                for made in constructors(reader, input) {
                    let given = parts_of(&Term::Given(Given::Input), &made);
                    let input = Term::Con(made.0.clone(), given);
                    let decision = reader.decide((*decide).clone(), from.clone(), input, at);
                    rules.push(Rule {
                        phase: named(phase),
                        channel: *channel,
                        input: made.0.name,
                        cases: self.cases(decision),
                    });
                }
            }
        }
        rules
    }

    /// The given state, when its phase is this one.
    fn state(&self, phase: &[(Con, usize)]) -> Term {
        let mut fields = parts_of(&Term::Given(Given::State), &self.made);
        fields[self.index] = made(fields[self.index].clone(), phase);
        Term::Con(self.made.0.clone(), fields)
    }

    /// The cases of a decision, one for each way its conditions go.
    pub fn cases(&self, decision: Term) -> Vec<Case> {
        let mut cases = Vec::new();
        self.split(decision, &none(), &[], &mut cases);
        cases
    }

    fn split(&self, decision: Term, raised: &Term, when: &[Term], out: &mut Vec<Case>) {
        let under = |test: &Term, holds: bool| {
            let test = test.clone();
            let mut when = when.to_vec();
            when.push(if holds { test } else { test.negated() });
            when
        };
        // the same unknown code need not have the same value again
        let known = |term: &Term, test: &Term, holds: bool| match test.unknown() {
            Some(_) => term.clone(),
            None => term.clone().assume(test, holds),
        };
        let (outcome, at) = match decision {
            Term::If(test, yes, no) => {
                for (way, holds) in [(*yes, true), (*no, false)] {
                    let raised = known(raised, &test, holds);
                    self.split(way, &raised, &under(&test, holds), out);
                }
                return;
            }
            Term::Con(con, mut fields) => match (con.name.as_str(), &mut fields[..]) {
                ("Moved", [_, _]) => {
                    let raised = fields.remove(1);
                    return self.split(fields.remove(0), &raised, when, out);
                }
                ("Passed", [_]) => return self.split(fields.remove(0), raised, when, out),
                ("Accepted", [state, commands]) => {
                    let phase = state.clone().part(&self.made.0, self.index);
                    match innermost(&phase) {
                        Term::If(test, ..) => {
                            for holds in [true, false] {
                                let state = state.clone().branch(test, holds);
                                let commands = known(commands, test, holds);
                                let way = Term::Con(con.clone(), vec![state, commands]);
                                let raised = known(raised, test, holds);
                                self.split(way, &raised, &under(test, holds), out);
                            }
                            return;
                        }
                        Term::Con(..) => {
                            let phase = Path(&phase).to_string();
                            let outcome = Outcome::Accepted {
                                phase,
                                state: kept(state.clone(), con.at),
                                commands: kept(commands.clone(), con.at),
                            };
                            (outcome, con.at)
                        }
                        other => (unread(other), con.at),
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
        out.push(Case {
            when: when.iter().map(|term| kept(term.clone(), at)).collect(),
            outcome,
            raised: kept(raised.clone(), at),
            at,
        });
    }
}

/// The phases of a type. `around` holds those that its values are in.
fn phases(reader: &Reader<'_>, ty: &TypeRef, around: &[(Con, usize)]) -> Vec<Vec<(Con, usize)>> {
    let all = constructors(reader, ty).into_iter();
    all.flat_map(|(con, fields)| {
        let held = (reader.declaration(&con.module, &con.ty)).and_then(|decl| {
            let made = decl.constructors.iter().find(|made| made.name == con.name);
            made.and_then(|made| made.fields.first())
        });
        let has_others = fields == 1
            && matches!(held.map(|ty| &**ty), Some(IrType::Named { module, name, .. })
                if *module == con.module && *name == con.name)
            // a type that holds itself has no end
            && around.iter().all(|(outer, _)| outer.ty != con.name) && con.ty != con.name;
        let mut path = around.to_vec();
        path.push((con, fields));
        match held.filter(|_| has_others) {
            Some(held) => phases(reader, held, &path),
            None => vec![path],
        }
    })
    .collect()
}

/// The value with the constructors of `path`, each inside the one before.
fn made(value: Term, path: &[(Con, usize)]) -> Term {
    let [first, rest @ ..] = path else {
        return value;
    };
    let held = parts_of(&value, first).into_iter();
    Term::Con(first.0.clone(), held.map(|part| made(part, rest)).collect())
}

fn named(path: &[(Con, usize)]) -> String {
    let names: Vec<&str> = path.iter().map(|(con, _)| con.name.as_str()).collect();
    names.join(".")
}

/// The part of a phase that says in which of the inner ones it is.
fn innermost(phase: &Term) -> &Term {
    let mut at = phase;
    while let Some(held) = inside(at) {
        at = held;
    }
    at
}

/// The term, when a file can hold it. Readers of JSON stop at 128 levels, and
/// a rule of an interface stands at the 11th. A function has no form there.
pub fn kept(term: Term, at: Place) -> Term {
    let term = term.rebuilt(&mut |term| match term {
        Term::Function(_) => Some(Term::Unsupported(Unsupported {
            what: "a function as a part of a value".into(),
            at,
        })),
        _ => None,
    });
    if term.levels() > 110 {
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
