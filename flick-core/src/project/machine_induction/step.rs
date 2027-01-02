//! One step of a machine as a function of the prover: what it makes of any
//! input in any state.

use std::rc::Rc;

use flick_spec::{Case, Channel, Con, Given, Machine, Outcome, Place, Rule, Term, Unsupported};

use super::shape::{Key, Made, Shape, Shapes};
use super::terms::{BEFORE, Terms, known, of_key, refused, tuple};
use crate::logic::Ctor;
use crate::logic::contract::{Pat, Term as Goal};

/// The module of the types that no source declares.
const OWN: &str = "$step";

pub const ACCEPTED: &str = "Accepted";
pub const REJECTED: &str = "Rejected";

pub fn own(name: &str) -> Key {
    (OWN.into(), name.into())
}

/// An input as a condition gets it, in the library `module`.
pub fn input_key(module: &str) -> Key {
    (module.into(), "Input".into())
}

const fn channel(of: Channel) -> &'static str {
    match of {
        Channel::Completion => "Completion",
        _ => "Event",
    }
}

/// The lists of up to `longest` commands, each length with its constructor.
pub fn lists(of: &Shape, longest: usize) -> Vec<Made> {
    let list = |n| (emits(n), vec![of.clone(); n]);
    (0..=longest).map(list).collect()
}

pub fn emits(n: usize) -> String {
    format!("Emits{n}")
}

/// The most commands that one step gives, when each step says how many.
pub fn longest(machine: &Machine) -> Result<usize, Unsupported> {
    fn of(commands: &Term) -> Result<usize, Unsupported> {
        match commands {
            Term::List(items) => Ok(items.len()),
            Term::If(_, yes, no) => Ok(of(yes)?.max(of(no)?)),
            Term::Unsupported(why) => Err(why.clone()),
            other => Err(refused(format!("the commands `{other}`"))),
        }
    }
    let cases = machine.rules.iter().flat_map(|rule| &rule.cases);
    let mut commands = cases.filter_map(|case| match &case.outcome {
        Outcome::Accepted { commands, .. } => Some(of(commands)),
        _ => None,
    });
    commands.try_fold(0, |longest, n| Ok(longest.max(n?)))
}

pub struct Steps<'t, 's, 'm> {
    pub machine: &'m Machine,
    pub terms: &'t mut Terms<'s, 'm>,
    /// The module of the library that the conditions are written with.
    pub library: &'t str,
    /// Whether a condition reads the commands.
    pub commands: bool,
}

impl Steps<'_, '_, '_> {
    /// What the machine decides on `input` in the state `before`.
    pub fn body(&mut self) -> Result<Goal, Unsupported> {
        let Shape::Data(key, args) = self.terms.input.clone() else {
            return Err(refused("inputs of no type"));
        };
        let mut arms = Vec::new();
        for (name, fields) in self.terms.shapes.constructors(&key, &args) {
            let of = if name == "Event" {
                Channel::Event
            } else {
                Channel::Completion
            };
            let body = self.inputs(of, &fields[0])?;
            arms.push((any(of_key(&key, name, 1)), body));
        }
        let input = self.terms.var("input");
        Ok(self.terms.case(input, arms))
    }

    /// The rules for the inputs of one kind.
    fn inputs(&mut self, of: Channel, shape: &Shape) -> Result<Goal, Unsupported> {
        let Shape::Data(key, args) = shape else {
            return Err(refused("an input whose type holds itself"));
        };
        let machine = self.machine;
        let mut arms = Vec::new();
        for (name, fields) in self.terms.shapes.constructors(key, args) {
            let rules = machine.rules.iter();
            let rules = rules.filter(|rule| rule.channel == of && rule.input == name);
            let rules: Vec<&Rule> = rules.collect();
            let phase = machine.observe.clone().field("phase");
            let phase = phase.given(Given::State, &known(BEFORE));
            let body = self.phases(&phase, "", &rules)?;
            arms.push((any(of_key(key, name, fields.len())), body));
        }
        let wrapped = self.input(of);
        let (given, _) = (self.terms.path(&wrapped)?).ok_or_else(|| refused("an input"))?;
        Ok(self.terms.case(given, arms))
    }

    fn input(&self, of: Channel) -> Term {
        let (module, ty) = input_key(self.library);
        let con = Con {
            module,
            ty,
            name: channel(of).into(),
            at: Place::default(),
        };
        Term::Given(Given::Input).part(&con, 0)
    }

    /// The rule for each phase that `phase` can be. `around` names the phase
    /// that holds it.
    fn phases(&mut self, phase: &Term, around: &str, rules: &[&Rule]) -> Result<Goal, Unsupported> {
        let found = self.terms.path(phase)?;
        let (of, shape) = found.ok_or_else(|| refused("a phase that is computed"))?;
        let Shape::Data(key, args) = shape else {
            return Err(refused("a phase whose type holds itself"));
        };
        let mut arms = Vec::new();
        for (name, fields) in self.terms.shapes.constructors(&key, &args) {
            let whole = format!("{around}{name}");
            let body = if let Some(rule) = rules.iter().find(|rule| rule.phase == whole) {
                self.rule(rule)?
            } else {
                let con = Con {
                    module: key.0.clone(),
                    ty: key.1.clone(),
                    name: name.clone(),
                    at: Place::default(),
                };
                let inner = phase.clone().part(&con, 0);
                self.phases(&inner, &format!("{whole}."), rules)?
            };
            arms.push((any(of_key(&key, name, fields.len())), body));
        }
        Ok(self.terms.case(of, arms))
    }

    fn rule(&mut self, rule: &Rule) -> Result<Goal, Unsupported> {
        let input = self.input(rule.channel);
        let cases: Vec<&Case> = rule.cases.iter().collect();
        self.cases(&cases, 0, &input)
    }

    /// The cases in the order that their conditions are asked in: those where
    /// the first one holds come before the others.
    fn cases(&mut self, cases: &[&Case], asked: usize, input: &Term) -> Result<Goal, Unsupported> {
        let [first, rest @ ..] = cases else {
            return Err(refused("a rule without an outcome"));
        };
        if rest.is_empty() {
            return self.outcome(first, input);
        }
        let test = (first.when.get(asked)).ok_or_else(|| {
            // what nobody could read has the reason
            let why = cases.iter().find_map(|case| match &case.outcome {
                Outcome::Unsupported(why) => Some(why.clone()),
                _ => None,
            });
            why.unwrap_or_else(|| refused("two outcomes of one case"))
        })?;
        let holds = |case: &&&Case| case.when.get(asked) == Some(test);
        let (yes, no) = cases.split_at(cases.iter().take_while(holds).count());
        if no.is_empty() {
            return self.cases(yes, asked + 1, input);
        }
        self.terms.span = first.at.0.unwrap_or(self.terms.span);
        let test = self.terms.bool(&given(test, input))?;
        let yes = self.cases(yes, asked + 1, input)?;
        let no = self.cases(no, asked + 1, input)?;
        Ok(self.terms.choose(test, yes, no))
    }

    fn outcome(&mut self, case: &Case, input: &Term) -> Result<Goal, Unsupported> {
        self.terms.span = case.at.0.unwrap_or(self.terms.span);
        match &case.outcome {
            Outcome::Accepted {
                state, commands, ..
            } => {
                let shape = self.terms.state.clone();
                let state = self.terms.value(&given(state, input), &shape)?;
                let commands = if self.commands {
                    self.list(&given(commands, input))?
                } else {
                    self.terms.made(tuple(0), [])
                };
                let ctor = of_key(&own("Decision"), ACCEPTED.into(), 2);
                Ok(self.terms.made(ctor, [state, commands]))
            }
            Outcome::Rejected(_) => {
                let ctor = of_key(&own("Decision"), REJECTED.into(), 0);
                Ok(self.terms.made(ctor, []))
            }
            Outcome::Unsupported(why) => Err(why.clone()),
        }
    }

    /// A list of commands as the constructor for its length.
    fn list(&mut self, commands: &Term) -> Result<Goal, Unsupported> {
        match commands {
            Term::If(test, yes, no) => {
                let test = self.terms.bool(test)?;
                let (yes, no) = (self.list(yes)?, self.list(no)?);
                Ok(self.terms.choose(test, yes, no))
            }
            Term::List(items) => {
                let shape = self.terms.shapes.of(&self.machine.command);
                let items = items.iter().map(|item| self.terms.value(item, &shape));
                let items: Vec<Goal> = items.collect::<Result<_, _>>()?;
                let ctor = of_key(&own("Commands"), emits(items.len()), items.len());
                Ok(self.terms.made(ctor, items))
            }
            other => Err(refused(format!("the commands `{other}`"))),
        }
    }
}

/// A term of a rule, which is of the state before the step and the bare input.
fn given(term: &Term, input: &Term) -> Term {
    let term = term.clone().given(Given::Input, input);
    term.given(Given::State, &known(BEFORE))
}

/// A value of this constructor, whatever it holds.
fn any(ctor: Ctor) -> Pat {
    let fields = vec![Pat::Wild; ctor.arity];
    Pat::Con(Rc::new(ctor), fields)
}

/// The types of a decision: the state after it with its commands, or a refusal,
/// which leaves the state and gives no command.
pub fn declare(shapes: &mut Shapes<'_>, state: &Shape, commands: &Shape) -> Shape {
    let accepted = vec![state.clone(), commands.clone()];
    let made = vec![(ACCEPTED.into(), accepted), (REJECTED.into(), Vec::new())];
    shapes.declare(own("Decision"), made)
}
