//! A proof that the conditions of a spec hold in every state that a machine
//! comes to, by induction over its steps: the first state is like that, and a
//! step from any such state leads to one. No run is made, so the proof is of
//! runs of any length and of all values of the types. It knows nothing of the
//! states that no run comes to, so a step that breaks a condition is a reason
//! for no proof and not a fault of the machine.
//!
//! The conditions are taken together: one that says more may help another one.
//! Both claims are contracts for the prover of `flick prove`, whose kernel
//! checks the certificates.

mod clause;
mod finding;
mod shape;
mod step;
mod terms;
#[cfg(test)]
mod tests;

use std::iter;
use std::panic::resume_unwind;
use std::rc::Rc;
use std::thread;

use flick_explore::{Property, Rule};
use flick_ir::{Expr, InstanceInfo, IrType, Item, Lit};
use flick_spec::{Channel, Con, Place, Reader, Term, Unsupported, declared};

use self::clause::clause;
use self::shape::{Shape, Shapes};
use self::step::{ACCEPTED, REJECTED, Steps, declare, input_key, lists, longest, own};
use self::terms::{Terms, of_key, parameter, refused};
use super::machine_claims::KnownSpec;
use crate::ir::lang_types;
use crate::logic::contract::{
    Budgets, ContractCert, ContractFailure, ContractSpec, Counterexample, MAX_OMEGA_BUDGET, Pat,
    Term as Goal, TermKind, Value, VerifiedContracts, prove_contract_with_budgets,
};
use crate::logic::{Data, Program};
use crate::source::Span;

/// A step has every condition before its body and again after it, so a path is
/// much longer than one of a function with a contract.
const BUDGETS: Budgets = Budgets {
    max_steps: 2_000_000,
    max_depth: 4_000,
    max_paths: 16_384,
    omega_budget: MAX_OMEGA_BUDGET,
};
/// The prover recurses along a path.
const STACK: usize = 256 << 20;

/// Runs `prove` with the stack that [`KnownSpec::inductive`] needs.
pub fn on_deep_stack<T: Send>(prove: impl FnOnce() -> T + Send) -> T {
    thread::scope(|scope| {
        (thread::Builder::new().stack_size(STACK))
            .spawn_scoped(scope, prove)
            .expect("a thread for the prover")
            .join()
            .unwrap_or_else(|panic| resume_unwind(panic))
    })
}

/// A claim with all that the kernel needs for checking it again.
pub struct Proved {
    pub spec: ContractSpec,
    pub body: Goal,
    pub data: Data,
    pub cert: ContractCert,
}

pub struct Induction {
    /// What is known of each condition of the spec, in its order.
    pub answers: Vec<Answer>,
    /// The proofs that the first state, and each step, is as all conditions
    /// with a proof say. None when there is no such condition.
    pub proofs: Option<[Proved; 2]>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Answer {
    /// It holds in every state, or of every accepted input, of each run.
    Proved,
    /// The first state is not like that.
    Broken,
    /// A step from a state with all conditions leads to one without this.
    Step(Box<Witness>),
    /// In this step a sum may leave the range of `Int`, and the proof is about
    /// whole numbers.
    Range(Box<Witness>, Span),
    /// It was proved only with the help of this condition, which has no proof.
    Needs(String),
    /// It says something of runs, and not of one state or step.
    Runs,
    Unsupported(Unsupported),
    /// The search for a proof took too long.
    Exhausted,
}

/// A step that no proof covers. Whether a run comes there is not known.
#[derive(Debug, Clone, PartialEq)]
pub struct Witness {
    pub state: Term,
    pub channel: Channel,
    pub input: Term,
}

/// A program of no definitions: the terms of a description call none.
struct Nothing;

impl Program for Nothing {
    fn item(&self, _: &str, _: &str) -> Option<&Item> {
        None
    }

    fn instance(&self, _: &str, _: &str) -> Option<(&InstanceInfo, &[(String, Expr)])> {
        None
    }
}

/// A condition of the spec for the prover.
struct Clause {
    at: usize,
    /// Of every state, and not of a step.
    of_state: bool,
    holds: Goal,
    span: Span,
}

impl KnownSpec<'_> {
    /// Looks for a proof of each condition, inside of [`on_deep_stack`]. An
    /// error says what keeps the machine as a whole from having one.
    pub fn inductive(&self, reader: &mut Reader<'_>) -> Result<Induction, Unsupported> {
        let properties = &self.spec.properties;
        self.asked(reader, |proof, clauses, answers| {
            proof.search(clauses, answers, properties)
        })
    }

    /// Gives `then` the machine and its conditions as the prover knows them,
    /// with an answer for each condition that is not one of these.
    fn asked<T>(
        &self,
        reader: &mut Reader<'_>,
        then: impl FnOnce(&Proof<'_, '_>, Vec<Clause>, Vec<Answer>) -> T,
    ) -> Result<T, Unsupported> {
        if let Some(system) = self.system() {
            return Err(refused(format!(
                "`{}`, a system around the machine: a proof is of a machine alone",
                system.named()
            )));
        }
        let machine = self.machine;
        let value = &self.found.value;
        let (_, span) = declared(reader, &value.code, &value.name)
            .ok_or_else(|| refused("a machine whose type the program does not say"))?;
        let properties = &self.spec.properties;
        let mut library = properties.iter().map(|property| &property.module);
        let library = library.find(|module| !module.is_empty());
        let library = library.cloned().unwrap_or_default();

        let mut shapes = Shapes::new(&machine.types, lang_types());
        let state = shapes.of(&machine.state);
        let counts = properties
            .iter()
            .any(|one| matches!(one.rule, Rule::Each(_)));
        let most = if counts { longest(machine) } else { Ok(0) };
        let commands = match &most {
            Ok(most) if counts => {
                let made = lists(&shapes.of(&machine.command), *most);
                shapes.declare(own("Commands"), made)
            }
            _ => Shape::Tuple(Vec::new()),
        };
        let decision = declare(&mut shapes, &state, &commands);
        let inputs = [
            ("Event", &machine.event),
            ("Completion", &machine.completion),
        ];
        // a type of the program may have the name as well
        let never = |module: &str, name: &str| module == "Prelude" && name == "Never";
        let inputs = inputs.iter().filter(
            |(_, ty)| !matches!(&***ty, IrType::Named { module, name, .. } if never(module, name)),
        );
        let inputs = inputs.map(|(name, ty)| ((*name).into(), vec![shapes.of(ty)]));
        let inputs = inputs.collect();
        let input = shapes.declare(input_key(&library), inputs);

        let mut terms = Terms {
            shapes: &shapes,
            state,
            input,
            commands,
            free: Vec::new(),
            span,
            clause: false,
        };
        let body = Steps {
            machine,
            terms: &mut terms,
            library: &library,
            commands: counts && most.is_ok(),
        }
        .body()?;
        let first = terms.value(&machine.initial, &terms.state.clone())?;

        let mut answers = vec![Answer::Runs; properties.len()];
        let mut clauses = Vec::new();
        terms.clause = true;
        for (at, property) in properties.iter().enumerate() {
            terms.span = property.at.0.unwrap_or(terms.span);
            match clause(reader, machine, property, &mut terms, &most) {
                Ok(Some(holds)) => clauses.push(Clause {
                    at,
                    of_state: matches!(property.rule, Rule::Always(_)),
                    holds,
                    span: terms.span,
                }),
                Ok(None) => {}
                Err(why) => answers[at] = Answer::Unsupported(why),
            }
        }
        // the prover shows a place only in the file of the contract
        terms.span = span;
        let proof = Proof {
            terms,
            decision,
            first,
            body,
        };
        Ok(then(&proof, clauses, answers))
    }
}

struct Proof<'s, 'm> {
    terms: Terms<'s, 'm>,
    decision: Shape,
    first: Goal,
    body: Goal,
}

impl Proof<'_, '_> {
    /// Takes all conditions together, and as long as one of them has no proof,
    /// the others without it.
    fn search(
        &self,
        mut clauses: Vec<Clause>,
        mut answers: Vec<Answer>,
        properties: &[Property],
    ) -> Induction {
        clauses.retain(|clause| {
            let why = self.first(&[clause]).err();
            why.is_none_or(|why| {
                answers[clause.at] = self.why(&why, None);
                false
            })
        });
        // the conditions of a state that have no proof
        let mut gone: Vec<Clause> = Vec::new();
        loop {
            let given: Vec<&Clause> = clauses.iter().collect();
            let found: Vec<(usize, Answer)> = (given.iter())
                .filter_map(|clause| {
                    let why = self.step(&given, &[clause]).err()?;
                    // the first of them that helps is the one it needs
                    let helps = |one: &&Clause| {
                        let given: Vec<&Clause> = given.iter().copied().chain([*one]).collect();
                        self.step(&given, &[clause]).is_ok()
                    };
                    let needs = gone.iter().find(helps).map(|one| &properties[one.at].name);
                    Some((clause.at, self.why(&why, needs)))
                })
                .collect();
            let failed = |clause: &mut Clause| found.iter().any(|(at, _)| *at == clause.at);
            let failed: Vec<Clause> = clauses.extract_if(.., failed).collect();
            for (at, answer) in found {
                answers[at] = answer;
            }
            // a condition of a step is no help for another one
            if !failed.iter().any(|clause| clause.of_state) {
                break;
            }
            gone.extend(failed.into_iter().filter(|clause| clause.of_state));
        }
        let all: Vec<&Clause> = clauses.iter().collect();
        let proofs = match (self.first(&all), self.step(&all, &all)) {
            _ if clauses.is_empty() => None,
            (Ok(first), Ok(step)) => Some([first, step]),
            // each one by itself has a proof, and all at once take too long
            _ => {
                for one in &all {
                    answers[one.at] = Answer::Exhausted;
                }
                return Induction {
                    answers,
                    proofs: None,
                };
            }
        };
        for clause in &clauses {
            answers[clause.at] = Answer::Proved;
        }
        Induction { answers, proofs }
    }

    /// That the first state is as `clauses` say.
    fn first(&self, clauses: &[&Clause]) -> Result<Proved, ContractFailure> {
        self.proved(self.first_asked(clauses), &self.first)
    }

    /// That a step from any state as all of `given` say is as `clauses` say.
    fn step(&self, given: &[&Clause], clauses: &[&Clause]) -> Result<Proved, ContractFailure> {
        self.proved(self.step_asked(given, clauses), &self.body)
    }

    fn first_asked(&self, clauses: &[&Clause]) -> ContractSpec {
        let of_state = clauses.iter().filter(|clause| clause.of_state);
        let ensures = of_state.map(|clause| {
            let body = Rc::new(clause.holds.clone());
            let holds = Goal::new(TermKind::Lam("state".into(), body), clause.span);
            (holds, clause.span)
        });
        self.spec("first", Vec::new(), &self.terms.state, ensures.collect())
    }

    fn step_asked(&self, given: &[&Clause], clauses: &[&Clause]) -> ContractSpec {
        let ensures = clauses.iter().map(|clause| {
            let of = |name: &str, fields: &[&str]| {
                let fields = fields.iter().map(|name| Pat::Bind((*name).into()));
                let fields: Vec<Pat> = fields.collect();
                let ctor = of_key(&own("Decision"), name.into(), fields.len());
                Pat::Con(Rc::new(ctor), fields)
            };
            let holds = if clause.of_state {
                let after = self.terms.var("after");
                self.terms.bind("state", after, &clause.holds)
            } else {
                clause.holds.clone()
            };
            let arms = vec![
                (of(ACCEPTED, &["after", "commands"]), holds),
                (of(REJECTED, &[]), self.terms.constant(true)),
            ];
            let body = Rc::new(self.terms.case(self.terms.var("decision"), arms));
            let holds = Goal::new(TermKind::Lam("decision".into(), body), clause.span);
            (holds, clause.span)
        });
        let ensures = ensures.collect();
        let of_state = given.iter().filter(|clause| clause.of_state);
        let requires = of_state.map(|clause| {
            let before = self.terms.var("before");
            let holds = self.terms.bind("state", before, &clause.holds);
            (holds, clause.span)
        });
        self.spec("step", requires.collect(), &self.decision, ensures)
    }

    fn data(&self) -> Data {
        let shapes = self.terms.shapes;
        shapes.data([&self.terms.state, &self.terms.input, &self.decision])
    }

    fn spec(
        &self,
        name: &str,
        requires: Vec<(Goal, Span)>,
        result: &Shape,
        ensures: Vec<(Goal, Span)>,
    ) -> ContractSpec {
        let mut params = Vec::new();
        if name == "step" {
            params.push(("before".into(), self.terms.state.ty()));
            params.push(("input".into(), self.terms.input.ty()));
        }
        for (at, (_, shape)) in self.terms.free.iter().enumerate() {
            params.push((parameter(at), shape.ty()));
        }
        ContractSpec {
            module: "$step".into(),
            name: name.into(),
            decl_span: self.terms.span,
            contract_span: self.terms.span,
            params,
            result_ty: result.ty(),
            requires,
            ensures,
        }
    }

    fn proved(&self, spec: ContractSpec, body: &Goal) -> Result<Proved, ContractFailure> {
        let (data, known) = (self.data(), VerifiedContracts::new());
        let lang = self.terms.shapes.lang();
        let cert =
            prove_contract_with_budgets(&spec, body, &data, &Nothing, &known, lang, BUDGETS)?;
        Ok(Proved {
            spec,
            body: body.clone(),
            data,
            cert,
        })
    }

    fn why(&self, why: &ContractFailure, without: Option<&String>) -> Answer {
        let witness = |found: &Option<Counterexample>| {
            let found = found.as_ref()?;
            let of = |name: &str| {
                let mut all = found.bindings.iter();
                all.find(|(of, _)| of == name).map(|(_, value)| value)
            };
            let state = self.shown(of("before")?, &self.terms.state);
            let Term::Con(con, mut input) = self.shown(of("input")?, &self.terms.input) else {
                return None;
            };
            let channel = if con.name == "Completion" {
                Channel::Completion
            } else {
                Channel::Event
            };
            Some(Box::new(Witness {
                state,
                channel,
                input: input.pop()?,
            }))
        };
        match why {
            ContractFailure::Postcondition { .. } | ContractFailure::Overflow { .. }
                if without.is_some() =>
            {
                Answer::Needs(without.cloned().unwrap_or_default())
            }
            ContractFailure::Postcondition { counterexample, .. } => {
                witness(counterexample).map_or(Answer::Broken, Answer::Step)
            }
            ContractFailure::Overflow {
                counterexample,
                span,
                ..
            } => witness(counterexample)
                .map_or(Answer::Broken, |witness| Answer::Range(witness, *span)),
            ContractFailure::Exhausted { .. } => Answer::Exhausted,
            ContractFailure::Refused(why) => Answer::Unsupported(refused(why.why.clone())),
            ContractFailure::Precondition { .. } | ContractFailure::Invalid { .. } => {
                Answer::Unsupported(refused("a certificate that the kernel refuses"))
            }
        }
    }

    /// A value of the prover as one of the machine.
    fn shown(&self, value: &Value, shape: &Shape) -> Term {
        let all = |values: &[Value], shapes: &mut dyn Iterator<Item = &Shape>| -> Vec<Term> {
            let any = values.iter().chain(iter::repeat(&Value::Any));
            shapes
                .zip(any)
                .map(|(shape, value)| self.shown(value, shape))
                .collect()
        };
        let (name, fields) = match value {
            Value::Con(ctor, fields) => (Some(&ctor.name), &fields[..]),
            _ => (None, &[][..]),
        };
        match (shape, value) {
            (Shape::Int, Value::Int(n)) => {
                let n = i32::try_from(*n).unwrap_or_default();
                Term::Lit(Lit::Int(n))
            }
            (Shape::Int, _) => Term::Lit(Lit::Int(0)),
            (Shape::Bool, value) => Term::bool(*value == Value::Bool(true)),
            (Shape::Record(parts), _) => {
                let values = all(fields, &mut parts.iter().map(|(_, shape)| shape));
                let labels = parts.iter().map(|(label, _)| label.clone());
                Term::record(labels.zip(values).collect())
            }
            (Shape::Tuple(items), _) => Term::Tuple(all(fields, &mut items.iter())),
            (Shape::Data(key, args), _) => {
                let made = self.terms.shapes.constructors(key, args).into_iter();
                let mut made = made.filter(|(of, _)| name.is_none_or(|name| of == name));
                let Some((name, shapes)) = made.next() else {
                    return anything();
                };
                let con = Con {
                    module: key.0.clone(),
                    ty: key.1.clone(),
                    name,
                    at: Place::default(),
                };
                Term::Con(con, all(fields, &mut shapes.iter()))
            }
            (Shape::Opaque(name), _) if name == "String" => Term::Lit(Lit::String(String::new())),
            (Shape::Of(_) | Shape::Opaque(_), _) => anything(),
        }
    }
}

/// A value that no answer depends on.
fn anything() -> Term {
    Term::Unsupported(refused("any value"))
}
