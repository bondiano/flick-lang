//! Whether a candidate stands for its region, from what a proposer offers.
//!
//! An answer comes from the kernel, or from running both sides here. Running
//! them on every value of their locals decides. Running them on some can only
//! find a difference.

use std::iter;
use std::rc::Rc;

use flick_ir::Lit;

use super::{Admission, LangTypes, Refusal, admit_definitions, typed};
use crate::logic::eval::{Env, Machine, Nf, STEPS, Stop, distinct};
use crate::logic::term::{Ctor, tuple};
use crate::logic::{
    Admitted, Cert, Data, Equation, Failure, Goal, Literal, Program, Statement, TUPLES, Term, Ty,
    prove,
};

/// A value for each local that one of the two sides reads.
pub type Assignment = Vec<(Rc<str>, Term)>;

/// What a proposer offers.
#[derive(Debug, Clone, Copy)]
pub enum Evidence<'a> {
    Proof(&'a Cert),
    /// Nothing: the locals have few values, and each is tried.
    EveryCase,
    /// Values to try. They can show a difference and never that there is none.
    Samples(&'a [Assignment]),
}

/// What is known for certain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Equal(Basis),
    Different(Witness),
}

/// Why two sides are known to be equal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Basis {
    /// The kernel accepted a certificate.
    Kernel,
    /// They gave one value for each of so many assignments, and there are no
    /// others.
    Cases(usize),
}

/// Values that the place allows, for which the two sides differ.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Witness {
    pub locals: Assignment,
    pub region: Nf,
    pub candidate: Nf,
}

/// Why nothing is known. The region stays as it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Undecided {
    /// The region or the candidate is outside what may be asked.
    Refused(Refusal),
    /// The evidence is not about these two sides.
    Invalid(String),
    /// The checker has no way to decide it.
    Unsupported(String),
    /// The work allowed for one answer is done.
    Exhausted,
    /// So many samples gave no difference.
    Tested(usize),
}

impl Admission {
    /// Whether `candidate` stands for the region.
    ///
    /// # Errors
    ///
    /// When `evidence` does not decide it.
    pub fn decide(
        &self,
        candidate: Term,
        evidence: Evidence<'_>,
        names: (&dyn Program, &LangTypes),
    ) -> Result<Verdict, Undecided> {
        let (statement, mut data) =
            (self.statement(candidate, names)).map_err(Undecided::Refused)?;
        match evidence {
            Evidence::Proof(proof) => prove(&statement, proof, &data, names.0, &self.lemmas)
                .map(|()| Verdict::Equal(Basis::Kernel))
                .map_err(|failure| match failure.cause() {
                    Failure::Exhausted { .. } => Undecided::Exhausted,
                    Failure::Refused(refused) => Undecided::Unsupported(refused.why.clone()),
                    _ => Undecided::Invalid(failure.diagnostic(&statement.name).message),
                }),
            Evidence::EveryCase => every_case(
                &statement,
                &data,
                names.1,
                &mut Sides::new(&statement, names.0)?,
            ),
            Evidence::Samples(samples) => {
                let mut sides = Sides::new(&statement, names.0)?;
                for sample in samples {
                    well_typed(sample, &statement, &mut data, names)?;
                    if let Some(witness) = sides.difference(sample)? {
                        return Ok(Verdict::Different(witness));
                    }
                }
                Err(Undecided::Tested(samples.len()))
            }
        }
    }
}

/// Whether `sample` gives each parameter of `statement` a value of its type.
fn well_typed(
    sample: &Assignment,
    statement: &Statement,
    data: &mut Data,
    (program, lang): (&dyn Program, &LangTypes),
) -> Result<(), Undecided> {
    let invalid = |name: &str| Undecided::Invalid(format!("the sample has no value of `{name}`"));
    for (name, ty) in &statement.params {
        let found = sample.iter().find(|(local, _)| local == name);
        let (_, value) = found.ok_or_else(|| invalid(name))?;
        let none = Admitted::default();
        typed::check(
            (value, ty),
            &[],
            &none,
            data,
            (program, lang),
            statement.span,
        )
        .map_err(|_| invalid(name))?;
    }
    Ok(())
}

/// Both sides of a statement with what it assumes, ready to run.
struct Sides<'a> {
    goal: &'a Equation,
    facts: Vec<&'a Equation>,
    defs: Admitted,
    /// What is left of the work for one answer.
    steps: u64,
}

impl<'a> Sides<'a> {
    fn new(statement: &'a Statement, program: &dyn Program) -> Result<Self, Undecided> {
        let Goal::Equal(goal) = &statement.goal else {
            return Err(Undecided::Unsupported("no equation of values".into()));
        };
        let facts: Vec<_> = statement.premises.iter().map(|(_, fact)| fact).collect();
        let all = iter::once(goal).chain(facts.iter().copied());
        let terms: Vec<_> = all.flat_map(|e| [&e.left, &e.right]).collect();
        let defs = admit_definitions(&terms, program, statement.span)
            .map_err(|refused| Undecided::Refused(Refusal::Outside(refused)))?;
        Ok(Self {
            goal,
            facts,
            defs,
            steps: STEPS,
        })
    }

    /// The witness that `locals` are, if the place allows them and the two sides
    /// differ for them.
    fn difference(&mut self, locals: &Assignment) -> Result<Option<Witness>, Undecided> {
        for fact in self.facts.clone() {
            let [left, right] = self.run(fact, locals)?;
            if left != right {
                return Ok(None);
            }
        }
        let [region, candidate] = self.run(self.goal, locals)?;
        if region == candidate {
            return Ok(None);
        }
        if !distinct(&region, &candidate) {
            return Err(Undecided::Unsupported("the values hold functions".into()));
        }
        Ok(Some(Witness {
            locals: locals.clone(),
            region,
            candidate,
        }))
    }

    fn run(&mut self, equation: &Equation, locals: &Assignment) -> Result<[Nf; 2], Undecided> {
        let mut machine = Machine::new(&[], &self.defs, self.steps);
        let found = (locals.iter())
            .try_fold(Env::default(), |env, (name, value)| {
                Ok(env.with(name.clone(), machine.eval(value, &Env::default())?))
            })
            .and_then(|env| {
                let mut side = |t| {
                    let value = machine.eval(t, &env)?;
                    machine.read(value, 0)
                };
                Ok([side(&equation.left)?, side(&equation.right)?])
            });
        self.steps = machine.steps;
        found.map_err(|stop| match stop {
            Stop::Budget => Undecided::Exhausted,
            Stop::Missed | Stop::Unadmitted => {
                Undecided::Unsupported("a side gives no value here".into())
            }
        })
    }
}

/// Runs both sides on every value of the locals.
fn every_case(
    statement: &Statement,
    data: &Data,
    lang: &LangTypes,
    sides: &mut Sides<'_>,
) -> Result<Verdict, Undecided> {
    let mut all: Vec<Assignment> = vec![Vec::new()];
    for (name, ty) in &statement.params {
        let values = values(ty, data, lang)?;
        all = product(&all, &values, |known, value| {
            let mut known = known.clone();
            known.push((name.clone(), value.clone()));
            known
        })?;
    }
    for locals in &all {
        if let Some(witness) = sides.difference(locals)? {
            return Ok(Verdict::Different(witness));
        }
    }
    Ok(Verdict::Equal(Basis::Cases(all.len())))
}

/// More values than this are not tried: a proof by cases is shorter.
const CASES: usize = 4096;

fn product<A, B>(left: &[A], right: &[B], join: impl Fn(&A, &B) -> A) -> Result<Vec<A>, Undecided> {
    if left.len().saturating_mul(right.len()) > CASES {
        return Err(Undecided::Exhausted);
    }
    Ok(
        (left.iter().flat_map(|a| right.iter().map(move |b| (a, b))))
            .map(|(a, b)| join(a, b))
            .collect(),
    )
}

/// All values of `ty`, if it has a bounded number.
fn values(ty: &Ty, data: &Data, lang: &LangTypes) -> Result<Vec<Term>, Undecided> {
    let literal = |literal| Term::Lit(Literal(literal));
    let fill = |constructor: Rc<Ctor>, fields: &[Ty]| {
        let bare = vec![Term::Con(constructor)];
        fields.iter().try_fold(bare, |built, field| {
            product(&built, &values(field, data, lang)?, |f, value| {
                Term::App(Rc::new(f.clone()), Rc::new(value.clone()))
            })
        })
    };
    let unbounded = || Undecided::Unsupported(format!("`{ty}` has no list of its values"));
    match ty {
        Ty::Bool => Ok([true, false].map(|b| literal(Lit::Bool(b))).into()),
        Ty::Data { module, name, .. } if (module, name) == (&lang.unit.0, &lang.unit.1) => {
            Ok(vec![literal(Lit::Unit)])
        }
        Ty::Data { module, args, .. } if module == TUPLES => fill(tuple(args.len()), args),
        Ty::Data { module, name, args } => {
            let decl = data.get(&(module.clone(), name.clone()));
            let decl = decl.filter(|decl| !decl.recursive && !decl.constructors.is_empty());
            let decl = decl.ok_or_else(unbounded)?;
            let mut all = Vec::new();
            for (constructor, fields) in &decl.constructors {
                let fields: Vec<_> = (fields.iter())
                    .map(|field| field.instantiate(&decl.params, args))
                    .collect();
                let constructor = Ctor {
                    module: module.clone(),
                    ty: name.clone(),
                    name: constructor.clone(),
                    arity: fields.len(),
                };
                all.extend(fill(Rc::new(constructor), &fields)?);
                if all.len() > CASES {
                    return Err(Undecided::Exhausted);
                }
            }
            Ok(all)
        }
        _ => Err(unbounded()),
    }
}
