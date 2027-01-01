//! Whether a candidate stands for its region, from what a proposer offers.
//!
//! An answer comes from the kernel, or from running both sides here. Running
//! them on every value of their locals decides. Running them on some can only
//! find a difference.

use std::collections::BTreeMap;
use std::rc::Rc;
use std::{fmt, iter};

use flick_ir::Lit;

use super::numbers::Folds;
use super::premise::Theorem;
use super::proof::{Graph, Proof, Question, Rejected, Step};
use super::registry::{Mode, Permit, Registry, Replay};
use super::rules::Rules;
use super::{Admission, LangTypes, Refusal, admit_definitions, typed};
use crate::canonical::address::ActionKey;
use crate::logic::eval::{Env, Machine, Nf, STEPS, Stop, distinct};
use crate::logic::term::{Ctor, tuple};
use crate::logic::{
    Admitted, Data, Equation, Failure, Goal, Literal, Program, Statement, TUPLES, Term, Ty,
};
use crate::source::Span;

/// A value for each local that one of the two sides reads.
pub type Assignment = Vec<(Rc<str>, Term)>;

/// What a proposer offers.
#[derive(Debug, Clone, Copy)]
pub enum Evidence<'a> {
    /// A stored proof. Every step of it is checked again.
    Proof(&'a Proof),
    /// Nothing: the locals have few values, and each is tried.
    EveryCase,
    /// Values to try. They can show a difference and never that there is none.
    Samples(&'a [Assignment]),
    /// What each operator of a region of literals gives. It is computed again.
    Folds(&'a Folds),
    /// Nothing: both sides add, subtract and compare `Int`s, and a prover that
    /// knows their range is asked.
    Linear,
    /// The states of the machine that the region is about. They are found again.
    Steps(&'a Reach),
}

/// A machine of the program and the states that it can reach.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reach {
    /// The module and the name of the machine.
    pub machine: (String, String),
    pub states: usize,
    /// Of the digests of the states, sorted.
    pub digest: [u8; 32],
}

/// The rules that a proof may apply, with their theorems. The checker has one,
/// and a proposer cannot add to it.
#[derive(Debug, Clone, Copy)]
pub struct Rulebook<'a> {
    pub registry: Registry,
    pub rules: &'a Rules,
}

/// What a stored proof has to be about, made from the program and the task.
#[derive(Clone, Copy)]
pub struct Asked<'a> {
    /// `RewriteClaim::key` of the two sides.
    pub claim: ActionKey,
    /// The version of the registry that the task was made with.
    pub registry: u32,
    /// The rules that the task allows, each in one version.
    pub rules: &'a BTreeMap<String, u32>,
    pub book: Rulebook<'a>,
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
    /// The kernel accepted each step of a stored proof.
    Kernel,
    /// They gave one value for each of so many assignments, and there are no
    /// others.
    Cases(usize),
    /// So many operators of literals gave what the certificate says.
    Folds(usize),
    /// A checked proof about integers, each step of which is in the range of
    /// `Int`.
    Linear,
    /// They gave one value in each state that a machine can reach and for each
    /// of its inputs, so many times.
    Steps(usize),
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
    /// The proof is about something else, or a step of it does not follow.
    Invalid(Rejected),
    /// The numbers do not come out, or a step may leave the range of `Int`.
    Numbers(String),
    /// A sample has no value of this local.
    Sample(Rc<str>),
    /// The checker has no way to decide it.
    Unsupported(String),
    /// The work allowed for one answer is done.
    Exhausted,
    /// So many samples gave no difference.
    Tested(usize),
}

impl fmt::Display for Undecided {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused(why) => why.fmt(f),
            Self::Invalid(Rejected::Question(what)) => {
                write!(f, "the proof is about another {what}")
            }
            Self::Invalid(Rejected::Scope(at)) => {
                write!(f, "scope {at} of the proof is no case of its local")
            }
            Self::Invalid(Rejected::Step { node, .. }) => {
                write!(f, "step {node} of the proof does not follow")
            }
            Self::Invalid(Rejected::Exhausted) | Self::Exhausted => {
                f.write_str("the work for one answer is done")
            }
            Self::Numbers(why) | Self::Unsupported(why) => f.write_str(why),
            Self::Sample(local) => write!(f, "a sample has no value of `{local}`"),
            Self::Tested(n) => write!(f, "{n} samples prove nothing"),
        }
    }
}

impl<'a> Asked<'a> {
    /// That a rule may be applied, if the task and the registry both allow it in
    /// a pass that works at one place.
    pub(super) fn permit(&self, name: &str, version: u32) -> Option<Permit> {
        let allowed = self.rules.get(name) == Some(&version);
        let registry = self.book.registry;
        match registry.replay(self.registry, name, version, Mode::Local) {
            Ok(Replay::Stands(permit)) if allowed => Some(permit),
            _ => None,
        }
    }

    /// The theorem of a rule that may be applied.
    pub(super) fn theorem(&self, name: &str, version: u32) -> Option<Theorem<'a>> {
        self.book.rules.theorem(&self.permit(name, version)?)
    }

    /// Whether each step of `graph` that applies a rule is what the rule says.
    fn applications(&self, graph: &Graph, data: &Data, span: Span) -> Result<(), Rejected> {
        for (at, node) in graph.nodes.iter().enumerate() {
            let Step::Apply(rule) = &node.step else {
                continue;
            };
            let found = match self.theorem(&rule.rule, rule.version) {
                Some(theorem) => theorem.applies(rule, (graph, node), data),
                None => Err(format!("`{}` has no theorem", rule.rule)),
            };
            found.map_err(|why| Rejected::Step {
                node: at,
                why: Box::new(Failure::Invalid { span, why }),
            })?;
        }
        Ok(())
    }
}

impl Admission {
    /// Whether `candidate` stands for the region. `work` is what may still be
    /// done for it and for the other answers that share it, and there is less of it
    /// then. It is zero once an answer needs more.
    ///
    /// # Errors
    ///
    /// When `evidence` does not decide it.
    pub fn decide(
        &self,
        candidate: Term,
        evidence: Evidence<'_>,
        asked: &Asked<'_>,
        names: (&dyn Program, &LangTypes),
        work: &mut u64,
    ) -> Result<Verdict, Undecided> {
        let (statement, mut data, cost) =
            (self.stated(candidate, names)).map_err(Undecided::Refused)?;
        spend(work, self.cost + cost)?;
        match evidence {
            Evidence::Proof(proof) => {
                let question = Question {
                    claim: asked.claim,
                    registry: asked.registry,
                    profile: self.profile,
                    statement: &statement,
                    data: &data,
                };
                let rules = |name: &str, version| Some(asked.theorem(name, version)?.lemma);
                within(PROOF_STEPS, work, |limit| {
                    let left = proof.replay(&question, names, &rules, limit);
                    Ok(((), left.map_err(undecided)?))
                })?;
                (asked.applications(proof.graph(), &data, self.span))
                    .map(|()| Verdict::Equal(Basis::Kernel))
                    .map_err(undecided)
            }
            Evidence::EveryCase => within(STEPS, work, |limit| {
                let mut sides = Sides::new(&statement, names.0, limit)?;
                let found = every_case(&statement, &data, names.1, &mut sides)?;
                Ok((found, sides.steps))
            }),
            Evidence::Samples(samples) => {
                let mut sides = Sides::new(&statement, names.0, STEPS)?;
                for sample in samples {
                    well_typed(sample, &statement, &mut data, names)?;
                    if let Some(witness) = sides.difference(sample)? {
                        return Ok(Verdict::Different(witness));
                    }
                }
                Err(Undecided::Tested(samples.len()))
            }
            Evidence::Folds(_) | Evidence::Linear => {
                let why = "the kernel has no arithmetic";
                Err(Undecided::Unsupported(why.into()))
            }
            Evidence::Steps(_) => {
                let why = "the evidence is about the states of a machine";
                Err(Undecided::Unsupported(why.into()))
            }
        }
    }
}

fn undecided(why: Rejected) -> Undecided {
    match why {
        Rejected::Exhausted => Undecided::Exhausted,
        why => Undecided::Invalid(why),
    }
}

/// Takes `cost` from `work`.
pub(super) fn spend(work: &mut u64, cost: u64) -> Result<(), Undecided> {
    let left = work.checked_sub(cost);
    *work = left.unwrap_or(0);
    left.map(|_| ()).ok_or(Undecided::Exhausted)
}

/// An answer that may take `most`, and no more than `work`. `ask` gives back how
/// much of that it left.
fn within<T>(
    most: u64,
    work: &mut u64,
    ask: impl FnOnce(u64) -> Result<(T, u64), Undecided>,
) -> Result<T, Undecided> {
    let limit = most.min(*work);
    match ask(limit) {
        Ok((found, left)) => {
            *work -= limit - left;
            Ok(found)
        }
        Err(why) => {
            if why == Undecided::Exhausted && limit < most {
                *work = 0;
            }
            Err(why)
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
    let invalid = |name: &Rc<str>| Undecided::Sample(name.clone());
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
    fn new(statement: &'a Statement, program: &dyn Program, steps: u64) -> Result<Self, Undecided> {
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
            steps,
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

/// The work that the replay of one proof may take.
const PROOF_STEPS: u64 = 10 * STEPS;
/// The work that all answers about one result may take together.
pub const RESULT_STEPS: u64 = 100 * PROOF_STEPS;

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
