//! Every step of a proof, checked again.
//!
//! One step is a statement of its own: the equations of the steps it follows
//! from are its premises, and a certificate of one rule has to prove it. The
//! steps are in order, so a step is used only after it was proved. The kernel
//! compares values and does not type a term, so each term is typed here first.

use std::collections::BTreeSet;
use std::rc::Rc;
use std::slice;

use super::env::{Env, environments};
use super::{Application, Graph, Node, Proof, Scope, Step, write};
use crate::canonical::address::ActionKey;
use crate::logic::contract::LangTypes;
use crate::logic::rewrite::Profile;
use crate::logic::rewrite::typed::Typing;
use crate::logic::{
    Arg, CLASS, Cert, Data, Equation, Failure, Goal, Lemma, Program, Rule, Statement, Term, Ty,
    admit, prove_counted,
};
use crate::source::Span;

/// What a proof has to be about. Nothing of it is read from the proof.
#[derive(Debug, Clone, Copy)]
pub struct Question<'a> {
    pub claim: ActionKey,
    pub registry: u32,
    pub profile: &'a Profile,
    /// What `Admission::statement` gives, with the data types.
    pub statement: &'a Statement,
    pub data: &'a Data,
}

/// Why a proof that can be read is not accepted.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rejected {
    /// It differs from the question in this.
    Question(&'static str),
    /// A case of this scope is no form of its local.
    Scope(usize),
    /// This step does not follow.
    Step { node: usize, why: Box<Failure> },
    /// The work ran out, and nothing is known.
    Exhausted,
}

struct Replay<'a> {
    graph: &'a Graph,
    envs: Vec<Env>,
    facts: &'a [(Rc<str>, Equation)],
    rules: &'a dyn Fn(&str, u32) -> Option<&'a Lemma>,
    profile: &'a Profile,
    span: Span,
}

impl Proof {
    /// Whether it proves what `question` asks. `rules` gives the theorem of a
    /// rule in a version, when a proof may apply it. `steps` is how much work
    /// it may take, and what is left of it comes back.
    ///
    /// # Errors
    ///
    /// The first thing that is wrong, or that the work ran out.
    pub fn replay<'a>(
        &'a self,
        question: &Question<'a>,
        (program, lang): (&dyn Program, &LangTypes),
        rules: &'a dyn Fn(&str, u32) -> Option<&'a Lemma>,
        steps: u64,
    ) -> Result<u64, Rejected> {
        let graph = &self.graph;
        let facts = asked(graph, question)?;
        let mut data = question.data.clone();
        let replay = Replay {
            graph,
            envs: environments(graph, &mut data, (program, lang)).map_err(Rejected::Scope)?,
            facts,
            rules,
            profile: question.profile,
            span: question.statement.span,
        };
        let steps = replay.types(&mut data, (program, lang), steps)?;
        replay.steps(&data, program, steps)
    }
}

/// The facts of a proof, if it is about `question`.
fn asked<'a>(graph: &'a Graph, question: &Question) -> Result<&'a [(Rc<str>, Equation)], Rejected> {
    let differs = |what| Err(Rejected::Question(what));
    if graph.claim != question.claim {
        return differs("the claim");
    }
    if graph.registry != question.registry {
        return differs("the registry");
    }
    let statement = question.statement;
    let (Some(Scope::Given { locals, facts }), Some(root), Goal::Equal(goal)) =
        (graph.scopes.first(), graph.nodes.last(), &statement.goal)
    else {
        return differs("what it is about");
    };
    let types = |locals: &[(Rc<str>, Ty)]| locals.iter().map(|(_, ty)| ty.clone()).collect();
    let (own, theirs): (Vec<_>, Vec<_>) = (types(locals), types(&statement.params));
    if own != theirs {
        return differs("the locals");
    }
    let names = |locals: &[(Rc<str>, Ty)]| locals.iter().map(|(name, _)| name.clone()).collect();
    let (own, theirs): (Vec<_>, Vec<_>) = (names(locals), names(&statement.params));
    // the same up to the names of the locals and of what the terms bind
    let same = |a: &Equation, b: &Equation| {
        a.ty == b.ty
            && [(&a.left, &b.left), (&a.right, &b.right)]
                .into_iter()
                .all(|(a, b)| {
                    let a = write::term(a, &own, &mut Vec::new());
                    let b = write::term(b, &theirs, &mut Vec::new());
                    a.is_ok() && a == b
                })
    };
    let premises = &statement.premises;
    if facts.len() != premises.len()
        || !(facts.iter().zip(premises)).all(|((n, a), (m, b))| n == m && same(a, b))
    {
        return differs("the facts");
    }
    if !same(&root.equation, goal) {
        return differs("the equation");
    }
    Ok(facts)
}

impl<'a> Replay<'a> {
    fn wrong(&self, node: usize, why: impl Into<String>) -> Rejected {
        let why = Failure::Invalid {
            span: self.span,
            why: why.into(),
        };
        Rejected::Step {
            node,
            why: Box::new(why),
        }
    }

    /// Whether every term of the proof has the type it is used at, and how much
    /// work is left.
    fn types(
        &self,
        data: &mut Data,
        names: (&dyn Program, &LangTypes),
        steps: u64,
    ) -> Result<u64, Rejected> {
        let mut terms = Vec::new();
        for node in &self.graph.nodes {
            terms.extend([&node.equation.left, &node.equation.right]);
            match &node.step {
                Step::Under(_, context, _) => terms.push(context),
                Step::Apply(rule) => terms.extend(rule.values.iter().map(|(_, value)| value)),
                _ => {}
            }
        }
        let root = self.graph.nodes.len() - 1;
        let defs = admit(&terms, names.0, self.span).map_err(|why| Rejected::Step {
            node: root,
            why: Box::new(Failure::Refused(why)),
        })?;
        let mut typing = Typing::new(data, names, steps);
        let refused = |at, why, left| match left {
            0 => Rejected::Exhausted,
            _ => self.wrong(at, why),
        };
        let found = typing.define(&defs);
        found.map_err(|why| refused(root, why, typing.left()))?;
        for (at, node) in self.graph.nodes.iter().enumerate() {
            let locals = &self.envs[node.scope].locals;
            let ty = &node.equation.ty;
            let mut check = |t: &Term, ty: &Ty| {
                let found = typing.holds((t, ty), locals);
                found.map_err(|why| refused(at, why, typing.left()))
            };
            check(&node.equation.left, ty)?;
            check(&node.equation.right, ty)?;
            match &node.step {
                Step::Under(hole, context, p) => {
                    let context = Term::Lam(hole.clone(), Rc::new(context.clone()));
                    let from = self.graph.nodes[*p].equation.ty.clone();
                    check(&context, &Ty::Fun(Box::new(from), Box::new(ty.clone())))?;
                }
                Step::Apply(rule) => {
                    let lemma = self.rule(at, rule)?;
                    for (name, value) in &rule.values {
                        let param = lemma.statement.params.iter().find(|(x, _)| **x == **name);
                        let (_, ty) = param.ok_or_else(|| {
                            self.wrong(at, format!("`{}` has no variable `{name}`", rule.rule))
                        })?;
                        check(value, &instance(rule, ty))?;
                    }
                }
                _ => {}
            }
        }
        Ok(typing.left())
    }

    fn rule(&self, at: usize, rule: &Application) -> Result<&'a Lemma, Rejected> {
        (self.rules)(&rule.rule, rule.version).ok_or_else(|| {
            let Application { rule, version, .. } = rule;
            self.wrong(
                at,
                format!("a proof may not apply `{rule}` of version {version}"),
            )
        })
    }

    /// Asks the kernel about each step.
    ///
    /// shortcut: each step admits the definitions that its terms name again,
    /// admit them once when proofs about large definitions take long
    fn steps(&self, data: &Data, program: &dyn Program, steps: u64) -> Result<u64, Rejected> {
        let mut left = steps;
        for (at, node) in self.graph.nodes.iter().enumerate() {
            let (version, name) = (node.profile.1, node.profile.0.as_str());
            if (name, version) != (self.profile.name, self.profile.version) {
                return Err(self.wrong(at, "it keeps something else than the proof does"));
            }
            let env = &self.envs[node.scope];
            let (premises, rule, lemma) = (self.certificate(at, node, env)?)
                .ok_or_else(|| self.wrong(at, "what it follows from does not fit its rule"))?;
            let statement = Statement {
                name: format!("step {at}"),
                span: self.span,
                params: env.locals.clone(),
                premises,
                goal: Goal::Equal(env.equation(&node.equation)),
            };
            let (proof, mut cost) = (self.cert(rule), None);
            let lemmas = lemma.map_or(&[][..], slice::from_ref);
            let found = prove_counted(&statement, &proof, data, program, lemmas, &mut cost);
            left = left
                .checked_sub(cost.unwrap_or(0))
                .ok_or(Rejected::Exhausted)?;
            found.map_err(|why| match why.cause() {
                Failure::Exhausted { .. } => Rejected::Exhausted,
                _ => Rejected::Step {
                    node: at,
                    why: Box::new(why),
                },
            })?;
        }
        Ok(left)
    }

    /// The premises of a step, each under a name, and the rule that gives its
    /// equation from them. `None` when they do not fit as they are written: the
    /// kernel compares no types, and takes sides that compute to the same.
    fn certificate(&self, at: usize, node: &'a Node, env: &Env) -> Result<Found<'a>, Rejected> {
        let equation = &node.equation;
        let ty = &equation.ty;
        let used = |p: usize| &self.graph.nodes[p];
        let by = |i: usize| self.cert(Rule::Fact(named(i)));
        let boxed = |i: usize| Box::new(by(i));
        let opens = matches!(node.step, Step::Pointwise(_) | Step::Cases(_));
        let premises = (node.step.premises().iter().enumerate()).map(|(i, p)| {
            let used = used(*p);
            let env = if opens { &self.envs[used.scope] } else { env };
            (named(i), env.equation(&used.equation))
        });
        let premises: Vec<_> = premises.collect();
        let (rule, fits) = match &node.step {
            Step::Compute => (Rule::Refl, true),
            Step::Flip(p) => {
                let fits = used(*p).equation.swapped() == *equation;
                (Rule::Symm(boxed(0)), fits)
            }
            Step::Chain([p, q]) => {
                let middle = premises[0].1.right.clone();
                let (p, q) = (&used(*p).equation, &used(*q).equation);
                let fits = (&p.ty, &p.left, &p.right) == (ty, &equation.left, &q.left)
                    && (&q.ty, &q.right) == (ty, &equation.right);
                (Rule::Trans(middle, boxed(0), boxed(1)), fits)
            }
            // the type of the context says what it takes and gives
            Step::Under(hole, context, _) => {
                (Rule::Cong(hole.clone(), env.view(context), boxed(0)), true)
            }
            Step::Pointwise(p) => {
                let Scope::Local { name, ty: from, .. } = &self.graph.scopes[used(*p).scope] else {
                    return Ok(None);
                };
                let fits =
                    matches!(ty, Ty::Fun(a, b) if **a == *from && **b == used(*p).equation.ty);
                (Rule::Funext(name.clone(), boxed(0)), fits)
            }
            Step::Cases(arms) => {
                let mut split = None;
                let mut proofs = Vec::with_capacity(arms.len());
                for (i, arm) in arms.iter().enumerate() {
                    let Scope::Case { local, case, .. } = &self.graph.scopes[used(*arm).scope]
                    else {
                        return Ok(None);
                    };
                    split = Some(local.clone());
                    proofs.push((case.clone(), by(i)));
                }
                let Some(split) = split else {
                    return Ok(None);
                };
                let fits = arms.iter().all(|arm| used(*arm).equation == *equation);
                (Rule::Case(split, proofs), fits)
            }
            Step::Given(name) => {
                let Some((_, fact)) = self.facts.iter().find(|(fact, _)| fact == name) else {
                    return Ok(None);
                };
                let premises = vec![(name.clone(), env.equation(fact))];
                return Ok((fact == equation).then(|| (premises, Rule::Fact(name.clone()), None)));
            }
            Step::Apply(rule) => {
                let lemma = self.rule(at, rule)?;
                let args = arguments(rule, lemma, ty, env, &|k, ty| {
                    used(rule.premises[k]).equation.ty == *ty
                });
                let args = args.map(|args| {
                    let proof = |arg| match arg {
                        Ok(value) => Arg::Value(value),
                        Err(k) => Arg::Proof(by(k)),
                    };
                    args.into_iter().map(proof).collect()
                });
                let name: Rc<str> = lemma.statement.name.as_str().into();
                return Ok(args.map(|args| (premises, Rule::Lemma(name, args), Some(lemma))));
            }
        };
        Ok(fits.then_some((premises, rule, None)))
    }

    fn cert(&self, kind: Rule) -> Cert {
        let span = self.span;
        Cert { kind, span }
    }
}

type Found<'a> = Option<(Vec<(Rc<str>, Equation)>, Rule, Option<&'a Lemma>)>;

/// The name of a premise of a step: no fact of a place is given such a one.
fn named(i: usize) -> Rc<str> {
    format!("#{i}").into()
}

/// `ty` of a rule with its type variables given.
fn instance(rule: &Application, ty: &Ty) -> Ty {
    let (params, args): (Vec<_>, Vec<_>) = rule.types.iter().cloned().unzip();
    ty.instantiate(&params, &args)
}

/// The type variables of `ty`.
fn open<'a>(ty: &'a Ty, out: &mut BTreeSet<&'a str>) {
    match ty {
        Ty::Rigid(name) => {
            out.insert(name);
        }
        Ty::Data { module, name, args } => {
            if module == CLASS {
                out.insert(name);
            }
            for arg in args {
                open(arg, out);
            }
        }
        Ty::Fun(a, b) => {
            open(a, out);
            open(b, out);
        }
        Ty::Bool | Ty::Int | Ty::Refused(_) => {}
    }
}

/// The arguments of `lemma` in the order it declares them: a value, or the
/// number of a premise. `None` when one is missing, left over or of another
/// name or type, or when it proves an equation of another type than `ty`.
fn arguments(
    rule: &Application,
    lemma: &Lemma,
    ty: &Ty,
    env: &Env,
    premise_is: &dyn Fn(usize, &Ty) -> bool,
) -> Option<Vec<Result<Term, usize>>> {
    let Goal::Equal(conclusion) = &lemma.statement.goal else {
        return None;
    };
    let statement = &lemma.statement;
    let mut variables = BTreeSet::new();
    let premises = statement.premises.iter().map(|(_, equation)| &equation.ty);
    (statement
        .params
        .iter()
        .map(|(_, ty)| ty)
        .chain(premises)
        .chain([&conclusion.ty]))
    .for_each(|ty| open(ty, &mut variables));
    if !(rule.types.iter().map(|(name, _)| name.as_str())).eq(variables) {
        return None;
    }
    let (mut values, mut premises) = (rule.values.iter(), 0..rule.premises.len());
    let args = lemma.order.iter().map(|(name, premise)| {
        if !premise {
            let (given, value) = values.next()?;
            return (**given == **name).then(|| Ok(env.view(value)));
        }
        let k = premises.next()?;
        let (_, wanted) = (statement.premises.iter()).find(|(h, _)| h == name)?;
        premise_is(k, &instance(rule, &wanted.ty)).then_some(Err(k))
    });
    let args = args.collect::<Option<Vec<_>>>()?;
    let all = values.next().is_none() && premises.next().is_none();
    (all && instance(rule, &conclusion.ty) == *ty).then_some(args)
}
