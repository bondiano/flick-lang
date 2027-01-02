//! A proof for what a pass of the optimizer has done to a region.
//!
//! The pass does not say what it did. Here each rule is tried on the two sides,
//! and the checker looks at the result like at any other proof. So a mistake
//! here loses a proof and accepts nothing.

use std::collections::BTreeSet;
use std::rc::Rc;
use std::slice;

use super::decide::{Asked, Undecided};
use super::proof::{Application, Graph, Node, Proof, Scope, Step};
use super::typed::Typing;
use super::written::form;
use super::{Admission, LangTypes, Refusal, admit_definitions};
use crate::logic::eval::STEPS;
use crate::logic::term::binders;
use crate::logic::{Admitted, Data, Equation, Goal, Program, Statement, Term, Ty};

/// A term for each variable of a rule that was found so far.
type Values = Vec<(Rc<str>, Term)>;

impl Admission {
    /// A proof of one step that `candidate` has the value of the region: the
    /// first rule of the task that says it, or else that both compute to the
    /// same. It may be wrong.
    ///
    /// # Errors
    ///
    /// When `candidate` is outside what may be asked, or a proof about it is
    /// longer than one may be.
    pub fn certify(
        &self,
        candidate: Term,
        asked: &Asked<'_>,
        names: (&dyn Program, &LangTypes),
    ) -> Result<Proof, Undecided> {
        let statement = self.statement(candidate, names);
        let (statement, mut data) = statement.map_err(Undecided::Refused)?;
        let Goal::Equal(goal) = &statement.goal else {
            unreachable!("a region is equal to its candidate");
        };
        let defs = admit_definitions(&[&goal.left, &goal.right], names.0, self.span)
            .map_err(|refused| Undecided::Refused(Refusal::Outside(refused)))?;
        let by_rule = (asked.rules.iter()).find_map(|(name, version)| {
            let theorem = asked.theorem(name, *version)?;
            let rule = &theorem.lemma.statement;
            let values = values(rule, &goal.left, &defs)?;
            let types = types(rule, &values, (&statement, &defs), &mut data, names)?;
            let facts = facts(rule, &values, &types);
            let mut nodes: Vec<_> = (facts.into_iter())
                .map(|fact| self.node(fact, Step::Compute))
                .collect();
            let rule = Application {
                rule: name.clone(),
                version: *version,
                types,
                values: (values.into_iter())
                    .map(|(x, value)| (x.to_string(), value))
                    .collect(),
                premises: (0..nodes.len()).collect(),
            };
            nodes.push(self.node(goal.clone(), Step::Apply(rule.clone())));
            let graph = graph(&statement, asked, nodes);
            let last = graph.nodes.last()?;
            (theorem.applies(&rule, (&graph, last), &data).is_ok()).then_some(())?;
            written(&graph)
        });
        let computed = || {
            let node = self.node(goal.clone(), Step::Compute);
            written(&graph(&statement, asked, vec![node]))
        };
        (by_rule.or_else(computed)).ok_or(Undecided::Exhausted)
    }

    fn node(&self, equation: Equation, step: Step) -> Node {
        Node {
            scope: 0,
            profile: (self.profile.name.to_owned(), self.profile.version),
            equation,
            step,
        }
    }
}

fn graph(statement: &Statement, asked: &Asked, nodes: Vec<Node>) -> Graph {
    Graph {
        claim: asked.claim,
        registry: asked.registry,
        scopes: vec![Scope::Given {
            locals: statement.params.clone(),
            facts: statement.premises.clone(),
        }],
        nodes,
    }
}

fn written(graph: &Graph) -> Option<Proof> {
    Proof::decode(&graph.encode().ok()?).ok()
}

/// What stands for the variables of `rule` where `t` is its left side, in the
/// order that it declares them.
fn values(rule: &Statement, t: &Term, defs: &Admitted) -> Option<Values> {
    let Goal::Equal(goal) = &rule.goal else {
        return None;
    };
    let mut found = Values::new();
    let read = |side: &Term, t: &Term, found: &mut Values| {
        let mut reading = Reading {
            rule,
            bound: Vec::new(),
            found,
        };
        reading.fits(side, t).then_some(())
    };
    read(&goal.left, t, &mut found)?;
    // a premise says what the definition is that the rule is about
    for (_, fact) in &rule.premises {
        let Term::Def(def) = given(&fact.left, &found) else {
            return None;
        };
        read(&fact.right, defs.body(&def)?, &mut found)?;
    }
    let in_order = rule.params.iter().map(|(x, _)| {
        let found = found.iter().find(|(name, _)| name == x);
        found.cloned()
    });
    in_order.collect()
}

/// `side`, or what stands for it when it is a variable of the rule.
fn given(side: &Term, values: &Values) -> Term {
    let found = match side {
        Term::Var(x) => values.iter().find(|(name, _)| name == x),
        _ => None,
    };
    found.map_or(side, |(_, value)| value).clone()
}

/// Looks for the variables of a rule in a term that is written like one side.
struct Reading<'a> {
    rule: &'a Statement,
    /// The names that both have bound: that of the rule, and that of the term.
    bound: Vec<(Rc<str>, Rc<str>)>,
    found: &'a mut Values,
}

impl Reading<'_> {
    /// Whether `t` has the form of `side`. That a variable stands for one term
    /// wherever it is used is left to the checker.
    #[expect(
        clippy::many_single_char_names,
        reason = "each form has the same letters on both sides"
    )]
    fn fits(&mut self, side: &Term, t: &Term) -> bool {
        if let Some((variable, names)) = self.variable(side) {
            if !self.found.iter().any(|(x, _)| *x == variable) {
                let value = (names.into_iter())
                    .rfold(t.clone(), |body, name| Term::Lam(name, Rc::new(body)));
                self.found.push((variable, value));
            }
            return true;
        }
        match (side, t) {
            (Term::Var(x), Term::Var(y)) => (self.bound.iter()).any(|(a, b)| (a, b) == (x, y)),
            (Term::Lam(x, side), Term::Lam(y, t)) => {
                self.under((slice::from_ref(x), side), (slice::from_ref(y), t))
            }
            (Term::App(f, a), Term::App(g, b)) => self.fits(f, g) && self.fits(a, b),
            (Term::Let(x, v, side), Term::Let(y, w, t)) => {
                self.fits(v, w) && self.under((slice::from_ref(x), side), (slice::from_ref(y), t))
            }
            (Term::Match(side, arms), Term::Match(t, others)) => {
                self.fits(side, t)
                    && arms.len() == others.len()
                    && arms.iter().zip(others.iter()).all(|(arm, other)| {
                        let (xs, ys) = (binders(&arm.pat), binders(&other.pat));
                        form(&arm.pat, &other.pat)
                            && self.under((&xs, &arm.body), (&ys, &other.body))
                    })
            }
            _ => side == t,
        }
    }

    fn under(&mut self, (xs, side): (&[Rc<str>], &Term), (ys, t): (&[Rc<str>], &Term)) -> bool {
        let mark = self.bound.len();
        (self.bound).extend(xs.iter().cloned().zip(ys.iter().cloned()));
        let fits = self.fits(side, t);
        self.bound.truncate(mark);
        fits
    }

    /// The variable of the rule that `side` is, or calls with names that are
    /// bound around it, and what the term calls these.
    fn variable(&self, side: &Term) -> Option<(Rc<str>, Vec<Rc<str>>)> {
        let (mut callee, mut names) = (side, Vec::new());
        while let Term::App(f, a) = callee {
            let Term::Var(x) = &**a else { return None };
            let (_, name) = self.bound.iter().rfind(|(bound, _)| bound == x)?;
            names.insert(0, name.clone());
            callee = f;
        }
        let Term::Var(x) = callee else { return None };
        let is_bound = self.bound.iter().any(|(bound, _)| bound == x);
        let is_declared = self.rule.params.iter().any(|(name, _)| name == x);
        (is_declared && !is_bound).then(|| (x.clone(), names))
    }
}

/// A type for each type variable of a rule, in the order of their names, for
/// which `values` and the goal have the types that it says.
fn types(
    rule: &Statement,
    values: &Values,
    (place, defs): (&Statement, &Admitted),
    data: &mut Data,
    names: (&dyn Program, &LangTypes),
) -> Option<Vec<(String, Ty)>> {
    let mut open = BTreeSet::new();
    (rule.params.iter()).for_each(|(_, ty)| variables(ty, &mut open));
    let open: Vec<_> = open.into_iter().collect();
    let terms: Vec<_> = (values.iter().zip(&rule.params))
        .map(|((_, value), (_, ty))| (value, ty))
        .collect();
    let (Goal::Equal(says), Goal::Equal(goal)) = (&rule.goal, &place.goal) else {
        return None;
    };
    let mut typing = Typing::new(data, names, STEPS);
    typing.define(defs).ok()?;
    let found = typing.choose(&open, &terms, (&says.ty, &goal.ty), &place.params);
    Some(open.into_iter().zip(found.ok()?).collect())
}

fn variables(ty: &Ty, out: &mut BTreeSet<String>) {
    match ty {
        Ty::Rigid(name) => {
            out.insert(name.clone());
        }
        Ty::Data { args, .. } => args.iter().for_each(|arg| variables(arg, out)),
        Ty::Fun(a, b) => {
            variables(a, out);
            variables(b, out);
        }
        Ty::Bool | Ty::Int | Ty::Refused(_) => {}
    }
}

/// The premises of a rule about its variables, with `values` in them.
fn facts(rule: &Statement, values: &Values, types: &[(String, Ty)]) -> Vec<Equation> {
    let (params, args): (Vec<_>, Vec<_>) = types.iter().cloned().unzip();
    (rule.premises.iter())
        .map(|(_, fact)| Equation {
            ty: fact.ty.instantiate(&params, &args),
            left: given(&fact.left, values),
            right: given(&fact.right, values),
        })
        .collect()
}
