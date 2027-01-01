//! A proof for what a pass of the optimizer has done to a region.
//!
//! The pass does not say what it did. Here each rule is tried on the two sides,
//! and the checker looks at the result like at any other proof. So a mistake
//! here loses a proof and accepts nothing.

use std::collections::BTreeSet;
use std::rc::Rc;

use super::decide::{Asked, Undecided};
use super::proof::{Application, Graph, Node, Proof, Scope, Step};
use super::registry::Variant;
use super::rules::{
    CALL_AS_LET, CALL_OF_VALUE, DEFINITION, LET_IN_LET, LET_OF_LOCAL, LET_OF_VALUE, LET_UNUSED,
};
use super::typed::Typing;
use super::{Admission, LangTypes, Refusal, admit_definitions};
use crate::logic::eval::STEPS;
use crate::logic::{Admitted, Data, Equation, Goal, Program, Statement, Term, Ty};

/// A term for each variable of a rule.
type Values = Vec<(&'static str, Term)>;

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
            let values = values(name, &goal.left, &defs)?;
            let rule = &theorem.lemma.statement;
            let types = types(rule, &values, (&statement, &defs), &mut data, names)?;
            let facts = facts(rule, &values, &types)?;
            let mut nodes: Vec<_> = (facts.into_iter())
                .map(|fact| self.node(fact, Step::Compute))
                .collect();
            let rule = Application {
                rule: name.clone(),
                version: *version,
                types,
                values: (values.into_iter())
                    .map(|(x, value)| (x.to_owned(), value))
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

/// What stands for the variables of the rule `name` where `t` is its left side.
fn values(name: &str, t: &Term, defs: &Admitted) -> Option<Values> {
    let lam = |x: &Rc<str>, body: &Rc<Term>| Term::Lam(x.clone(), body.clone());
    let is = |variants: &[Variant]| variants.iter().any(|v| v.name == name);
    match t {
        Term::App(f, a) if is(&[CALL_OF_VALUE, CALL_AS_LET]) => match &**f {
            Term::Lam(..) => Some(vec![("f", (**f).clone()), ("v", (**a).clone())]),
            _ => None,
        },
        Term::Let(x, v, e) if is(&[LET_OF_VALUE, LET_OF_LOCAL]) => {
            Some(vec![("f", lam(x, e)), ("v", (**v).clone())])
        }
        Term::Let(_, v, e) if is(&[LET_UNUSED]) => {
            Some(vec![("e", (**e).clone()), ("v", (**v).clone())])
        }
        Term::Let(outer, inner, e) if is(&[LET_IN_LET]) => match &**inner {
            Term::Let(x, v, body) => Some(vec![
                ("f", lam(outer, e)),
                ("g", lam(x, body)),
                ("v", (**v).clone()),
            ]),
            _ => None,
        },
        Term::App(..) => {
            let arity = 1 + DEFINITION.iter().position(|variant| variant.name == name)?;
            let (mut callee, mut arguments) = (t, Vec::new());
            while let Term::App(f, a) = callee {
                arguments.push((**a).clone());
                callee = f;
            }
            let Term::Def(def) = callee else {
                return None;
            };
            let body = defs.body(def).filter(|_| arguments.len() == arity)?;
            let given = ["v1", "v2", "v3"]
                .into_iter()
                .zip(arguments.into_iter().rev());
            let both = [("f", callee.clone()), ("g", body.clone())];
            Some(both.into_iter().chain(given).collect())
        }
        _ => None,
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
    let given = |x: &str| values.iter().find(|(name, _)| *name == x);
    let terms = (rule.params.iter()).map(|(x, ty)| Some((&given(x)?.1, ty)));
    let (Goal::Equal(says), Goal::Equal(goal)) = (&rule.goal, &place.goal) else {
        return None;
    };
    let mut typing = Typing::new(data, names, STEPS);
    typing.define(defs).ok()?;
    let found = typing.choose(
        &open,
        &terms.collect::<Option<Vec<_>>>()?,
        (&says.ty, &goal.ty),
        &place.params,
    );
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
fn facts(rule: &Statement, values: &Values, types: &[(String, Ty)]) -> Option<Vec<Equation>> {
    let (params, args): (Vec<_>, Vec<_>) = types.iter().cloned().unzip();
    let side = |t: &Term| match t {
        Term::Var(x) => (values.iter()).find_map(|(name, t)| (**x == **name).then(|| t.clone())),
        _ => None,
    };
    (rule.premises.iter())
        .map(|(_, fact)| {
            Some(Equation {
                ty: fact.ty.instantiate(&params, &args),
                left: side(&fact.left)?,
                right: side(&fact.right)?,
            })
        })
        .collect()
}
