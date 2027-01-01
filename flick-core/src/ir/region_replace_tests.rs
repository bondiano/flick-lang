//! From a task and an offer to the new program, or to a reason and the old one.

use std::collections::BTreeMap;
use std::rc::Rc;

use flick_ir::{Expr, Module};

use super::{Built, LIGHTS, TURN, build, build_all, light, local, problems};
use crate::ir::identity::{
    ActionKey, ArtifactHash, FactHash, Obligation, RewriteClaim, RewriteMode, RewritePolicy,
    RewriteTarget, RewriteTask, SemanticProfile,
};
use crate::ir::region::{Kept, Offer, Source, Stale, Taken};
use crate::logic::rewrite::proof::{Application, Graph, Node, Proof, Rejected, Scope, Step};
use crate::logic::rewrite::registry::{Change, Mode, Permit, REGISTRY, Registry, Variant};
use crate::logic::rewrite::{Basis, Evidence, PURE_VALUE, Premise, Rulebook, Theorem, Undecided};
use crate::logic::{Ctor, Def, Equation, Failure, Goal, Lemma, Pat, Statement, Term, Ty, term};

#[path = "region_premise_tests.rs"]
mod premise;

const ROUND: &str = "RW-T01/round";

const RULES: Registry = Registry::of(&[Change::Admit(
    Variant {
        name: ROUND,
        version: 1,
        profile: &PURE_VALUE,
    },
    Mode::Local,
)]);

fn colour() -> Ty {
    Ty::Data {
        module: "Lights".into(),
        name: "Light".into(),
        args: Vec::new(),
    }
}

fn function(name: &str) -> Term {
    Term::Def(Rc::new(Def::Value {
        module: "Lights".into(),
        name: name.into(),
    }))
}

fn call(f: &str, a: Term) -> Term {
    Term::App(Rc::new(function(f)), Rc::new(a))
}

fn var(x: &str) -> Term {
    Term::Var(x.into())
}

fn policy(name: &str) -> RewritePolicy {
    RewritePolicy {
        name: name.into(),
        version: 1,
        bounds: BTreeMap::new(),
    }
}

fn task(taken: &Taken) -> RewriteTask {
    RewriteTask {
        semantics: SemanticProfile::current(),
        mode: RewriteMode::Optimize,
        profile: (PURE_VALUE.name.into(), PURE_VALUE.version),
        obligation: Obligation::Equal,
        place: taken.place().clone(),
        region: taken.term().clone(),
        interfaces: taken.interfaces(),
        registry: 1,
        rules: BTreeMap::from([(ROUND.into(), 1)]),
        grammar: policy("terms"),
        feasibility: policy("smaller"),
        budget: BTreeMap::new(),
        target: RewriteTarget {
            backend: "flick/js".into(),
            component: ArtifactHash::from_payload(b"component"),
            environment: "js/node".into(),
            profile: "release".into(),
            options: BTreeMap::new(),
        },
    }
}

/// `back (next x) = x`, for every light.
fn theorem() -> Lemma {
    Lemma {
        statement: Statement {
            name: "round".into(),
            span: build(LIGHTS).program.modules[0].items[0].span,
            params: vec![("x".into(), colour())],
            premises: Vec::new(),
            goal: Goal::Equal(Equation {
                ty: colour(),
                left: call("back", call("next", var("x"))),
                right: var("x"),
            }),
        },
        order: vec![("x".into(), false)],
    }
}

/// A region with the task to replace it, and the one rule that there is.
struct Place<'a> {
    built: &'a Built,
    source: Source<'a>,
    taken: Taken<'a>,
    task: RewriteTask,
    lemma: Lemma,
    premises: &'static [Premise],
    assumes: &'static [&'static str],
}

impl<'a> Place<'a> {
    fn new(built: &'a Built) -> Self {
        Self::at(built, TURN)
    }

    fn at(built: &'a Built, place: (&'a str, &[u32])) -> Self {
        let source = built.source();
        let taken = source.lights(place).expect("a region");
        let task = task(&taken);
        Self {
            built,
            source,
            taken,
            task,
            lemma: theorem(),
            premises: &[],
            assumes: &[],
        }
    }

    fn claim(&self, candidate: &Expr) -> ActionKey {
        let claim = RewriteClaim {
            task: self.task.hash().expect("a digest"),
            candidate: (self.source)
                .candidate(&self.taken, candidate)
                .expect("an address"),
        };
        claim.key().expect("a digest")
    }

    /// The equation of the region and `candidate`.
    fn equation(&self, candidate: &Expr) -> Equation {
        Equation {
            ty: colour(),
            left: term(self.taken.region().body).expect("a term"),
            right: term(candidate).expect("a term"),
        }
    }

    /// A proof by the three colours.
    fn by_colour(&self, candidate: &Expr) -> Graph {
        let given = Scope::Given {
            locals: vec![("light".into(), colour())],
            facts: Vec::new(),
        };
        let case = |name: &str| {
            let constructor = Ctor {
                module: "Lights".into(),
                ty: "Light".into(),
                name: name.into(),
                arity: 0,
            };
            Scope::Case {
                outer: 0,
                local: "light".into(),
                case: Pat::Con(Rc::new(constructor), Vec::new()),
            }
        };
        let equation = self.equation(candidate);
        let compute = |scope| node(scope, equation.clone(), Step::Compute);
        Graph {
            claim: self.claim(candidate),
            registry: 1,
            scopes: vec![given, case("Red"), case("Green"), case("Blue")],
            nodes: vec![
                compute(1),
                compute(2),
                compute(3),
                node(0, equation.clone(), Step::Cases(vec![0, 1, 2])),
            ],
        }
    }

    /// A proof by one rule.
    fn by_rule(&self, candidate: &Expr) -> Graph {
        let rule = Step::Apply(Application {
            rule: ROUND.into(),
            version: 1,
            types: Vec::new(),
            values: vec![("x".into(), var("light"))],
            premises: Vec::new(),
        });
        let mut graph = self.by_colour(candidate);
        graph.scopes.truncate(1);
        graph.nodes = vec![node(0, self.equation(candidate), rule)];
        graph
    }

    fn offer(
        &self,
        candidate: &Expr,
        evidence: Evidence<'_>,
        registry: Registry,
    ) -> Result<(Module, Basis), Kept> {
        let offer = Offer {
            candidate,
            assumes: self.assumes,
            evidence,
        };
        let round = Theorem {
            lemma: &self.lemma,
            premises: self.premises,
        };
        let theorem = |permit: &Permit| (permit.variant().name == ROUND).then_some(round);
        let book = Rulebook {
            registry,
            theorem: &theorem,
        };
        (self.source).replace(&self.taken, &self.task, &offer, book)
    }

    fn prove(&self, candidate: &Expr, graph: &Graph) -> Result<Basis, Kept> {
        self.prove_with(candidate, graph, RULES)
    }

    fn prove_with(
        &self,
        candidate: &Expr,
        graph: &Graph,
        registry: Registry,
    ) -> Result<Basis, Kept> {
        let bytes = graph.encode().expect("well formed");
        let proof = Proof::decode(&bytes).expect("well formed");
        let (module, basis) = self.offer(candidate, Evidence::Proof(&proof), registry)?;
        assert_eq!(problems(self.built, module), Vec::<String>::new());
        Ok(basis)
    }
}

fn node(scope: usize, equation: Equation, step: Step) -> Node {
    Node {
        scope,
        profile: (PURE_VALUE.name.into(), PURE_VALUE.version),
        equation,
        step,
    }
}

fn invalid<T>(kept: Result<T, Kept>) -> Option<Rejected> {
    match kept {
        Err(Kept::Undecided(Undecided::Invalid(why))) => Some(why),
        _ => None,
    }
}

#[test]
fn a_replacement_is_proved_from_its_region_to_the_new_program() {
    let built = build(LIGHTS);
    let at = Place::new(&built);
    let same = local(&at.taken, "light");
    assert_eq!(at.prove(&same, &at.by_colour(&same)), Ok(Basis::Kernel));
    assert_eq!(at.prove(&same, &at.by_rule(&same)), Ok(Basis::Kernel));
    let cases = at.offer(&same, Evidence::EveryCase, REGISTRY);
    assert_eq!(cases.map(|(_, basis)| basis), Ok(Basis::Cases(3)));
}

#[test]
fn a_proof_of_something_else_changes_nothing() {
    let built = build(LIGHTS);
    let at = Place::new(&built);
    let (same, red) = (local(&at.taken, "light"), light(&at.taken, &built, "Red"));

    // a true proof, offered for another end
    let forged = at.prove(&red, &at.by_colour(&same));
    assert_eq!(invalid(forged), Some(Rejected::Question("the claim")));
    let mut ends = at.by_colour(&same);
    ends.claim = at.claim(&red);
    let forged = at.prove(&red, &ends);
    assert_eq!(invalid(forged), Some(Rejected::Question("the equation")));
    // the right ends, and steps that do not lead there
    let forged = at.prove(&red, &at.by_colour(&red));
    assert!(matches!(invalid(forged), Some(Rejected::Step { .. })));

    // `a = b` is no step to `b = a` unless it says so
    let mut turned = at.by_rule(&same);
    let Equation { ty, left, right } = turned.nodes[0].equation.clone();
    turned.nodes[0].equation = Equation {
        ty,
        left: right,
        right: left,
    };
    turned
        .nodes
        .push(node(0, at.equation(&same), Step::Flip(0)));
    let forged = at.prove(&same, &turned);
    assert!(matches!(
        invalid(forged),
        Some(Rejected::Step { node: 0, .. })
    ));

    // a step that keeps less is no premise of one that keeps more
    let mut weaker = at.by_colour(&same);
    weaker.nodes[1].profile = ("what-may-result".into(), 1);
    let forged = at.prove(&same, &weaker);
    assert!(matches!(invalid(forged), Some(Rejected::Step { .. })));
}

#[test]
fn a_rule_is_applied_where_the_task_and_the_registry_allow_it() {
    const REVOKED: Registry = Registry::of(&[
        Change::Admit(
            Variant {
                name: ROUND,
                version: 1,
                profile: &PURE_VALUE,
            },
            Mode::Local,
        ),
        Change::Revoke {
            name: ROUND,
            version: 1,
            why: "a test",
        },
    ]);
    let built = build(LIGHTS);
    let mut at = Place::new(&built);
    let same = local(&at.taken, "light");
    let denied = |kept| match invalid(kept) {
        Some(Rejected::Step { why, .. }) => match *why {
            Failure::Invalid { why, .. } => why.contains("may not apply"),
            _ => false,
        },
        _ => false,
    };
    // made with the first registry, and looked at with the second
    assert!(denied(at.prove_with(&same, &at.by_rule(&same), REVOKED)));
    at.task.rules.clear();
    assert!(denied(at.prove(&same, &at.by_rule(&same))));
    at.task.rules.insert(ROUND.into(), 2);
    assert!(denied(at.prove(&same, &at.by_rule(&same))));
    at.task.registry = 2;
    let other = at.prove(&same, &at.by_rule(&same));
    assert_eq!(invalid(other), Some(Rejected::Question("the registry")));
}

#[test]
fn a_difference_has_a_witness() {
    let built = build(LIGHTS);
    let at = Place::new(&built);
    let red = light(&at.taken, &built, "Red");
    let Err(Kept::Different(found)) = at.offer(&red, Evidence::EveryCase, REGISTRY) else {
        panic!("a difference");
    };
    let green = term(&light(&at.taken, &built, "Green")).expect("a term");
    assert_eq!(found.locals, [("light".into(), green)]);
}

#[test]
fn a_task_is_about_one_region_of_one_program() {
    let built = build(LIGHTS);
    let mut at = Place::new(&built);
    let same = local(&at.taken, "light");
    let try_it = |at: &Place| at.offer(&same, Evidence::EveryCase, REGISTRY).err();
    let task = at.task.clone();
    at.task.interfaces = FactHash::from_payload(b"another");
    assert_eq!(try_it(&at), Some(Kept::Task("the declarations")));
    at.task = task.clone();
    at.task.place.path = vec![0, 1];
    assert_eq!(try_it(&at), Some(Kept::Task("the region")));
    at.task = task.clone();
    at.task.semantics.interface += 1;
    assert_eq!(
        try_it(&at),
        Some(Kept::Task("the version of the semantics"))
    );
    at.task = task.clone();
    at.task.obligation = Obligation::Meets(FactHash::from_payload(b"a contract"));
    let unsupported = |kept| matches!(kept, Some(Kept::Undecided(Undecided::Unsupported(_))));
    assert!(unsupported(try_it(&at)));
    at.task = task;
    assert_eq!(try_it(&at), None);

    // the program has changed since the region was taken
    let edited = build(&LIGHTS.replacen("back (next light)", "next (back light)", 1));
    at.source = edited.source();
    assert_eq!(try_it(&at), Some(Kept::Stale(Stale::Region)));
}

/// A colour as it is has the value of `turn light`, and so has every call of a
/// function that gives `turn light`. With such a call in it, `turn` never ends.
#[test]
fn a_new_part_does_not_reach_the_function_that_it_stands_in() {
    let source = format!(
        "{LIGHTS}
same : Light -> Light
let same light = turn light

twice : Light -> Light
let twice light = same light

class Turns a =
  turned : a -> a

instance Turns Light =
  let turned light = same light

method : Light -> Light
let method light = turned light
"
    );
    let built = build(&source);
    let at = Place::new(&built);
    for calls in ["same", "twice", "method"] {
        let candidate = at.source.lights((calls, &[0])).expect("a region");
        let found = at.offer(candidate.region().body, Evidence::EveryCase, REGISTRY);
        assert_eq!(found.err(), Some(Kept::Stale(Stale::Recursive)), "{calls}");
    }
    // the other way round there is an end
    let at = Place::at(&built, ("twice", &[0]));
    let candidate = at.source.lights(("same", &[0])).expect("a region");
    let found = at.offer(candidate.region().body, Evidence::EveryCase, REGISTRY);
    assert_eq!(found.map(|(_, basis)| basis), Ok(Basis::Cases(3)));
}

/// A module starts after all that it imports.
#[test]
fn a_new_part_names_no_module_that_needs_its_own() {
    let main = "\
module Main exposing (..)

import Lights exposing (Light(..))

same : Light -> Light
let same light = light

again : Light -> Light
let again light = same light
";
    let built = build_all(&[("src/Lights.fl", LIGHTS), ("src/Main.fl", main)]);
    let at = Place::new(&built);
    let candidate = at.source.take("Main", "again", &[0]).expect("a region");
    let found = at.offer(candidate.region().body, Evidence::EveryCase, REGISTRY);
    assert_eq!(found.err(), Some(Kept::Stale(Stale::Cycle)));
}
