//! What a rule may use where it is applied: the facts, the definitions and the
//! locals of that place, and no others.

use std::rc::Rc;

use flick_ir::{Expr, Lit};

use super::{Place, RULES, call, colour, invalid, node, theorem, var};
use crate::ir::region::Kept;
use crate::ir::region::tests::{LIGHTS, build, local, plan};
use crate::logic::rewrite::proof::{Application, Graph, Rejected, Scope, Step};
use crate::logic::rewrite::{Evidence, Premise, Refusal, Undecided};
use crate::logic::{Arm, Equation, Failure, Goal, Lemma, Literal, Pat, Term, Ty, term};

/// `Tag` says nothing at run time, so only the instance tells two paints apart.
const PLACES: &str = "
type Tag a = | Tag

class Paint a =
  paint : Tag a -> Light -> Light

instance Paint Bool =
  let paint _ light = next light

instance Paint Light =
  let paint _ light = back light

painted : Tag Bool -> Light -> Light
let painted tag light = paint tag light

striped : Tag Light -> Light -> Light
let striped tag light = paint tag light

guarded : Bool -> Light -> Light
let guarded go light =
  if go then (if go then light else back light)
  else (if go then light else back light)

type Chain = | End | Link Light Chain
type Jobs = | Done | Job (Light -> Light) Jobs

opened : Chain -> Chain
let opened chain = match chain with
  | End -> End
  | Link light rest -> Link (back light) rest

started : Jobs -> Light
let started jobs = match jobs with
  | Done -> Red
  | Job job _ -> job Green

dropped : Light -> Light
let dropped light =
  let seen = back light
  light
";

fn places() -> String {
    format!("{LIGHTS}{PLACES}")
}

/// A rule about colours: `left = right` under `premises`.
fn rule(params: &[(&str, Ty)], premises: Vec<(Rc<str>, Equation)>, sides: [Term; 2]) -> Lemma {
    let mut rule = theorem();
    let [left, right] = sides;
    rule.order = (params.iter().map(|(x, _)| (Rc::from(*x), false)))
        .chain(premises.iter().map(|(h, _)| (h.clone(), true)))
        .collect();
    rule.statement.params = (params.iter())
        .map(|(x, ty)| (Rc::from(*x), ty.clone()))
        .collect();
    rule.statement.premises = premises;
    rule.statement.goal = Goal::Equal(Equation {
        ty: colour(),
        left,
        right,
    });
    rule
}

fn truth(value: bool) -> Literal {
    Literal(Lit::Bool(value))
}

fn bind(x: &str, value: Term, body: Term) -> Term {
    Term::Let(x.into(), Rc::new(value), Rc::new(body))
}

impl Place<'_> {
    /// A proof that applies the rule once, to `values` and the facts assumed.
    fn applied(&self, candidate: &Expr, values: &[(&str, Term)]) -> Graph {
        let names = (&self.source as &_, &self.built.lang);
        let admitted = self.source.admit(&self.taken, plan(self.assumes));
        let candidate_term = term(candidate).expect("a term");
        let stated = admitted.expect("admitted").statement(candidate_term, names);
        let (statement, _) = stated.expect("a statement");
        let facts = statement.premises.iter();
        let mut nodes: Vec<_> = facts
            .map(|(name, fact)| node(0, fact.clone(), Step::Given(name.clone())))
            .collect();
        let rule = Application {
            rule: super::ROUND.into(),
            version: 1,
            types: Vec::new(),
            values: (values.iter())
                .map(|(x, value)| ((*x).to_owned(), value.clone()))
                .collect(),
            premises: (0..nodes.len()).collect(),
        };
        nodes.push(node(0, self.equation(candidate), Step::Apply(rule)));
        Graph {
            claim: self.claim(candidate),
            registry: 1,
            scopes: vec![Scope::Given {
                locals: statement.params,
                facts: statement.premises,
            }],
            nodes,
        }
    }

    fn apply(&self, candidate: &Expr, values: &[(&str, Term)]) -> Result<(), Kept> {
        let proof = self.applied(candidate, values);
        self.prove(candidate, &proof).map(|_| ())
    }
}

/// What the checker says of a step that does not follow.
fn wrong(kept: Result<(), Kept>) -> String {
    match invalid(kept) {
        Some(Rejected::Step { why, .. }) => match *why {
            Failure::Invalid { why, .. } => why,
            why => format!("{why:?}"),
        },
        other => panic!("{other:?}"),
    }
}

/// `if p then a else b` is `a` where `p` is `true`.
fn taken_branch() -> Lemma {
    let arm = |value, body: &str| Arm {
        pat: Pat::Lit(truth(value)),
        body: var(body),
    };
    let choice = Term::Match(
        Rc::new(var("p")),
        vec![arm(true, "a"), arm(false, "b")].into(),
    );
    let yes = Equation {
        ty: Ty::Bool,
        left: var("p"),
        right: Term::Lit(truth(true)),
    };
    rule(
        &[("p", Ty::Bool), ("a", colour()), ("b", colour())],
        vec![("yes".into(), yes)],
        [choice, var("a")],
    )
}

#[test]
fn a_fact_is_used_in_its_branch_and_not_outside() {
    let source = places();
    let built = build(&source);
    let values = [
        ("p", var("go")),
        ("a", var("light")),
        ("b", call("back", var("light"))),
    ];
    let place = |path| {
        let mut at = Place::at(&built, ("guarded", path));
        at.lemma = taken_branch();
        at.assumes = &["branch 1"];
        at
    };
    let inside = place(&[0, 1]);
    let same = local(&inside.taken, "light");
    assert_eq!(inside.apply(&same, &values), Ok(()));
    let mut proof = inside.applied(&same, &values);

    // the same code in the other branch, where the fact is `go = false`
    let other = place(&[0, 2]);
    assert!(!wrong(other.apply(&same, &values)).is_empty());
    assert_eq!(
        invalid(other.prove(&same, &proof)),
        Some(Rejected::Question("the claim"))
    );
    proof.claim = other.claim(&same);
    assert_eq!(
        invalid(other.prove(&same, &proof)),
        Some(Rejected::Question("the facts"))
    );

    // and around both branches, where there is none
    let around = place(&[0]);
    let refused = around.offer(&same, Evidence::EveryCase, RULES).err();
    let name = "branch 1".to_owned();
    assert_eq!(
        refused,
        Some(Kept::Undecided(Undecided::Refused(Refusal::Assumption {
            name
        })))
    );
}

/// A type inside itself is looked at once.
#[test]
fn a_chain_of_colours_holds_no_function_and_a_chain_of_jobs_does() {
    let source = places();
    let built = build(&source);
    let source = built.source();
    let admit = |function| {
        let taken = source.lights((function, &[0])).expect("a region");
        source.admit(&taken, plan(&[])).err()
    };
    assert_eq!(admit("opened"), None);
    let local = "jobs".to_owned();
    assert_eq!(admit("started"), Some(Refusal::Unknown { local }));
}

/// `paint` of the instance for `Bool` is `next`.
#[test]
fn a_rule_about_one_instance_is_not_about_another() {
    let source = places();
    let built = build(&source);
    let place = |function| {
        let mut at = Place::at(&built, (function, &[0]));
        let tag = |of: Ty| Ty::Data {
            module: "Lights".into(),
            name: "Tag".into(),
            args: vec![of],
        };
        let painted = built.source();
        let painted = painted.lights(("painted", &[0])).expect("a region");
        let region = term(painted.region().body).expect("a term");
        let Term::App(paint, _) = &region else {
            panic!("a call");
        };
        let Term::App(paint, _) = &**paint else {
            panic!("a call");
        };
        assert!(matches!(&**paint, Term::Def(_)));
        let both = Term::App(paint.clone(), Rc::new(var("t")));
        let both = Term::App(Rc::new(both), Rc::new(var("x")));
        at.lemma = rule(
            &[("t", tag(Ty::Rigid("a".into()))), ("x", colour())],
            Vec::new(),
            [both, call("next", var("x"))],
        );
        at
    };
    let values = [("t", var("tag")), ("x", var("light"))];
    let prove = |at: &Place, of: Ty| {
        let next = at.next_light();
        let mut proof = at.applied(&next, &values);
        let Step::Apply(rule) = &mut proof.nodes[0].step else {
            panic!("a rule");
        };
        rule.types = vec![("a".into(), of)];
        at.prove(&next, &proof).map(|_| ())
    };
    assert_eq!(prove(&place("painted"), Ty::Bool), Ok(()));
    let other = wrong(prove(&place("striped"), colour()));
    assert!(other.contains("paint"), "{other}");

    // and no candidate may take the other instance
    let at = place("painted");
    let striped = at.source.lights(("striped", &[0])).expect("a region");
    let swapped = at.offer(striped.region().body, Evidence::EveryCase, RULES);
    assert!(matches!(swapped, Err(Kept::Different(_))), "{swapped:?}");
}

impl Place<'_> {
    /// `next light`, as it is written in `turn`.
    fn next_light(&self) -> Expr {
        let turn = self.source.lights(("turn", &[0, 1])).expect("a region");
        turn.region().body.clone()
    }
}

#[test]
fn what_may_not_end_is_not_dropped_whatever_the_rule_says() {
    let source = places();
    let built = build(&source);
    let mut at = Place::at(&built, ("dropped", &[0]));
    at.lemma = rule(
        &[("a", colour()), ("b", colour())],
        Vec::new(),
        [bind("seen", var("a"), var("b")), var("b")],
    );
    at.premises = &[Premise::Total("a")];
    let same = local(&at.taken, "light");
    let values = |a| [("a", a), ("b", var("light"))];
    assert_eq!(at.apply(&same, &values(call("back", var("light")))), Ok(()));
    // the kernel finds no difference, and the region does not drop this
    let why = wrong(at.apply(&same, &values(var("light"))));
    assert!(why.contains("is not written as"), "{why}");

    // `spin light` in the candidate, and then in a step alone
    let looped = at.source.lights(("looped", &[0, 1])).expect("a region");
    let spin = looped.region().body.clone();
    let ends = |kept: Result<_, Kept>| match kept.map(|_| ()) {
        Err(Kept::Undecided(Undecided::Refused(Refusal::Outside(refused)))) => refused.why,
        other => panic!("{other:?}"),
    };
    let why = ends(at.offer(&spin, Evidence::EveryCase, RULES));
    assert!(why.contains("names itself"), "{why}");
    let why = wrong(at.apply(&same, &values(call("spin", var("light")))));
    assert!(why.contains("names itself"), "{why}");
}

#[test]
fn a_variable_is_given_and_is_what_its_rule_asks_for() {
    let source = places();
    let built = build(&source);
    let mut at = Place::at(&built, ("turn", &[0]));
    at.lemma = rule(
        &[("x", colour())],
        Vec::new(),
        [call("back", call("next", var("x"))), var("x")],
    );
    let same = local(&at.taken, "light");
    let light_is = |value| [("x", value)];
    at.premises = &[Premise::Value("x")];
    assert_eq!(at.apply(&same, &light_is(var("light"))), Ok(()));
    at.premises = &[Premise::Exact("x")];
    let why = wrong(at.apply(&same, &light_is(var("light"))));
    assert!(why.contains("is not a definition"), "{why}");

    // no value for `x`, and one that the place does not bind
    at.premises = &[Premise::Value("x")];
    assert!(wrong(at.apply(&same, &[])).contains("does not fit its rule"));
    let mut unbound = at.applied(&same, &light_is(var("other")));
    assert!(unbound.encode().is_err());
    if let Scope::Given { locals, .. } = &mut unbound.scopes[0] {
        locals.push(("other".into(), colour()));
    }
    let more = at.prove(&same, &unbound).map(|_| ());
    assert_eq!(invalid(more), Some(Rejected::Question("the locals")));
}
