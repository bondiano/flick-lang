//! What the optimizer does to bindings and calls has a proof that names the
//! rule, and what the rule does not allow has none.

use flick_backend_support::Known;
use flick_backend_support::opt::simplify;
use flick_ir::{Expr, Module};

use super::{Place, build, colour, invalid, problems};
use crate::ir::region::tests::{LIGHTS, local};
use crate::ir::region::{Kept, Offer};
use crate::logic::rewrite::proof::{Application, Graph, Proof, Rejected, Step};
use crate::logic::rewrite::registry::REGISTRY;
use crate::logic::rewrite::{Basis, Evidence, Rulebook, Rules, Undecided};

use crate::logic::{Failure, TUPLES, Term, Ty};

#[path = "region_data_tests.rs"]
mod data;
#[path = "region_numbers_tests.rs"]
mod numbers;

/// A function for each rule, and after it the same with the rule applied.
const PLACES: &str = "
called : Light -> Light
let called light = (fun it -> back (next it)) light

called_after : Light -> Light
let called_after light = back (next light)

strict : Light -> (Light, Light)
let strict light = (fun it -> (it, it)) (back light)

strict_after : Light -> (Light, Light)
let strict_after light =
  let it = back light
  (it, it)

strict_twice : Light -> (Light, Light)
let strict_twice light = (back light, back light)

constant : Light -> (Light, Light)
let constant light =
  let red = Red
  (red, light)

constant_after : Light -> (Light, Light)
let constant_after light = (Red, light)

alias : Light -> (Light, Light)
let alias light =
  let it = light
  (it, it)

alias_after : Light -> (Light, Light)
let alias_after light = (light, light)

unused : Light -> Light
let unused light =
  let it = back light
  light

unused_after : Light -> Light
let unused_after light = light

nested : Light -> Light -> (Light, Light)
let nested light other =
  let pair =
    let it = back light
    (it, it)
  (first pair, other)

nested_after : Light -> Light -> (Light, Light)
let nested_after light other =
  let it = back light
  let pair = (it, it)
  (first pair, other)

nested_caught : Light -> Light -> (Light, Light)
let nested_caught light other =
  let other = back light
  let pair = (other, other)
  (first pair, other)

diverging : Light -> Light
let diverging light =
  let it = spin light
  light

one : Light -> Light
let one light = turn (next light)

one_after : Light -> Light
let one_after light =
  let it = next light
  back (next it)

one_wrong : Light -> Light
let one_wrong light =
  let it = next light
  next (next it)

two : Bool -> Light -> Light
let two go light = choose go (next light)

two_after : Bool -> Light -> Light
let two_after go light =
  let this = go
  let that = next light
  if this then (match that with
    | Red -> next that
    | other -> back other)
  else back that

third : Light -> Light -> Light -> (Light, Light)
let third a b c = (c, a)

three : Light -> (Light, Light)
let three light = third light Red (back light)

three_after : Light -> (Light, Light)
let three_after light =
  let a = light
  let b = Red
  let c = back light
  (c, a)
";

impl Place<'_> {
    /// Another region with the rules of this compiler.
    fn of<'a>(built: &'a super::Built, place: (&'a str, &[u32])) -> Place<'a> {
        let mut at = Place::at(built, place);
        at.task.registry = REGISTRY.version();
        at.task.rules = (Rules::new(at.taken.region().body.span).variants())
            .map(|variant| (variant.name.to_owned(), variant.version))
            .collect();
        at
    }

    fn certified(&self, candidate: &Expr) -> Result<Proof, Kept> {
        let rules = Rules::new(self.taken.region().body.span);
        let book = book(&rules);
        (self.source).certify(&self.taken, &self.task, candidate, book)
    }

    fn check(&self, candidate: &Expr, proof: &Proof) -> Result<(Module, Basis), Kept> {
        let offer = Offer {
            candidate,
            assumes: &[],
            evidence: Evidence::Proof(proof),
        };
        let rules = Rules::new(self.taken.region().body.span);
        (self.source).replace(&self.taken, &self.task, &offer, book(&rules))
    }

    /// The optimizer changes the region, and a proof of that names `rules`.
    fn simplifies_by(&self, rules: &[&str]) {
        let mut after = self.taken.region().body.clone();
        simplify(&mut after, &Known::of(&[]));
        assert_ne!(&after, self.taken.region().body, "{rules:?}");
        let proof = self.certified(&after).expect("a proof");
        assert_eq!(named(proof.graph()), rules);
        let (module, basis) = self.check(&after, &proof).expect("accepted");
        assert_eq!(basis, Basis::Kernel);
        assert_eq!(problems(self.built, module), Vec::<String>::new());
    }

    /// The body of another function with the same locals.
    fn body_of(&self, function: &str) -> Expr {
        let other = self.source.lights((function, &[0])).expect("a region");
        other.region().body.clone()
    }
}

fn book(rules: &Rules) -> Rulebook<'_> {
    Rulebook {
        registry: REGISTRY,
        rules,
    }
}

/// The rules that a proof names.
fn named(graph: &Graph) -> Vec<&str> {
    (graph.nodes.iter())
        .filter_map(|node| match &node.step {
            Step::Apply(rule) => Some(&*rule.rule),
            _ => None,
        })
        .collect()
}

#[test]
fn each_rule_has_a_proof_of_its_own() {
    let source = format!("{LIGHTS}{PLACES}");
    let built = build(&source);
    for (function, rule) in [
        ("called", "RW-B01/value"),
        ("strict", "RW-B02/let"),
        ("constant", "RW-B03/value"),
        ("alias", "RW-B04/local"),
        ("unused", "RW-B05/unused"),
        ("nested", "RW-B06/nested"),
        ("one", "RW-B07/one"),
        ("two", "RW-B07/two"),
        ("three", "RW-B07/three"),
    ] {
        let mut at = Place::of(&built, (function, &[0]));
        at.task.rules.retain(|name, _| name == rule);
        let after = at.body_of(&format!("{function}_after"));
        let proof = at.certified(&after).expect("a proof");
        assert_eq!(named(proof.graph()), [rule], "{function}");
        let accepted = at.check(&after, &proof);
        let (module, basis) = accepted.unwrap_or_else(|why| panic!("{function}: {why:?}"));
        assert_eq!(basis, Basis::Kernel);
        assert_eq!(problems(&built, module), Vec::<String>::new());
    }
}

/// The passes of the optimizer are run as they are, and say nothing about it.
#[test]
fn what_the_simplifier_does_has_a_proof_that_names_the_rule() {
    let source = format!("{LIGHTS}{PLACES}");
    let built = build(&source);
    for (function, rules) in [
        ("called", &["RW-B01/value"][..]),
        ("strict", &["RW-B02/let"]),
        ("constant", &["RW-B03/value"]),
        ("alias", &["RW-B03/value"]),
        // more than one rule: both sides compute to the same
        ("nested", &[]),
    ] {
        Place::of(&built, (function, &[0])).simplifies_by(rules);
    }
}

/// What the values of a rule are for the left side of a region.
type Values = fn(&Term) -> Vec<(&'static str, Term)>;

/// Why a step that applies `rule` is refused, for a candidate that the rule does
/// not give.
fn forged(at: &Place, rule: &str, candidate: &Expr, values: Values) -> String {
    let proof = at.certified(candidate).expect("a proof");
    assert_eq!(named(proof.graph()), Vec::<&str>::new(), "{rule}");
    let mut graph = proof.graph().clone();
    let both = Ty::Data {
        module: TUPLES.into(),
        name: "Tuple".into(),
        args: vec![colour(), colour()],
    };
    let mut types = vec![("a".into(), colour()), ("b".into(), both.clone())];
    if rule == "RW-B06/nested" {
        types = vec![
            ("a".into(), both.clone()),
            ("b".into(), both),
            ("c".into(), colour()),
        ];
    }
    let last = graph.nodes.last_mut().expect("a step");
    last.step = Step::Apply(Application {
        rule: rule.into(),
        version: 1,
        types,
        values: (values(&last.equation.left).into_iter())
            .map(|(x, value)| (x.to_owned(), value))
            .collect(),
        premises: Vec::new(),
    });
    let proof = Proof::decode(&graph.encode().expect("well formed")).expect("well formed");
    match invalid(at.check(candidate, &proof)) {
        Some(Rejected::Step { why, .. }) => format!("{why:?}"),
        other => panic!("{other:?}"),
    }
}

/// `f v` or `let x = v in e`, where `f` is `fun x -> e`.
fn of_call(left: &Term) -> Vec<(&'static str, Term)> {
    match left {
        Term::App(f, a) => vec![("f", (**f).clone()), ("v", (**a).clone())],
        Term::Let(x, v, e) => {
            let f = Term::Lam(x.clone(), e.clone());
            vec![("f", f), ("v", (**v).clone())]
        }
        other => panic!("{other:?}"),
    }
}

/// `let x = (let y = v in g) in f`.
fn of_nested(left: &Term) -> Vec<(&'static str, Term)> {
    let [f, inner] = <[_; 2]>::try_from(of_call(left)).expect("two values");
    let [g, v] = <[_; 2]>::try_from(of_call(&inner.1)).expect("two values");
    vec![f, ("g", g.1), v]
}

/// The argument of `strict` is evaluated once, and twice in `strict_twice`.
#[test]
fn a_call_is_no_value_and_runs_where_it_stood() {
    let source = format!("{LIGHTS}{PLACES}");
    let built = build(&source);
    for (place, after, rule, says) in [
        ("strict", "strict_twice", "RW-B01/value", "is not a value"),
        ("strict", "strict_twice", "RW-B02/let", "is not written as"),
        (
            "strict_after",
            "strict_twice",
            "RW-B03/value",
            "is not a value",
        ),
        (
            "strict_after",
            "strict_twice",
            "RW-B04/local",
            "is not a local",
        ),
        // the binding that moved out catches `other` of the place
        (
            "nested",
            "nested_caught",
            "RW-B06/nested",
            "`RW-B06/nested` proves",
        ),
    ] {
        let at = Place::of(&built, (place, &[0]));
        let values = if place == "nested" {
            of_nested
        } else {
            of_call
        };
        let why = forged(&at, rule, &at.body_of(after), values);
        assert!(why.contains(says), "{rule}: {why}");
    }
}

/// The rules are allowed, and none of them says what was done.
#[test]
fn what_a_rule_does_not_say_has_no_proof_by_it() {
    let source = format!("{LIGHTS}{PLACES}");
    let built = build(&source);
    let at = |function: &'static str| Place::of(&built, (function, &[0]));
    let answer = |function: &'static str, after: &str| {
        let at = at(function);
        let after = at.body_of(after);
        let proof = at.certified(&after)?;
        assert_eq!(named(proof.graph()), Vec::<&str>::new(), "{function}");
        at.check(&after, &proof).map(|_| ())
    };
    let refused = |kept| match kept {
        Err(Kept::Undecided(Undecided::Refused(why))) => why.to_string(),
        other => panic!("{other:?}"),
    };
    let differs = |kept| match kept {
        Err(Kept::Undecided(Undecided::Invalid(Rejected::Step { why, .. }))) => {
            let apart = matches!(*why, Failure::Disproved { .. } | Failure::Unproved { .. });
            assert!(apart, "{why:?}");
        }
        other => panic!("{other:?}"),
    };

    // what never ends is dropped by no rule, though nothing reads it
    let why = refused(answer("diverging", "unused_after"));
    assert!(why.contains("names itself"), "{why}");
    // the binding is read
    let read = at("strict_after");
    let it = local(&read.taken, "it");
    assert_eq!(
        refused(read.certified(&it).map(|_| ())),
        "`it` is not bound around this region"
    );
    // `other` of the place is caught by the binding that moved around it
    differs(answer("nested", "nested_caught"));
    // another body than the one of the definition
    differs(answer("one", "one_wrong"));
    // a call of itself, and of a function that was passed in
    for (place, says) in [
        (("looped", &[0, 1][..]), "names itself"),
        (("local_call", &[0, 1]), "`f` may hold a function"),
    ] {
        let at = Place::of(&built, place);
        let why = refused(at.certified(&local(&at.taken, "light")).map(|_| ()));
        assert!(why.contains(says), "{why}");
    }
}
