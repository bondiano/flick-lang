//! What each kind of evidence can say, and what it cannot.

use std::collections::BTreeMap;
use std::rc::Rc;

use flick_ir::{Expr, Lit};

use super::{app, call, data, def, global, local, module, plan, region, truth, var};
use crate::ir::identity::ActionKey;
use crate::logic::contract::tests::lang;
use crate::logic::rewrite::proof::{Application, Graph, Node, Proof, Scope, Step};
use crate::logic::rewrite::registry::REGISTRY;
use crate::logic::rewrite::{
    Admission, Asked, Basis, Evidence, PURE_VALUE, RESULT_STEPS, Refusal, Region, Rulebook, Rules,
    Undecided, Verdict, admit,
};
use crate::logic::term::tuple;
use crate::logic::{Arm, Goal, Literal, Pat, Term, Ty};

fn admitted(body: &Expr, locals: Vec<(Rc<str>, Ty)>, assumes: &[&str]) -> Admission {
    let region = Region {
        locals,
        ..region(body)
    };
    admit(plan(&[], assumes), &region, &data(), (&module(), &lang())).expect("admitted")
}

fn decide(at: &Admission, candidate: Term, by: Evidence<'_>) -> Result<Verdict, Undecided> {
    let asked = Asked {
        claim: claim(),
        registry: 0,
        rules: &BTreeMap::new(),
        book: Rulebook {
            registry: REGISTRY,
            rules: &Rules::new(at.span),
        },
    };
    at.decide(candidate, by, &asked, (&module(), &lang()), &mut {
        RESULT_STEPS
    })
}

fn claim() -> ActionKey {
    ActionKey::from_payload(b"a claim")
}

/// A proof of one step, which says that the region and `candidate` are equal.
fn one_step(at: &Admission, candidate: Term, step: Step) -> Proof {
    let stated = at.statement(candidate, (&module(), &lang()));
    let (statement, _) = stated.expect("a statement");
    let Goal::Equal(equation) = statement.goal else {
        panic!("an equation");
    };
    let graph = Graph {
        claim: claim(),
        registry: 0,
        scopes: vec![Scope::Given {
            locals: statement.params,
            facts: statement.premises,
        }],
        nodes: vec![Node {
            scope: 0,
            profile: (PURE_VALUE.name.into(), PURE_VALUE.version),
            equation,
            step,
        }],
    };
    Proof::decode(&graph.encode().expect("well formed")).expect("well formed")
}

fn computed(at: &Admission, candidate: Term) -> Proof {
    one_step(at, candidate, Step::Compute)
}

fn falsehood() -> Term {
    Term::Lit(Literal(Lit::Bool(false)))
}

fn int(n: i32) -> Term {
    Term::Lit(Literal(Lit::Int(n)))
}

#[test]
fn a_proof_and_a_look_at_every_case_are_told_apart() {
    let body = call(global("same"), local("v"));
    let at = admitted(&body, vec![("v".into(), Ty::Bool)], &[]);
    let steps = computed(&at, var("v"));
    let proof = decide(&at, var("v"), Evidence::Proof(&steps));
    assert_eq!(proof, Ok(Verdict::Equal(Basis::Kernel)));
    let cases = decide(&at, var("v"), Evidence::EveryCase);
    assert_eq!(cases, Ok(Verdict::Equal(Basis::Cases(2))));
    // no number of samples is a proof, all of them included
    let samples = [vec![("v".into(), truth())], vec![("v".into(), falsehood())]];
    let tested = decide(&at, var("v"), Evidence::Samples(&samples));
    assert_eq!(tested, Err(Undecided::Tested(2)));
}

#[test]
fn a_difference_is_run_before_it_is_believed() {
    let body = local("v");
    let at = admitted(&body, vec![("v".into(), Ty::Bool)], &[]);
    let sample = |value: Term| [vec![("v".into(), value)]];

    let Ok(Verdict::Different(found)) = decide(&at, truth(), Evidence::EveryCase) else {
        panic!("a difference");
    };
    assert_eq!(found.locals, sample(falsehood())[0]);
    let no = decide(&at, truth(), Evidence::Samples(&sample(falsehood())));
    assert_eq!(no, Ok(Verdict::Different(found)));
    // what is said to be a counterexample, and is none
    let none = decide(&at, truth(), Evidence::Samples(&sample(truth())));
    assert_eq!(none, Err(Undecided::Tested(1)));
    for forged in [
        sample(int(1)),
        sample(var("w")),
        [vec![("w".into(), truth())]],
    ] {
        let found = decide(&at, truth(), Evidence::Samples(&forged));
        assert_eq!(found, Err(Undecided::Sample("v".into())));
    }
}

/// `v` is `true` where the region stands, so `false` is no value to try.
#[test]
fn a_difference_outside_the_branch_is_none() {
    let body = local("v");
    let locals = || vec![("v".into(), Ty::Bool)];
    let inside = admitted(&body, locals(), &["v_is_true"]);
    let sample = [vec![("v".into(), falsehood())]];
    let found = decide(&inside, truth(), Evidence::Samples(&sample));
    assert_eq!(found, Err(Undecided::Tested(1)));
    let found = decide(&inside, truth(), Evidence::EveryCase);
    assert_eq!(found, Ok(Verdict::Equal(Basis::Cases(2))));
    let outside = admitted(&body, locals(), &[]);
    let found = decide(&outside, truth(), Evidence::Samples(&sample));
    assert!(matches!(found, Ok(Verdict::Different(_))), "{found:?}");
}

#[test]
fn bad_evidence_an_unfit_question_and_a_limit_are_three_answers() {
    let body = local("v");
    let at = admitted(&body, vec![("v".into(), Ty::Bool)], &[]);
    let wrong = decide(&at, truth(), Evidence::Proof(&computed(&at, truth())));
    assert!(matches!(wrong, Err(Undecided::Invalid(_))), "{wrong:?}");
    let stranger = Step::Apply(Application {
        rule: "RW-T01/law".into(),
        version: 1,
        types: Vec::new(),
        values: vec![("x".into(), var("v"))],
        premises: Vec::new(),
    });
    let stranger = one_step(&at, truth(), stranger);
    let wrong = decide(&at, truth(), Evidence::Proof(&stranger));
    assert!(matches!(wrong, Err(Undecided::Invalid(_))), "{wrong:?}");
    let spin = decide(&at, app(def("spin"), var("v")), Evidence::EveryCase);
    assert!(
        matches!(spin, Err(Undecided::Refused(Refusal::Outside(_)))),
        "{spin:?}"
    );

    // an `Int` has no list of its values
    let number = Term::Let("x".into(), Rc::new(var("n")), Rc::new(var("v")));
    let locals = || vec![("v".into(), Ty::Bool), ("n".into(), Ty::Int)];
    let at = admitted(&body, locals(), &[]);
    let found = decide(&at, number.clone(), Evidence::EveryCase);
    assert!(matches!(found, Err(Undecided::Unsupported(_))), "{found:?}");
    let proof = computed(&at, number.clone());
    let found = decide(&at, number, Evidence::Proof(&proof));
    assert_eq!(found, Ok(Verdict::Equal(Basis::Kernel)));

    // thirteen booleans have 8192 values
    let names: Vec<Rc<str>> = (0..13).map(|n| format!("b{n}").into()).collect();
    let locals: Vec<_> = (names.iter().cloned().map(|name| (name, Ty::Bool)))
        .chain([("v".into(), Ty::Bool)])
        .collect();
    let at = admitted(&body, locals, &[]);
    let wide = |names: &[Rc<str>]| {
        names.iter().fold(var("v"), |body, name| {
            Term::Let("x".into(), Rc::new(Term::Var(name.clone())), Rc::new(body))
        })
    };
    let found = decide(&at, wide(&names), Evidence::EveryCase);
    assert_eq!(found, Err(Undecided::Exhausted));
    let found = decide(&at, wide(&names[..4]), Evidence::EveryCase);
    assert_eq!(found, Ok(Verdict::Equal(Basis::Cases(32))));
}

/// Each function calls the one before it twice.
#[test]
fn a_run_past_its_budget_decides_nothing() {
    let body = local("v");
    let at = admitted(&body, vec![("v".into(), Ty::Bool)], &[]);
    let calls = |doubled: usize| {
        let name = |n: usize| Term::Var(format!("f{n}").into());
        let first = app(name(doubled), var("v"));
        let rest = (1..=doubled).rev().fold(first, |body, n| {
            let twice = app(name(n - 1), app(name(n - 1), var("x")));
            let twice = Term::Lam("x".into(), Rc::new(twice));
            Term::Let(format!("f{n}").into(), Rc::new(twice), Rc::new(body))
        });
        Term::Let("f0".into(), Rc::new(def("same")), Rc::new(rest))
    };
    let few = decide(&at, calls(5), Evidence::EveryCase);
    assert_eq!(few, Ok(Verdict::Equal(Basis::Cases(2))));
    let many = decide(&at, calls(20), Evidence::EveryCase);
    assert_eq!(many, Err(Undecided::Exhausted));
    let long = computed(&at, calls(20));
    let proof = decide(&at, calls(20), Evidence::Proof(&long));
    assert_eq!(proof, Err(Undecided::Exhausted));
}

/// A copy of a text is as long as the text, and an arm that does not fit is read
/// too: both are work.
#[test]
fn work_counts_what_is_copied_and_what_does_not_fit() {
    let body = local("v");
    let at = admitted(&body, vec![("v".into(), Ty::Bool)], &[]);
    let bound =
        |name: &str, value: Term, body: Term| Term::Let(name.into(), Rc::new(value), Rc::new(body));
    let copies = |length: usize| {
        let text = Term::Lit(Literal(Lit::String("a".repeat(length))));
        let pair = app(app(Term::Con(tuple(2)), var("s")), var("s"));
        let pairs = (0..100).fold(var("v"), |body, n| {
            bound(&format!("p{n}"), pair.clone(), body)
        });
        bound("s", text, pairs)
    };
    let found = decide(&at, copies(1_000), Evidence::EveryCase);
    assert_eq!(found, Ok(Verdict::Equal(Basis::Cases(2))));
    let found = decide(&at, copies(1_000_000), Evidence::EveryCase);
    assert_eq!(found, Err(Undecided::Exhausted));

    let arms = |many: i32| {
        let arm = |n| Arm {
            pat: Pat::Lit(Literal(Lit::Int(n))),
            body: truth(),
        };
        let last = Arm {
            pat: Pat::Wild,
            body: var("v"),
        };
        let arms = (1..many).map(arm).chain([last]).collect();
        let none = Term::Lam("n".into(), Rc::new(Term::Match(Rc::new(int(0)), arms)));
        let calls = (0..100).fold(var("v"), |body, n| {
            bound(&format!("m{n}"), app(var("none"), var("v")), body)
        });
        bound("none", none, calls)
    };
    let found = decide(&at, arms(10), Evidence::EveryCase);
    assert_eq!(found, Ok(Verdict::Equal(Basis::Cases(2))));
    let found = decide(&at, arms(2_000), Evidence::EveryCase);
    assert_eq!(found, Err(Undecided::Exhausted));
}
