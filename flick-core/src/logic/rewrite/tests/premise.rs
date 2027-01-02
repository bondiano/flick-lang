//! What a term has to be, by the scope of the step that gives it to a rule, and
//! how the step has to be written.

use std::rc::Rc;

use flick_ir::Lit;

use super::{app, data, def, pair, truth, var};
use crate::ir::identity::ActionKey;
use crate::logic::rewrite::Premise;
use crate::logic::rewrite::proof::{Application, Graph, Scope};
use crate::logic::rewrite::written::is_written;
use crate::logic::term::tuple;
use crate::logic::{Literal, Pat, TUPLES, Term, Ty};

fn bools_to_bool() -> Ty {
    Ty::Fun(Box::new(Ty::Bool), Box::new(Ty::Bool))
}

/// `v : Bool` at the place; `h : Bool -> Bool` in scope 1; `both`, a pair of
/// one of each, in scope 2, and its fields `k` and `w` in scope 3; `v` is `true`
/// in scope 4.
fn graph() -> Graph {
    let both = Ty::Data {
        module: TUPLES.into(),
        name: "2".into(),
        args: vec![bools_to_bool(), Ty::Bool],
    };
    let named = |x: &str| Pat::Bind(x.into());
    Graph {
        claim: ActionKey::from_payload(b"a claim"),
        registry: 0,
        scopes: vec![
            Scope::Given {
                locals: vec![("v".into(), Ty::Bool)],
                facts: Vec::new(),
            },
            Scope::Local {
                outer: 0,
                name: "h".into(),
                ty: bools_to_bool(),
            },
            Scope::Local {
                outer: 0,
                name: "both".into(),
                ty: both,
            },
            Scope::Case {
                outer: 2,
                local: "both".into(),
                case: Pat::Con(tuple(2), vec![named("k"), named("w")]),
            },
            Scope::Case {
                outer: 1,
                local: "v".into(),
                case: Pat::Lit(Literal(Lit::Bool(true))),
            },
        ],
        nodes: Vec::new(),
    }
}

fn holds(premise: Premise, value: Term, scope: usize) -> bool {
    let rule = Application {
        rule: "RW-T01/any".into(),
        version: 1,
        types: Vec::new(),
        values: vec![("x".into(), value)],
        premises: Vec::new(),
    };
    premise.check(&rule, (&graph(), scope), &data()).is_ok()
}

#[test]
fn a_value_runs_no_code() {
    let value = |t: Term| holds(Premise::Value("x"), t, 0);
    let identity = Term::Lam("y".into(), Rc::new(var("y")));
    for t in [
        truth(),
        var("v"),
        def("spin"),
        pair(var("v"), identity.clone()),
    ] {
        assert!(value(t.clone()), "{t:?}");
    }
    let called = app(def("same"), var("v"));
    for t in [
        called.clone(),
        pair(var("v"), called.clone()),
        app(identity, var("v")),
        Term::Let("y".into(), Rc::new(truth()), Rc::new(var("y"))),
    ] {
        assert!(!value(t.clone()), "{t:?}");
    }
}

#[test]
fn a_call_of_a_function_from_outside_may_not_end() {
    let total = |t: Term, scope| holds(Premise::Total("x"), t, scope);
    assert!(total(app(def("same"), var("v")), 0));
    assert!(total(app(def("same"), var("v")), 4));
    assert!(!total(app(var("h"), var("v")), 1));
    assert!(!total(app(var("h"), var("v")), 4));
    // a field of a value that holds a function may be that function
    assert!(!total(app(var("k"), truth()), 3));
    // its own parameter is no such function
    let inner = Term::Lam("h".into(), Rc::new(app(var("h"), var("v"))));
    assert!(total(inner, 0));
    // a name that no scope binds is nothing that is known
    assert!(!total(var("other"), 0));
}

#[test]
fn a_definition_is_named_and_not_passed() {
    let exact = |t: Term| holds(Premise::Exact("x"), t, 1);
    assert!(exact(def("same")));
    assert!(!exact(var("h")));
    assert!(!holds(Premise::Value("y"), truth(), 0));
}

fn lam(x: &str, body: Term) -> Term {
    Term::Lam(x.into(), Rc::new(body))
}

fn bind(x: &str, value: Term, body: Term) -> Term {
    Term::Let(x.into(), Rc::new(value), Rc::new(body))
}

/// `let x = v in f x` is `f v`.
#[test]
fn a_step_is_written_as_its_rule_is() {
    let same = |t: Term| app(def("same"), t);
    let values = |f: Term, v: Term| [("f".to_owned(), f), ("v".to_owned(), v)];
    let call = app(var("f"), var("v"));
    let bound = bind("x", var("v"), app(var("f"), var("x")));

    let twice = values(lam("y", same(var("y"))), var("w"));
    assert!(is_written(
        &bound,
        &twice,
        &bind("z", var("w"), same(var("z")))
    ));
    assert!(is_written(&call, &twice, &same(var("w"))));
    // these have the same value
    assert!(!is_written(&call, &twice, &var("w")));
    assert!(!is_written(&bound, &twice, &same(var("w"))));
    assert!(!is_written(
        &bound,
        &twice,
        &bind("z", var("w"), same(var("w")))
    ));

    // a call in what was given stays a call
    let called = app(lam("y", var("y")), truth());
    let applied = values(lam("g", app(var("g"), truth())), lam("y", var("y")));
    assert!(is_written(&call, &applied, &called));
    assert!(!is_written(&call, &applied, &truth()));
    // a definition is called by its name
    assert!(is_written(
        &call,
        &values(def("same"), var("w")),
        &same(var("w"))
    ));
}

/// `let x = (let y = a in g y) in h x` is `let y = a in let x = g y in h x`.
#[test]
fn a_name_of_the_place_is_not_caught_by_a_binder() {
    let inner = app(var("g"), var("y"));
    let after = bind("y", var("a"), bind("x", inner, app(var("h"), var("x"))));
    // `h` reads a `y` of the place
    let values = [
        ("a".to_owned(), truth()),
        ("g".to_owned(), lam("y", var("y"))),
        ("h".to_owned(), lam("x", pair(var("x"), var("y")))),
    ];
    let step = |y: &str| bind(y, truth(), bind("x", var(y), pair(var("x"), var("y"))));
    assert!(is_written(&after, &values, &step("z")));
    assert!(!is_written(&after, &values, &step("y")));
}
