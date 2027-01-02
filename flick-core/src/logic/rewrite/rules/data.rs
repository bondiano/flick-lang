//! Rules about a `match` and about the functions of `Option`.
//!
//! A theorem names the constructors that it is about, so there is one for each
//! order of the arms of a `match`.

use std::rc::Rc;

use flick_ir::Lit;

use super::{Rule, app, bind, call, function, lam, rigid, rule, value, var};
use crate::logic::rewrite::premise::Premise;
use crate::logic::rewrite::registry::Variant;
use crate::logic::term::tuple;
use crate::logic::{Arm, Ctor, Def, Equation, Literal, Pat, Term, Ty};
use crate::source::Span;

/// The variants of this file in the order of the catalog.
pub const DATA: [Variant; 16] = [
    // the arm that is taken, and which of the two it is
    value("RW-D01/none-1"),
    value("RW-D01/some-2"),
    value("RW-D01/some-1"),
    value("RW-D01/none-2"),
    value("RW-D02/literal"),
    value("RW-D03/literal"),
    value("RW-D04/value"),
    value("RW-D05/pair-1"),
    value("RW-D05/pair-2"),
    value("RW-D10/bool"),
    value("RW-C01/value"),
    value("RW-C03/value"),
    value("RW-C04/some"),
    value("RW-C04/none"),
    value("RW-C06/some"),
    value("RW-C06/none"),
];

/// A rule without its variant.
struct Says {
    params: Vec<(&'static str, Ty)>,
    facts: Vec<(Rc<str>, Equation)>,
    premises: Vec<Premise>,
    ty: Ty,
    sides: [Term; 2],
}

pub(super) fn rules(span: Span) -> Vec<Rule> {
    let (none, some) = (none_arm(var("d")), some_arm(call("f", "x")));
    let [none_1, some_2] = taken([none.clone(), some.clone()]);
    let [none_2, some_1] = taken([some, none]);
    let all = [none_1, some_2, some_1, none_2]
        .into_iter()
        .chain(branches())
        .chain(options());
    (DATA.into_iter().zip(all))
        .map(|(variant, says)| {
            let Says {
                params,
                facts,
                premises,
                ty,
                sides,
            } = says;
            rule((variant, span), params, facts, premises, (ty, sides))
        })
        .collect()
}

/// A `match` of `None` and of `Some v` with these arms.
fn taken(arms: [Arm; 2]) -> [Says; 2] {
    let params = || vec![("d", rigid("b")), ("f", function(&["a"], "b"))];
    let says = |params, sides| Says {
        params,
        facts: Vec::new(),
        premises: Vec::new(),
        ty: rigid("b"),
        sides,
    };
    let with_value = params().into_iter().chain([("v", rigid("a"))]).collect();
    [
        says(params(), [matched(none(), arms.clone()), var("d")]),
        says(
            with_value,
            [
                matched(some(var("v")), arms),
                bind("x", var("v"), call("f", "x")),
            ],
        ),
    ]
}

fn branches() -> [Says; 6] {
    let choice = |p, a, b| matched(p, [(true, a), (false, b)].map(|(p, body)| when(p, body)));
    let known = |p| choice(literal(p), var("a"), var("b"));
    let two = || vec![("a", rigid("b")), ("b", rigid("b"))];
    let says = |params, premises, sides| Says {
        params,
        facts: Vec::new(),
        premises,
        ty: rigid("b"),
        sides,
    };
    let pair = |taken: usize| {
        let mut fields = vec![Pat::Wild, Pat::Wild];
        fields[taken] = Pat::Bind("x".into());
        let arm = Arm {
            pat: Pat::Con(tuple(2), fields),
            body: var("x"),
        };
        let both = app(app(Term::Con(tuple(2)), var("v1")), var("v2"));
        let types = [["b", "a"], ["a", "b"]][taken];
        says(
            vec![("v1", rigid(types[0])), ("v2", rigid(types[1]))],
            vec![Premise::Value("v1"), Premise::Value("v2")],
            [matched(both, [arm]), var(["v1", "v2"][taken])],
        )
    };
    [
        says(two(), Vec::new(), [known(true), var("a")]),
        says(two(), Vec::new(), [known(false), var("b")]),
        says(
            vec![("a", rigid("b")), ("p", Ty::Bool)],
            vec![Premise::Value("p")],
            [choice(var("p"), var("a"), var("a")), var("a")],
        ),
        pair(0),
        pair(1),
        Says {
            params: vec![("p", Ty::Bool)],
            facts: Vec::new(),
            premises: vec![Premise::Value("p")],
            ty: Ty::Bool,
            sides: [choice(var("p"), literal(true), literal(false)), var("p")],
        },
    ]
}

/// Calls of `Option.map`, `Option.bind` and `Option.with_default`. Each rule has
/// the definition of its function as a premise, so it says nothing where the
/// function is another one.
fn options() -> [Says; 6] {
    let fun = |a, b| Ty::Fun(Box::new(a), Box::new(b));
    let given = || rigid("a");
    let made = || rigid("b");
    // as the standard library writes them
    let defined = |none, some| {
        let arms = [none_arm(none), some_arm(some)];
        lam("f", lam("o", matched(var("o"), arms)))
    };
    let map = (
        "map_pure",
        fun(function(&["a"], "b"), fun(option(given()), option(made()))),
        defined(none(), some(call("f", "x"))),
    );
    let to_option = || fun(given(), option(made()));
    let and_then = (
        "bind_pure",
        fun(to_option(), fun(option(given()), option(made()))),
        defined(none(), call("f", "x")),
    );
    let with_default = (
        "with_default",
        fun(made(), fun(option(made()), made())),
        defined(var("f"), var("x")),
    );
    let says = |(name, ty, body): &(&str, Ty, Term),
                result: Ty,
                params: Vec<(&'static str, Ty)>,
                of,
                to| {
        let called = global(name);
        let sides = [app(app(called.clone(), var("f")), of), to];
        let premises = params
            .iter()
            .map(|(name, _)| Premise::Value(name))
            .collect();
        let body = Equation {
            ty: ty.clone(),
            left: called,
            right: body.clone(),
        };
        Says {
            params,
            facts: vec![("body".into(), body)],
            premises,
            ty: result,
            sides,
        }
    };
    let plain = || ("f", function(&["a"], "b"));
    let optional = || ("f", to_option());
    let value = |ty| ("v", ty);
    [
        says(&map, option(made()), vec![plain()], none(), none()),
        says(
            &map,
            option(made()),
            vec![plain(), value(given())],
            some(var("v")),
            some(call("f", "v")),
        ),
        says(
            &and_then,
            option(made()),
            vec![optional(), value(given())],
            some(var("v")),
            call("f", "v"),
        ),
        says(&and_then, option(made()), vec![optional()], none(), none()),
        says(
            &with_default,
            made(),
            vec![("f", made()), value(made())],
            some(var("v")),
            var("v"),
        ),
        says(&with_default, made(), vec![("f", made())], none(), var("f")),
    ]
}

fn global(name: &str) -> Term {
    Term::Def(Rc::new(Def::Value {
        module: "Option".into(),
        name: name.to_owned(),
    }))
}

fn constructor(name: &str, arity: usize) -> Rc<Ctor> {
    Rc::new(Ctor {
        module: "Prelude".into(),
        ty: "Option".into(),
        name: name.to_owned(),
        arity,
    })
}

fn option(of: Ty) -> Ty {
    Ty::Data {
        module: "Prelude".into(),
        name: "Option".into(),
        args: vec![of],
    }
}

fn none() -> Term {
    Term::Con(constructor("None", 0))
}

fn some(value: Term) -> Term {
    app(Term::Con(constructor("Some", 1)), value)
}

fn none_arm(body: Term) -> Arm {
    Arm {
        pat: Pat::Con(constructor("None", 0), Vec::new()),
        body,
    }
}

fn some_arm(body: Term) -> Arm {
    Arm {
        pat: Pat::Con(constructor("Some", 1), vec![Pat::Bind("x".into())]),
        body,
    }
}

fn matched<const N: usize>(of: Term, arms: [Arm; N]) -> Term {
    Term::Match(Rc::new(of), Rc::new(arms))
}

fn literal(p: bool) -> Term {
    Term::Lit(Literal(Lit::Bool(p)))
}

fn when(p: bool, body: Term) -> Arm {
    Arm {
        pat: Pat::Lit(Literal(Lit::Bool(p))),
        body,
    }
}
