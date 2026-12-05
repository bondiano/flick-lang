//! Issue #1403: each section reaches the model as the λ of its explicit `fun`, up to the names
//! of the parameters (`docs/formal/elaboration.md` §1.4): its arity and the order of its
//! indices, a repeated index as one binder, a nested section under λs of its own, the parameter
//! of a barrier kept, and a variable of the scope around not captured. The explicit forms carry
//! a comment, which keeps T097 from writing them as their sections.

use std::rc::Rc;

use flick_model::run;
use flick_model::subst::subst;
use flick_model::syntax::{Name, Path, Term};

const SOURCE: &str = r"module App.Main exposing (..)

type alias Item = { price : Float; name : String }

bare : Int -> Int -> Int
let bare = (+)

bare_fun : Int -> Int -> Int
let bare_fun = fun a b -> a /* explicit */ + b

right : Int -> Int
let right = (* 2)

right_fun : Int -> Int
let right_fun = fun x -> x /* explicit */ * 2

left : Int -> Int
let left = (10 -)

left_fun : Int -> Int
let left_fun = fun x -> 10 /* explicit */ - x

numbered : Int -> Int -> Int
let numbered = (_2 - _1)

numbered_fun : Int -> Int -> Int
let numbered_fun = fun a b -> b /* explicit */ - a

repeated : Int -> Int
let repeated = (_1 * _1)

repeated_fun : Int -> Int
let repeated_fun = fun x -> x /* explicit */ * x

anonymous : Item -> Float
let anonymous = (_.price * 0.9)

anonymous_fun : Item -> Float
let anonymous_fun = fun p -> p.price /* explicit */ * 0.9

nested : Item -> Float
let nested = (_1.price + (_.price * 2.0) _1)

nested_fun : Item -> Float
let nested_fun = fun p -> p.price /* explicit */ + (fun q -> q.price /* explicit */ * 2.0) p

barrier : Int -> Int
let barrier = (_ + (fun y -> y /* explicit */ + 1) 2)

barrier_fun : Int -> Int
let barrier_fun = fun a -> a /* explicit */ + (fun y -> y /* explicit */ + 1) 2

outer : Float -> Item -> Float
let outer x = (_.price + x)

outer_fun : Float -> Item -> Float
let outer_fun x = fun p -> p.price /* explicit */ + x
";

/// `t` with the parameters of its λs and the variables of its `let`s named by the order in
/// which they are bound.
fn canon(term: &Term, next: &mut usize) -> Term {
    fn fresh(next: &mut usize) -> Name {
        *next += 1;
        Name::from(format!("#{next}"))
    }
    let go = |inner: &Rc<Term>, next: &mut usize| Rc::new(canon(inner, next));
    match term {
        Term::Lam(param, body) => {
            let name = fresh(next);
            let body = subst(body, &[(param.clone(), Term::Var(name.clone()))]);
            Term::Lam(name, Rc::new(canon(&body, next)))
        }
        Term::Let(bound, sig, value, body) => {
            let value = go(value, next);
            let name = fresh(next);
            let body = subst(body, &[(bound.clone(), Term::Var(name.clone()))]);
            Term::Let(name, sig.clone(), value, Rc::new(canon(&body, next)))
        }
        Term::App(head, arg) => Term::App(go(head, next), go(arg, next)),
        Term::Tuple(items) => Term::Tuple(items.iter().map(|item| canon(item, next)).collect()),
        Term::Record(fields) => Term::Record(
            fields
                .iter()
                .map(|(label, item)| (label.clone(), canon(item, next)))
                .collect(),
        ),
        Term::Field(record, label) => Term::Field(go(record, next), label.clone()),
        other => other.clone(),
    }
}

#[test]
fn each_section_reaches_the_model_as_its_function() {
    let modules = run::compile_source(SOURCE).expect("flick-core accepts it");
    let program = run::program(&modules);
    assert_eq!(run::check(&modules, &program), Vec::<String>::new());
    let term = |name: &str| canon(&program.globals[&Path::new("App.Main", name)], &mut 0);
    for name in [
        "bare",
        "right",
        "left",
        "numbered",
        "repeated",
        "anonymous",
        "nested",
        "barrier",
        "outer",
    ] {
        assert_eq!(
            format!("{:?}", term(name)),
            format!("{:?}", term(&format!("{name}_fun"))),
            "{name}"
        );
    }
}

/// `_2 - _1` takes its first argument as `_1`, and `_1 * _1` uses one parameter twice.
#[test]
fn indices_count_parameters_from_the_outside() {
    let modules = run::compile_source(SOURCE).expect("flick-core accepts it");
    let program = run::program(&modules);
    let numbered = canon(&program.globals[&Path::new("App.Main", "numbered")], &mut 0);
    let Term::Lam(first, inner) = &numbered else {
        panic!("a λ: {numbered:?}")
    };
    let Term::Lam(second, body) = &**inner else {
        panic!("two λs: {numbered:?}")
    };
    let shown = format!("{body:?}");
    let (at_second, at_first) = (
        shown.find(&format!("Var({second:?})")).expect("`_2`"),
        shown.find(&format!("Var({first:?})")).expect("`_1`"),
    );
    assert!(at_second < at_first, "`_2 - _1` is `b - a`: {shown}");
    let repeated = canon(&program.globals[&Path::new("App.Main", "repeated")], &mut 0);
    let Term::Lam(x, body) = &repeated else {
        panic!("one λ: {repeated:?}")
    };
    assert_eq!(
        format!("{body:?}").matches(&format!("Var({x:?})")).count(),
        2
    );
}
