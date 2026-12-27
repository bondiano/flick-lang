//! The model refuses, by its own rules, a value `ScopedRef.use` lends that
//! leaves its callback (`docs/formal/regions.md`, "A region bound holds its
//! region in generic code"). flick-core lowers no module with errors, so each
//! leak is checked against a signature flick-core accepted with a body that
//! leaks nothing, written here as the model's term.

use std::fmt::Write as _;
use std::rc::Rc;

use flick_model::check::Checker;
use flick_model::decls::Decls;
use flick_model::native::prelude;
use flick_model::run;
use flick_model::syntax::{Arm, Con, Lit, Pat, Path, Term};
use flick_model::types::Scheme;

const SOURCE: &str = r"module Main exposing (..)

import Ref
import ScopedRef exposing (ScopedRef)

returned : ScopedRef s (Ref Int) ->{IO} Ref Int
let returned _ = Ref.make 0

thunk : ScopedRef s (Ref Int) ->{IO} (Unit -> Ref Int)
let thunk _ =
  let cell = Ref.make 0
  fun () -> cell

read : ScopedRef s (Ref Int) ->{IO} Int
let read r = ScopedRef.use r (Ref.get _)

copied : ScopedRef s String ->{IO} String
let copied r = ScopedRef.use r identity
";

fn decls() -> Decls {
    let modules = run::compile_source(SOURCE).expect("flick-core accepts the signatures");
    run::decls(&modules)
}

fn scheme<'d>(d: &'d Decls, name: &str) -> &'d Scheme {
    &d.values[&Path::new("Main", name)]
}

fn global(module: &str, name: &str) -> Term {
    Term::Global(Path::new(module, name))
}

/// `fun r -> ScopedRef.use r callback`.
fn lent(callback: Term) -> Term {
    let r = Term::Var("r".into());
    Term::lam("r", Term::apps(global("ScopedRef", "use"), [r, callback]))
}

fn x() -> Term {
    Term::Var("x".into())
}

fn refused(d: &Decls, body: &Term, name: &str) {
    let result = Checker::new(d).check_top(body, scheme(d, name));
    assert!(result.is_err(), "the lease left its callback in `{name}`");
}

/// `fun x -> x`, and a closure over the lease, cannot take the cell out.
#[test]
fn the_model_refuses_a_lease_leaving_its_callback() {
    let d = decls();
    refused(&d, &lent(Term::lam("x", x())), "returned");
    let thunk = Term::lam("x", Term::lam("_", x()));
    refused(&d, &lent(thunk), "thunk");
}

/// The callback may read the cell, also out of data it builds of it, and a
/// copy of a `String` may leave it.
#[test]
fn the_model_lets_a_callback_use_its_lease() {
    let d = decls();
    let read = Term::lam("x", Term::app(global("Ref", "get"), x()));
    let checked = Checker::new(&d).check_top(&lent(read), scheme(&d, "read"));
    assert!(checked.is_ok(), "{checked:?}");
    let copied = lent(Term::lam("x", x()));
    let checked = Checker::new(&d).check_top(&copied, scheme(&d, "copied"));
    assert!(checked.is_ok(), "{checked:?}");
    // `fun x -> match Some x with | Some c -> Ref.get c | _ -> 0`: data
    // built of the lease inside the callback is used there
    let some = prelude("Option", "Some", 1);
    let wrapped = Term::app(Term::konst_con(some.clone()), x());
    let arms = [
        Arm {
            pat: Pat::Con(some, Rc::from([Pat::Var("c".into())])),
            guard: None,
            body: Term::app(global("Ref", "get"), Term::Var("c".into())),
        },
        Arm {
            pat: Pat::Wild,
            guard: None,
            body: Term::Lit(Lit::Int(0)),
        },
    ];
    let inside = lent(Term::lam(
        "x",
        Term::Match(Rc::new(wrapped), Rc::from(arms)),
    ));
    let checked = Checker::new(&d).check_top(&inside, scheme(&d, "read"));
    assert!(checked.is_ok(), "{checked:?}");
}

/// The data a lease is taken of, its type and the part of it that stores
/// the resource, and the forms a callback returns the part in.
const SHAPES: [(&str, &str, &str); 5] = [
    ("cell", "Ref Int", "Ref Int"),
    ("pair", "(Ref Int, Int)", "Ref Int"),
    ("record", "Cell", "Ref Int"),
    ("adt", "Box", "Ref Int"),
    ("buf", "Buf s m n Int", "Handle s m Int"),
];
const FORMS: [(&str, &str, &str); 4] = [
    ("bare", "{t}", "x"),
    ("some", "Option ({t})", "Some x"),
    ("thunk", "(Unit -> {t})", "fun () -> x"),
    ("list", "List ({t})", "[x]"),
];

/// A signature for each shape and form, taken by `ScopedRef.use` and, as
/// `res_…`, by `Resource.use`, with a body that returns the part it is
/// given instead of the lent one.
fn projections() -> Decls {
    let mut source = String::from(
        "module Main exposing (..)\n\nimport Ref\nimport Resource exposing (Resource)\n\
         import ScopedRef exposing (ScopedRef)\n\ntype alias Cell = { cell : Ref Int; n : Int }\n\n\
         type Box = Box (Ref Int)\n\ntype Handle (s : Region) m a\n\n\
         type Buf (s : Region) m (n : Nat) a = Buf (Handle s m a)\n",
    );
    for (shape, ty, part) in SHAPES {
        for (form, result, body) in FORMS {
            let result = result.replace("{t}", part);
            for (prefix, lender) in [("", "ScopedRef q"), ("res_", "Resource q e")] {
                let row = if prefix.is_empty() {
                    "IO"
                } else {
                    "IO, State; e"
                };
                write!(
                    source,
                    "\n{prefix}{shape}_{form} : {lender} ({ty}) -> {part} ->{{{row}}} {result}\n\
                     let {prefix}{shape}_{form} _ x = {body}\n"
                )
                .expect("a `String` takes the text");
            }
        }
    }
    let modules = run::compile_source(&source).expect("flick-core accepts the signatures");
    run::decls(&modules)
}

fn con(ty: &str, name: &str) -> Rc<Con> {
    Rc::new(Con {
        ty: Path::new("Main", ty),
        name: name.into(),
        arity: 1,
        dicts: 0,
    })
}

/// The part of the lent `v` that stores the resource.
fn part(shape: &str) -> Term {
    let v = Term::Var("v".into());
    let c = || Term::Var("c".into());
    let arm = |pat| Arm {
        pat,
        guard: None,
        body: c(),
    };
    let bound = || Pat::Var("c".into());
    match shape {
        "cell" => v,
        "pair" => Term::Match(
            Rc::new(v),
            Rc::from([arm(Pat::Tuple(Rc::from([bound(), Pat::Wild])))]),
        ),
        "record" => Term::Field(Rc::new(v), "cell".into()),
        "adt" => Term::Match(
            Rc::new(v),
            Rc::from([arm(Pat::Con(con("Box", "Box"), Rc::from([bound()])))]),
        ),
        _ => Term::Match(
            Rc::new(v),
            Rc::from([arm(Pat::Con(con("Buf", "Buf"), Rc::from([bound()])))]),
        ),
    }
}

/// `p` returned in `form`.
fn returned(form: &str, p: Term) -> Term {
    match form {
        "bare" => p,
        "some" => Term::app(Term::konst_con(prelude("Option", "Some", 1)), p),
        "thunk" => Term::lam("_", p),
        _ => Term::List(Rc::from([p])),
    }
}

/// A part matched or projected out of the lent data, a pair, a record, an
/// ADT or a buffer, leaves the callback in no form: a lease holds its
/// region whatever its type.
#[test]
fn the_model_refuses_a_part_of_a_lease_leaving_its_callback() {
    let d = projections();
    let mut leaked = Vec::new();
    for (shape, ..) in SHAPES {
        for (form, ..) in FORMS {
            let callback = Term::lam("v", returned(form, part(shape)));
            for (prefix, lender) in [("", "ScopedRef"), ("res_", "Resource")] {
                let r = Term::Var("r".into());
                let used = Term::apps(global(lender, "use"), [r, callback.clone()]);
                let body = Term::lam("r", Term::lam("x", used));
                let name = format!("{prefix}{shape}_{form}");
                if Checker::new(&d).check_top(&body, scheme(&d, &name)).is_ok() {
                    leaked.push(name);
                }
            }
        }
    }
    assert!(
        leaked.is_empty(),
        "a part of the lease left its callback in {leaked:?}"
    );
}
