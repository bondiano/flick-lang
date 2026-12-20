//! The model refuses, by its own rules, a value `ScopedRef.use` lends that
//! leaves its callback (`docs/formal/regions.md`, "A region bound holds its
//! region in generic code"). flick-core lowers no module with errors, so each
//! leak is checked against a signature flick-core accepted with a body that
//! leaks nothing, written here as the model's term.

use flick_model::check::Checker;
use flick_model::decls::Decls;
use flick_model::run;
use flick_model::syntax::{Path, Term};
use flick_model::types::Scheme;

const SOURCE: &str = r"module App exposing (..)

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
    &d.values[&Path::new("App", name)]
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

/// The callback may read the cell, and a copy of a `String` may leave it.
#[test]
fn the_model_lets_a_callback_use_its_lease() {
    let d = decls();
    let read = Term::lam("x", Term::app(global("Ref", "get"), x()));
    let checked = Checker::new(&d).check_top(&lent(read), scheme(&d, "read"));
    assert!(checked.is_ok(), "{checked:?}");
    let copied = lent(Term::lam("x", x()));
    let checked = Checker::new(&d).check_top(&copied, scheme(&d, "copied"));
    assert!(checked.is_ok(), "{checked:?}");
}
