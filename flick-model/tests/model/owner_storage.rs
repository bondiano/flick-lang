//! The model refuses, by its own rules, code under `^{}` that captures a
//! value of generic code whose qualifier bounds only its regions: the value
//! may be a cell (`docs/formal/regions.md`, "A bound on a value says nothing
//! of owner storage"). flick-core lowers no module with errors, so each leak
//! is the model's term under a signature whose own body captures nothing.

use flick_model::check::Checker;
use flick_model::run;
use flick_model::syntax::{Lit, Path, Term};

const SOURCE: &str = r"module Main exposing (..)

variable : a^{} -> (Unit -> Int)^{}
let variable _ = fun () -> 0

in_scope : a^{s} -> (Unit -> Int)^{}
let in_scope _ = fun () -> 0

data : (Option a)^{} -> (Unit -> Int)^{}
let data _ = fun () -> 0

applied : (f a)^{} -> (Unit -> Int)^{}
let applied _ = fun () -> 0

sent : Send a => a^{} -> (Unit -> Int)^{}
let sent _ = fun () -> 0

code : (Option (Unit -> a))^{} -> (Unit -> Int)^{}
let code _ = fun () -> 0
";

/// `fun x -> fun _ -> (fun _ -> 0) x`.
fn captures() -> Term {
    let used = Term::app(
        Term::lam("_", Term::Lit(Lit::Int(0))),
        Term::Var("x".into()),
    );
    Term::lam("x", Term::lam("_", used))
}

fn check(name: &str) -> bool {
    let modules = run::compile_source(SOURCE).expect("flick-core accepts the signatures");
    let decls = run::decls(&modules);
    let scheme = &decls.values[&Path::new("Main", name)];
    Checker::new(&decls).check_top(&captures(), scheme).is_ok()
}

#[test]
fn closed_code_captures_no_value_that_may_be_a_cell() {
    for name in ["variable", "in_scope", "data", "applied"] {
        assert!(!check(name), "`{name}` hides a cell");
    }
}

#[test]
fn closed_code_captures_what_is_sent_or_holds_closed_code() {
    for name in ["code", "sent"] {
        assert!(check(name), "`{name}` holds no cell");
    }
}
