//! A callback's own region (`(forall t. a^t -> x)`, as `ScopedRef.use`
//! hands out its value) makes its parameter a lease: the value cannot leave
//! the callback unless its type holds nothing, though the callback may use
//! it.

use std::rc::Rc;

use super::{Checker, TypeError};
use crate::decls::Decls;
use crate::syntax::{Lit, Path, Term};
use crate::types::{Caps, Kind, Scheme, Stage, Type, Var};

fn var(n: &str) -> Type {
    Type::Var(Var::Named(n.into()))
}

fn int() -> Type {
    Type::con("Prelude", "Int")
}

fn thunk(t: Type) -> Type {
    Type::fun(Type::con("Prelude", "Unit"), Stage::Pure, t)
}

fn call(f: &str, args: Vec<Term>) -> Term {
    args.into_iter()
        .fold(Term::Global(Path::new("App", f)), Term::app)
}

fn x() -> Term {
    Term::Var("x".into())
}

fn y() -> Term {
    Term::Var("y".into())
}

/// `lease : ∀a x. a -> (∀t. a^<=t -> x) -> x`, with `t` a region, and
/// `observe : ∀b. b -> Int`, which uses what it is given.
fn decls() -> Decls {
    let mut d = Decls::default();
    let callback = Type::Forall(Rc::new(Scheme::new(
        vec![("t".into(), Kind::Region)],
        Type::fun(
            Type::Bounded(Rc::new(var("a")), Caps::atom(Var::Named("t".into()))),
            Stage::Pure,
            var("x"),
        ),
    )));
    let lease = Type::fun(
        var("a"),
        Stage::Pure,
        Type::fun(callback, Stage::Pure, var("x")),
    );
    let vars = vec![("a".into(), Kind::Type), ("x".into(), Kind::Type)];
    d.values
        .insert(Path::new("App", "lease"), Scheme::new(vars, lease));
    let observe = Type::fun(var("b"), Stage::Pure, int());
    d.values.insert(
        Path::new("App", "observe"),
        Scheme::new(vec![("b".into(), Kind::Type)], observe),
    );
    d
}

fn check(body: &Term, vars: &[&str], signature: Type) -> Result<(), TypeError> {
    let vars = vars.iter().map(|n| ((*n).into(), Kind::Type)).collect();
    Checker::new(&decls()).check_top(body, &Scheme::new(vars, signature))
}

fn leaked(body: &Term, vars: &[&str], signature: Type) {
    let error = check(body, vars, signature).expect_err("the lease left its callback");
    assert_eq!(error.rule, "≤-Cap", "{error}");
}

/// `fun y -> lease y (fun x -> fun _ -> x)`: a closure over the lease.
#[test]
fn a_closure_cannot_keep_a_lease() {
    let callback = Term::lam("x", Term::lam("_", x()));
    let body = Term::lam("y", call("lease", vec![y(), callback]));
    leaked(
        &body,
        &["a"],
        Type::fun(var("a"), Stage::Pure, thunk(var("a"))),
    );
}

/// `fun y -> lease y (fun x -> [x])`: data holding the lease.
#[test]
fn data_cannot_keep_a_lease() {
    let callback = Term::lam("x", Term::List(vec![x()].into()));
    let body = Term::lam("y", call("lease", vec![y(), callback]));
    let list = Type::app(Type::con("Prelude", "List"), var("a"));
    leaked(&body, &["a"], Type::fun(var("a"), Stage::Pure, list));
}

/// `lease 1 (fun x -> x)`: a scalar is a copy no release can change, which
/// may leave its callback.
#[test]
fn a_lease_of_a_scalar_may_be_returned() {
    let callback = Term::lam("x", x());
    let body = call("lease", vec![Term::Lit(Lit::Int(1)), callback]);
    assert_eq!(check(&body, &[], int()), Ok(()));
}

/// `fun y -> lease y (fun x -> x)` at `Ref Int`: a cell its release may still
/// write is a lease, though its type shows no region.
#[test]
fn a_lease_of_a_cell_cannot_be_returned() {
    let body = Term::lam("y", call("lease", vec![y(), Term::lam("x", x())]));
    let cell = Type::Ref(Rc::new(int()));
    leaked(&body, &[], Type::fun(cell.clone(), Stage::Pure, cell));
}

/// `fun y -> lease y (fun x -> observe x)` and `lease 1 (fun x -> 0)`: the
/// callback uses the lease, or returns what it does not hold.
#[test]
fn a_callback_may_use_its_lease() {
    let used = Term::lam("x", call("observe", vec![x()]));
    let body = Term::lam("y", call("lease", vec![y(), used]));
    assert_eq!(
        check(&body, &["a"], Type::fun(var("a"), Stage::Pure, int())),
        Ok(())
    );
    let ignored = Term::lam("x", Term::Lit(Lit::Int(0)));
    let body = call("lease", vec![Term::Lit(Lit::Int(1)), ignored]);
    assert_eq!(check(&body, &[], int()), Ok(()));
}
