//! A callback's own capture row (`(a^u -> b)^c` read as
//! `(forall u. a^u -> b)^c`) bounds its parameter only while the callback
//! is checked: an inline callback types as its named, signed form.

use std::rc::Rc;

use super::{Checker, TypeError};
use crate::decls::Decls;
use crate::syntax::{Lit, Path, Term};
use crate::types::{Caps, Kind, Scheme, Stage, Type, Var};

fn var(n: &str) -> Type {
    Type::Var(Var::Named(n.into()))
}

fn row(n: &str) -> Caps {
    Caps::var(Var::Named(n.into()))
}

fn thunk(t: Type) -> Type {
    Type::fun(Type::con("Prelude", "Unit"), Stage::Pure, t)
}

fn global(name: &str) -> Term {
    Term::Global(Path::new("App", name))
}

fn call(f: &str, args: Vec<Term>) -> Term {
    args.into_iter().fold(global(f), Term::app)
}

fn x() -> Term {
    Term::Var("x".into())
}

/// `(∀u. p^u -> x)`, a callback with its own row `u`.
fn callback(p: Type) -> Type {
    Type::Forall(Rc::new(Scheme::new(
        vec![("u".into(), Kind::Captures)],
        Type::fun(p, Stage::Pure, var("x")),
    )))
}

/// `with : ∀a x. a -> (∀u. a^<=u -> x) -> x`,
/// `apply_own : ∀a x. (∀u. a^<=u -> x) -> a -> x`, its callback first,
/// `with_thunk : ∀x. (Unit -> Int) -> (∀u. (Unit -> Int)^u -> x) -> x` and
/// `keep : ∀c b. b^<=c -> (Unit -> b)^c`, which bounds what it keeps.
fn decls() -> Decls {
    let int = Type::con("Prelude", "Int");
    let generic = callback(Type::Bounded(Rc::new(var("a")), row("u")));
    let closure = callback(Type::Captured(Rc::new(thunk(int.clone())), row("u")));
    let mut d = Decls::default();
    let mut value = |name: &str, vars: &[(&str, Kind)], body: Type| {
        let vars = vars.iter().map(|(n, k)| ((*n).into(), k.clone())).collect();
        d.values
            .insert(Path::new("App", name), Scheme::new(vars, body));
    };
    value(
        "with",
        &[("a", Kind::Type), ("x", Kind::Type)],
        Type::fun(
            var("a"),
            Stage::Pure,
            Type::fun(generic, Stage::Pure, var("x")),
        ),
    );
    value(
        "apply_own",
        &[("a", Kind::Type), ("x", Kind::Type)],
        Type::fun(
            callback(Type::Bounded(Rc::new(var("a")), row("u"))),
            Stage::Pure,
            Type::fun(var("a"), Stage::Pure, var("x")),
        ),
    );
    value(
        "with_thunk",
        &[("x", Kind::Type)],
        Type::fun(
            thunk(int),
            Stage::Pure,
            Type::fun(closure, Stage::Pure, var("x")),
        ),
    );
    value(
        "keep",
        &[("c", Kind::Captures), ("b", Kind::Type)],
        Type::fun(
            Type::Bounded(Rc::new(var("b")), row("c")),
            Stage::Pure,
            Type::Captured(Rc::new(thunk(var("b"))), row("c")),
        ),
    );
    d
}

fn check(body: &Term, vars: &[&str], signature: Type) -> Result<(), TypeError> {
    let vars = vars.iter().map(|n| ((*n).into(), Kind::Type)).collect();
    Checker::new(&decls()).check_top(body, &Scheme::new(vars, signature))
}

/// `fun y -> keep (with y (fun x -> [x]))` gives `Unit -> List a`, as with
/// a named callback `List a` fixes: `[x]` holds a generic value of `a`, and
/// the callback's `u` does not reach `keep`'s bound.
#[test]
fn an_inline_callback_result_keeps_none_of_its_own_row() {
    let inline = Term::lam("x", Term::List(vec![x()].into()));
    let body = Term::lam(
        "y",
        call(
            "keep",
            vec![call("with", vec![Term::Var("y".into()), inline])],
        ),
    );
    let list = Type::app(Type::con("Prelude", "List"), var("a"));
    assert_eq!(
        check(&body, &["a"], Type::fun(var("a"), Stage::Pure, thunk(list))),
        Ok(())
    );
}

/// `fun g -> with_thunk g (fun x -> x)`: the closure `x` holds the
/// callback's own row, so it cannot be the bare `Unit -> Int` it returns.
#[test]
fn an_inline_callback_cannot_return_its_closure_parameter() {
    let int = || Type::con("Prelude", "Int");
    let body = Term::lam(
        "g",
        call(
            "with_thunk",
            vec![Term::Var("g".into()), Term::lam("x", x())],
        ),
    );
    let checked = check(
        &body,
        &[],
        Type::fun(thunk(int()), Stage::Pure, thunk(int())),
    );
    let error = checked.expect_err("the callback's row left it");
    assert_eq!(error.rule, "≤-Cap", "{error}");
    assert!(error.message.contains("{u'"), "{error}");
}

/// `apply_own (fun x -> fun _ -> x) "text"`: the closure the callback
/// returns over its parameter has the argument's type, `Unit -> String`,
/// though the callback is checked first, as flick-core gives it.
#[test]
fn a_closure_over_a_callback_parameter_has_the_argument_type() {
    let body = || {
        let closure = Term::lam("x", Term::lam("_", x()));
        let text = Term::Lit(Lit::String("text".into()));
        call("apply_own", vec![closure, text])
    };
    let string = Type::con("Prelude", "String");
    assert_eq!(check(&body(), &[], thunk(string)), Ok(()));
    let error = check(&body(), &[], thunk(Type::con("Prelude", "Int")))
        .expect_err("a String is not an Int");
    assert_eq!(error.rule, "≡", "{error}");
}
