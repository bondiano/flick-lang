//! Issue #1657: `<`, `<=`, `>`, `>=` order every type with `Ord`, as
//! flick-core's `settle_operator` types them and the builds run them through
//! `compare`: records by sorted label, tuples, lists, `Unit`, `Bool` and
//! `Option`. A function, even inside a record, has no `Ord`.

use std::rc::Rc;

use flick_model::check::Checker;
use flick_model::eval::{Machine, Outcome};
use flick_model::native::prelude;
use flick_model::syntax::{Lit, Name, Prim, Term};

use crate::props::GEN;

fn record(fields: &[(&str, Term)]) -> Term {
    Term::Record(
        fields
            .iter()
            .map(|(l, v)| (Name::from(*l), v.clone()))
            .collect(),
    )
}

fn pair(a: Term, b: Term) -> Term {
    Term::Tuple(Rc::from([a, b]))
}

fn int(n: i32) -> Term {
    Term::Lit(Lit::Int(n))
}

fn float(x: f64) -> Term {
    Term::Lit(Lit::Float(x))
}

fn some(x: Term) -> Term {
    Term::app(Term::konst_con(prelude("Option", "Some", 1)), x)
}

fn none() -> Term {
    Term::konst_con(prelude("Option", "None", 0))
}

fn op(p: Prim, a: Term, b: Term) -> Term {
    Term::apps(Term::prim(p), [a, b])
}

/// The type the model gives `e` with the declarations of the generator's
/// programs, or its error.
fn typed(e: &Term) -> Result<String, String> {
    GEN.with(|(d, _)| {
        Checker::new(d)
            .infer_top(e)
            .map(|(t, _)| t.to_string())
            .map_err(|e| e.to_string())
    })
}

fn value(e: Term) -> bool {
    GEN.with(|(_, program)| match Machine::new(program, 10_000).run(e) {
        Outcome::Value(Term::Lit(Lit::Bool(b))) => b,
        other => panic!("expected a Bool, got {other:?}"),
    })
}

/// The program `checkers_agree` found: flick-core accepts it, so the model
/// must, and it holds because `""` comes before `"x"`.
#[test]
fn a_record_of_a_pair_and_an_int_is_ordered() {
    let r = |s: &str| {
        record(&[
            ("a", pair(Term::Lit(Lit::Unit), Term::string(s))),
            ("b", int(0)),
        ])
    };
    let lt = op(Prim::Lt, r(""), r("x"));
    assert_eq!(typed(&lt).as_deref(), Ok("Bool"));
    assert!(value(lt));
}

/// Labels are compared in sorted order, not as written: `a` decides here.
#[test]
fn a_record_compares_its_sorted_labels_first() {
    let lt = op(
        Prim::Lt,
        record(&[("z", int(9)), ("a", int(1))]),
        record(&[("a", int(2)), ("z", int(0))]),
    );
    assert_eq!(typed(&lt).as_deref(), Ok("Bool"));
    assert!(value(lt));
}

/// Fields go through `compare`, where `NaN` is equal to itself and above
/// every number, while `<` on two floats leaves `NaN` unordered.
#[test]
fn a_nan_field_orders_last_as_compare_does() {
    let nan = |p| {
        op(
            p,
            record(&[("a", float(1.0))]),
            record(&[("a", float(f64::NAN))]),
        )
    };
    assert!(value(nan(Prim::Lt)));
    assert!(!value(nan(Prim::Ge)));
    let same = op(
        Prim::Le,
        pair(float(f64::NAN), int(1)),
        pair(float(f64::NAN), int(1)),
    );
    assert!(value(same));
    assert!(!value(op(Prim::Lt, float(1.0), float(f64::NAN))));
}

/// `Unit`, `Bool`, `Option` and lists have instances of `Ord` in
/// `packages/core`: `None` before `Some`, a shorter prefix first.
#[test]
fn prelude_types_with_ord_are_ordered() {
    let unit = || Term::Lit(Lit::Unit);
    let cases = [
        (op(Prim::Le, unit(), unit()), true),
        (op(Prim::Lt, Term::bool(false), Term::bool(true)), true),
        (op(Prim::Lt, none(), some(int(0))), true),
        (op(Prim::Gt, some(int(2)), some(int(1))), true),
        (
            op(
                Prim::Lt,
                Term::List(Rc::from([int(1)])),
                Term::List(Rc::from([int(1), int(0)])),
            ),
            true,
        ),
        (
            op(
                Prim::Lt,
                Term::List(Rc::from([int(2)])),
                Term::List(Rc::from([int(1), int(0)])),
            ),
            false,
        ),
    ];
    for (e, expected) in cases {
        assert_eq!(typed(&e).as_deref(), Ok("Bool"), "{e:?}");
        assert_eq!(value(e.clone()), expected, "{e:?}");
    }
}

/// flick-core reports `FLICK-C001 no instance for Ord` for a function and
/// for a record holding one.
#[test]
fn a_function_has_no_order_even_in_a_record() {
    let f = || Term::lam("y", int(0));
    let field = |e| record(&[("a", e), ("b", int(0))]);
    for e in [op(Prim::Lt, f(), f()), op(Prim::Lt, field(f()), field(f()))] {
        let error = typed(&e).expect_err("no Ord");
        assert!(error.contains("(Prim)"), "{error}");
    }
}
