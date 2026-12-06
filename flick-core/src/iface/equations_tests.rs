//! An interface whose `type let` bodies could not have come from the
//! checker is refused, with why, before any body is evaluated.

use std::sync::Arc;

use super::validate;
use crate::iface::{self, Interface, Namespace};
use crate::ir::tests::check_text;
use crate::types::{Body, Ctor, Form, Kind, Op, Pat, Term};

const PROVIDER: &str = "module Probe exposing (Truth(..), Flag, Count, First, Positive)\n\
                        kind Truth = Yes | No\n\
                        type Helper : Truth -> Truth\n\
                        type let Helper t = if t then No else Yes\n\
                        type Flag : Truth\n\
                        type let Flag = Helper Yes\n\
                        type Count : Nat -> Nat\n\
                        type let rec Count n =\n  match n with\n  | 0 -> 0\n  | Succ m -> Count m\n\
                        type First : (Nat, Nat) -> Nat\n\
                        type let First (a, _) = a\n\
                        type Positive : Int -> Truth\n\
                        type let Positive n = if n > 0 then Yes else No\n";

fn provider() -> Interface {
    check_text("Probe", PROVIDER)
        .expect("the provider checks")
        .1
}

/// The body of the exported or carried `type let` `name`, to forge.
fn body<'i>(interface: &'i mut Interface, name: &str) -> &'i mut Body {
    let exported = (interface.exports.iter_mut())
        .filter(|e| e.entity.namespace == Namespace::Type)
        .find(|e| e.entity.name == name)
        .and_then(|e| e.definition.as_mut());
    let definition = if let Some(definition) = exported {
        definition
    } else {
        let support = (interface.support_types.iter_mut())
            .find(|s| s.entity.name == name)
            .expect("carried");
        &mut support.definition
    };
    let Form::TypeLet {
        body: Some(body), ..
    } = &mut definition.form
    else {
        panic!("`{name}` has a body")
    };
    Arc::make_mut(body)
}

/// Why the interface is refused, through validation and through reading.
fn refused(interface: &Interface) -> String {
    let why = validate(interface).expect_err("refused");
    let json = iface::write(interface).expect("written");
    assert!(
        iface::read(json.as_bytes(), "Probe").is_err(),
        "read refuses it too"
    );
    why
}

#[test]
fn the_bodies_the_checker_writes_are_accepted() {
    let interface = provider();
    assert_eq!(validate(&interface), Ok(()));
    let json = iface::write(&interface).expect("written");
    assert_eq!(iface::read(json.as_bytes(), "Probe"), Ok(interface));
}

#[test]
fn a_member_named_as_its_kind_is_accepted() {
    let text = "module Probe exposing (Game(..), Start, Score)\n\
                kind Game = Game Nat | Over\n\
                type Start : Game\n\
                type let Start = Game 0\n\
                type Score : Game -> Nat\n\
                type let Score g =\n  match g with\n  | Game n -> n\n  | Over -> 0\n";
    let interface = check_text("Probe", text).expect("the provider checks").1;
    assert_eq!(validate(&interface), Ok(()));
}

#[test]
fn a_name_no_binder_holds_is_refused() {
    let mut interface = provider();
    body(&mut interface, "Helper").term = Term::Var(3);
    assert!(refused(&interface).contains("names the binder 3 where 1 are bound"));
}

#[test]
fn an_alternative_that_binds_is_refused() {
    let mut interface = provider();
    let count = body(&mut interface, "Count");
    count.params[0] = Pat::Or(vec![Pat::Var, Pat::Any]);
    assert!(refused(&interface).contains("binds a name in an alternative"));
}

#[test]
fn a_pattern_with_another_number_of_fields_is_refused() {
    let mut interface = provider();
    body(&mut interface, "First").params[0] = Pat::Con(Ctor::Tuple(3), vec![Pat::Var, Pat::Any]);
    assert!(refused(&interface).contains("another number of fields"));
}

#[test]
fn a_parameter_pattern_of_another_kind_is_refused() {
    let mut interface = provider();
    let first = (interface.exports.iter_mut())
        .find(|e| e.entity.name == "First" && e.entity.namespace == Namespace::Type)
        .and_then(|e| e.definition.as_mut())
        .expect("exported");
    first.kind = Kind::Arrow(Box::new(Kind::Nat), Box::new(Kind::Nat));
    assert!(refused(&interface).contains("a pattern of another kind"));
}

#[test]
fn a_helper_that_does_not_travel_is_refused() {
    let mut interface = provider();
    interface
        .support_types
        .retain(|s| s.entity.name != "Helper");
    assert!(refused(&interface).contains("names `Probe.Helper`"));
}

#[test]
fn a_marker_only_the_checker_uses_is_refused() {
    let mut interface = provider();
    let positive = body(&mut interface, "Positive");
    let Term::If(condition, yes, no) = positive.term.clone() else {
        panic!("an `if`")
    };
    let Term::Op(op, a, b, _) = (*condition).clone() else {
        panic!("a comparison")
    };
    assert_eq!(op, Op::Gt);
    let forged = Term::Op(Op::Sub, a, b, "?0".to_owned());
    positive.term = Term::If(Arc::new(forged), yes, no);
    assert!(refused(&interface).contains("marks an operator with `?0`"));
}

#[test]
fn a_recursion_that_does_not_decrease_is_refused() {
    let mut interface = provider();
    let call = Term::App(
        Arc::new(Term::Let {
            module: "Probe".to_owned(),
            name: "Count".to_owned(),
        }),
        Arc::new(Term::Var(0)),
    );
    body(&mut interface, "Count").term = call;
    assert!(refused(&interface).contains("calls itself without a smaller argument"));
}
