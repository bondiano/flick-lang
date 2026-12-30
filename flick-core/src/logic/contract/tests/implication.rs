//! Whether clauses follow from others, and that the evidence is about these
//! clauses only. Each expectation is worked out from the values themselves.

use std::slice::from_ref;

use crate::logic::contract::closed::{Closed, Nothing};
use crate::logic::contract::equality::Statement;
use crate::logic::contract::implication::statement;
use crate::logic::contract::{
    AdmittedV2, Budgets, ContractCert, ContractFailure, ContractSpec, INT_MAX, INT_MIN, IntCmpOp,
    Term, Value, Verdict, VerifiedContracts, check_contract_cert, follow, prove_contract,
};
use crate::logic::{Data, DataDecl, Ty};

use super::{lang, span, span_at, tadd, tand, tbool, tcmp, tif, tint, tor, tvar};

fn spec(params: &[(&str, Ty)]) -> ContractSpec {
    ContractSpec {
        module: "App".into(),
        name: "f".into(),
        decl_span: span_at(0, 9),
        contract_span: span_at(0, 9),
        params: (params.iter())
            .map(|(name, ty)| ((*name).into(), ty.clone()))
            .collect(),
        result_ty: Ty::Bool,
        requires: Vec::new(),
        ensures: Vec::new(),
    }
}

fn clause(params: &[(&str, Ty)], body: &Term) -> Closed {
    let (defs, data) = (AdmittedV2::default(), Data::new());
    Closed::new(&spec(params), body, &defs, &data, "old", &lang()).expect("in the domain")
}

fn found(given: &[Closed], shown: &[Closed]) -> Verdict<Vec<Value>> {
    follow(given, shown, &lang(), Budgets::default())
}

/// A clause about one integer.
fn of_int(body: &Term) -> Closed {
    clause(&[("n", Ty::Int)], body)
}

fn compare(op: IntCmpOp, right: i128) -> Closed {
    of_int(&tcmp(op, tvar("n"), tint(right)))
}

#[test]
fn every_implication_of_two_flags_is_the_one_of_its_truth_table() {
    // bit `2 * a + b` of a table is what the clause says of `a` and `b`
    let table = |bits: u8| {
        let row = |at: u8| tbool(bits >> at & 1 == 1);
        let of = |a: u8| tif(tvar("b"), row(2 * a + 1), row(2 * a));
        clause(
            &[("a", Ty::Bool), ("b", Ty::Bool)],
            &tif(tvar("a"), of(1), of(0)),
        )
    };
    for given in 0..16_u8 {
        for shown in 0..16_u8 {
            match found(&[table(given)], &[table(shown)]) {
                Verdict::Proved => assert_eq!(given & !shown, 0, "{given:04b} {shown:04b}"),
                Verdict::Refuted(input) => {
                    let [Value::Bool(a), Value::Bool(b)] = input[..] else {
                        panic!("{input:?}");
                    };
                    let row = 2 * u8::from(a) + u8::from(b);
                    assert_eq!((given >> row & 1, shown >> row & 1), (1, 0));
                }
                open => panic!("{given:04b} {shown:04b}: {open:?}"),
            }
        }
    }
}

#[test]
fn integers_are_decided_up_to_the_ends_of_their_range() {
    use IntCmpOp::{Ge, Gt, Le, Lt};
    let next = |op, right| of_int(&tcmp(op, tadd(tvar("n"), tint(1), span()), tint(right)));
    let only = |n| Verdict::Refuted(vec![Value::Int(n)]);
    for (given, shown, expected) in [
        (vec![], compare(Le, INT_MAX), Verdict::Proved),
        (vec![], compare(Ge, INT_MIN), Verdict::Proved),
        (vec![], compare(Lt, INT_MAX), only(INT_MAX)),
        (vec![], compare(Gt, INT_MIN), only(INT_MIN)),
        (vec![compare(Ge, 3)], compare(Gt, 2), Verdict::Proved),
        (
            vec![compare(Ge, 3), compare(Le, 4)],
            compare(Gt, 3),
            only(3),
        ),
        // over the integers, also where the sum is no `Int`
        (vec![compare(Ge, 0)], next(Gt, 0), Verdict::Proved),
        (vec![next(Gt, 0)], compare(Ge, 0), Verdict::Proved),
        (vec![], next(Le, INT_MAX), only(INT_MAX)),
    ] {
        assert_eq!(found(&given, from_ref(&shown)), expected, "{shown:?}");
    }
}

#[test]
fn nothing_to_show_follows_and_each_of_several_clauses_has_to() {
    let never = || of_int(&tbool(false));
    assert_eq!(found(&[], &[]), Verdict::Proved);
    assert_eq!(found(&[compare(IntCmpOp::Ge, 3)], &[]), Verdict::Proved);
    // no value meets what is given
    assert_eq!(found(&[never()], &[never()]), Verdict::Proved);
    let shown = [compare(IntCmpOp::Ge, 0), compare(IntCmpOp::Lt, 9)];
    let given = [compare(IntCmpOp::Ge, 1), compare(IntCmpOp::Le, 9)];
    assert_eq!(found(&given, &shown), Verdict::Refuted(vec![Value::Int(9)]));
}

#[test]
fn values_are_matched_by_position_and_not_by_name() {
    let two = |first: &str, second: &str, body: &Term| {
        clause(&[(first, Ty::Int), (second, Ty::Int)], body)
    };
    let below = |left: &str, right: &str| tcmp(IntCmpOp::Lt, tvar(left), tvar(right));
    let given = [two("a", "b", &below("a", "b"))];
    assert_eq!(
        found(&given, &[two("b", "a", &below("b", "a"))]),
        Verdict::Proved
    );
    let turned = found(&given, &[two("b", "a", &below("a", "b"))]);
    let Verdict::Refuted(input) = turned else {
        panic!("{turned:?}");
    };
    assert!(matches!(input[..], [Value::Int(a), Value::Int(b)] if a < b));
    // one that is given may know fewer of them
    let first = [clause(
        &[("a", Ty::Int)],
        &tcmp(IntCmpOp::Eq, tvar("a"), tint(4)),
    )];
    let shown = tor(
        below("x", "$unused1"),
        tcmp(IntCmpOp::Eq, tvar("x"), tint(4)),
    );
    assert_eq!(
        found(&first, &[two("x", "$unused1", &shown)]),
        Verdict::Proved
    );
}

#[test]
fn a_type_that_the_signature_does_not_name_is_of_one_revision() {
    let mut data = Data::new();
    for (name, constructor) in [("Size", "Large"), ("State", "Low")] {
        let declared = DataDecl {
            params: Vec::new(),
            constructors: vec![(constructor.into(), Vec::new())],
            recursive: false,
        };
        data.insert(("App".into(), name.into()), declared);
    }
    let size = Ty::Data {
        module: "App".into(),
        name: "Size".into(),
        args: Vec::new(),
    };
    let spec = spec(&[("size", size)]);
    let names = |revision: &str| -> Vec<(String, String)> {
        let none = AdmittedV2::default();
        let closed = Closed::new(&spec, &tbool(true), &none, &data, revision, &lang());
        closed
            .expect("in the domain")
            .data
            .iter()
            .map(|(key, _)| key.clone())
            .collect()
    };
    // a clause of the other revision that names `App.State` keeps its own
    let key = |module: &str, name: &str| (module.to_owned(), name.to_owned());
    for revision in ["baseline", "candidate"] {
        let mut names = names(revision);
        names.sort();
        let own = key(&format!("{revision} App"), "State");
        assert_eq!(names, [key("App", "Size"), own]);
    }
}

fn certificate(statement: &Statement) -> ContractCert {
    let Statement { spec, body, data } = statement;
    let none = VerifiedContracts::new();
    prove_contract(spec, body, data, &Nothing, &none, &lang()).expect("it follows")
}

fn accepts(statement: &Statement, cert: &ContractCert) -> bool {
    let Statement { spec, body, data } = statement;
    let none = VerifiedContracts::new();
    match check_contract_cert(spec, body, cert, data, &Nothing, &none, &lang()) {
        Ok(()) => true,
        Err(ContractFailure::Invalid { .. }) => false,
        Err(other) => panic!("{other:?}"),
    }
}

#[test]
fn evidence_holds_of_the_clauses_it_was_made_for_alone() {
    use IntCmpOp::{Ge, Le};
    let within = |low, high| {
        let low = tcmp(Ge, tvar("n"), tint(low));
        of_int(&tand(low, tcmp(Le, tvar("n"), tint(high))))
    };
    let of = |given: &[Closed], shown: Closed| statement(given, &[shown]).expect("a clause");
    let proved = of(&[within(2, 5)], within(0, 9));
    let cert = certificate(&proved);
    assert!(accepts(&proved, &cert));
    for (changed, what) in [
        (of(&[within(0, 9)], within(2, 5)), "the sides"),
        (of(&[within(2, 5)], within(3, 9)), "what is shown"),
        (of(&[within(2, 10)], within(0, 9)), "what is given"),
        (of(&[], within(0, 9)), "nothing is given"),
    ] {
        assert!(!accepts(&changed, &cert), "{what}");
    }
}

#[test]
fn a_spent_budget_says_nothing() {
    let steps = Budgets {
        max_steps: 2,
        ..Budgets::default()
    };
    let shown = [compare(IntCmpOp::Lt, 0)];
    assert_eq!(follow(&[], &shown, &lang(), steps), Verdict::Exhausted);
}
