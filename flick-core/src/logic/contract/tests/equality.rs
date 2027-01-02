//! Whether two bodies agree under a condition on their arguments, and that the
//! evidence is about these two bodies and this condition only. The conditions
//! have no arithmetic.

use std::collections::HashSet;
use std::rc::Rc;

use flick_ir::{Arith, BinOp, Num};

use crate::logic::contract::closed::{Closed, Nothing};
use crate::logic::contract::equality::{Statement, statement};
use crate::logic::contract::{
    AdmittedV2, Arm, Budgets, ContractCert, ContractFailure, ContractSpec, Difference, IntCmpOp,
    LeafCert, Pat, PathCert, RangeCert, Term, TermKind, Value, Verdict, VerifiedContracts,
    admit_v2, check_contract_cert, prove_contract, same_value,
};
use crate::logic::{Data, Ty};
use crate::source::Span;

use super::{
    FakeProgram, bin, consume_spec, global, int_lit, lang, span, span_at, t, tadd, tcmp, tdef, tif,
    tint, tlight, tsub, tvar,
};

/// `body` as a `consume available used`.
fn consume(revision: &str, body: &Term) -> Closed {
    let spec = consume_spec(span_at(1, 2), span_at(3, 4), span_at(0, 9));
    let (defs, data) = (AdmittedV2::default(), Data::new());
    Closed::new(&spec, body, &defs, &data, revision, &lang()).expect("in the domain")
}

/// `0 <= used && used <= available`.
fn allowed() -> Vec<Closed> {
    let spec = ContractSpec {
        result_ty: Ty::Bool,
        ..consume_spec(span_at(1, 2), span_at(3, 4), span_at(0, 9))
    };
    let (defs, data) = (AdmittedV2::default(), Data::new());
    let closed =
        |(clause, _): &(Term, Span)| Closed::new(&spec, clause, &defs, &data, "old", &lang());
    let clauses: Result<Vec<Closed>, _> = spec.requires.iter().map(closed).collect();
    clauses.expect("in the domain")
}

fn difference() -> Term {
    tsub(tvar("available"), tvar("used"), span())
}

/// `if used == available then 0 else available - used`.
fn branching() -> Term {
    let all = tcmp(IntCmpOp::Eq, tvar("used"), tvar("available"));
    tif(all, tint(0), difference())
}

fn compared(new: &Term, assumed: &[Closed], budgets: Budgets) -> Verdict<Difference> {
    let (old, new) = (consume("old", &branching()), consume("new", new));
    same_value(&old, &new, assumed, &lang(), budgets)
}

#[test]
fn bodies_are_compared_on_the_assumed_inputs_only() {
    let found = |new: &Term| compared(new, &allowed(), Budgets::default());
    assert_eq!(found(&difference()), Verdict::Proved);

    // `if available <= used then 1 else available - used`
    let moved = tcmp(IntCmpOp::Le, tvar("available"), tvar("used"));
    for (new, at_equal) in [
        (tvar("available"), None),
        (tif(moved, tint(1), difference()), Some(1)),
    ] {
        let Verdict::Refuted(shown) = found(&new) else {
            panic!("the bodies differ: {new:?}");
        };
        let [Value::Int(available), Value::Int(used)] = shown.input[..] else {
            panic!("{shown:?}");
        };
        assert!(0 <= used && used <= available, "{shown:?} is not allowed");
        assert_eq!(shown.baseline, Value::Int(available - used));
        assert_eq!(
            shown.candidate,
            Some(Value::Int(at_equal.unwrap_or(available)))
        );
    }

    // they agree where it is assumed, and nowhere else is claimed
    let negative = tcmp(IntCmpOp::Lt, tvar("used"), tint(0));
    let elsewhere = tif(negative, tint(7), difference());
    assert_eq!(found(&elsewhere), Verdict::Proved);
}

fn certificate(statement: &Statement) -> ContractCert {
    let Statement { spec, body, data } = statement;
    prove_contract(
        spec,
        body,
        data,
        &Nothing,
        &VerifiedContracts::new(),
        &lang(),
    )
    .expect("the bodies agree")
}

fn accepts(statement: &Statement, cert: &ContractCert) -> bool {
    let Statement { spec, body, data } = statement;
    let verified = VerifiedContracts::new();
    match check_contract_cert(spec, body, cert, data, &Nothing, &verified, &lang()) {
        Ok(()) => true,
        Err(ContractFailure::Invalid { .. }) => false,
        Err(other) => panic!("{other:?}"),
    }
}

#[test]
fn evidence_holds_of_the_statement_it_was_made_for_alone() {
    let lang = lang();
    let of = |old: &Term, new: &Term, assumed: &[Closed]| {
        let (old, new) = (consume("old", old), consume("new", new));
        statement(&old, &new, assumed, &lang).expect("integers are compared")
    };
    let (old, new) = (branching(), difference());
    let proved = of(&old, &new, &allowed());
    let cert = certificate(&proved);
    assert!(accepts(&proved, &cert));

    let off_by_one = tadd(difference(), tint(1), span());
    for (changed, what) in [
        (of(&new, &old, &allowed()), "the sides"),
        (of(&old, &off_by_one, &allowed()), "a body"),
        (of(&old, &new, &[]), "the assumption"),
    ] {
        assert!(!accepts(&changed, &cert), "{what} changed");
    }

    // a proof without one of the two branches of the baseline
    let mut dropped = cert.clone();
    let mut at = &mut dropped.root;
    while let PathCert::Range { next, .. } = at {
        at = next;
    }
    let PathCert::Branch { then_branch, .. } = at else {
        panic!("the baseline has a branch: {at:?}");
    };
    **then_branch = PathCert::Dead(LeafCert::Trivial);
    assert!(!accepts(&proved, &dropped));

    // the difference is in range only with what is assumed
    let mut loose = cert;
    let trivial = || LeafCert::Trivial;
    let (lower, upper) = (trivial(), trivial());
    *range(&mut loose.root).expect("a difference is taken") = RangeCert { lower, upper };
    assert!(!accepts(&proved, &loose));
}

/// The first proof that an `Int` stays in its range.
fn range(at: &mut PathCert) -> Option<&mut RangeCert> {
    match at {
        PathCert::Range { cert, .. } => Some(cert),
        PathCert::Branch {
            then_branch,
            else_branch,
        } => range(then_branch).or_else(|| range(else_branch)),
        PathCert::And(all) => all.iter_mut().find_map(range),
        _ => None,
    }
}

#[test]
fn a_spent_budget_says_nothing_and_ends_soon() {
    let steps = Budgets {
        max_steps: 5,
        ..Budgets::default()
    };
    assert_eq!(
        compared(&difference(), &allowed(), steps),
        Verdict::Exhausted
    );
    // each of these constants names the one before twice
    let mut program = FakeProgram::default();
    program.add_value("App", "c0", int_lit(0));
    for n in 1..60 {
        let before = || global("App", &format!("c{}", n - 1));
        let twice = bin(BinOp::Arith(Arith::Add, Num::Int), before(), before());
        program.add_value("App", &format!("c{n}"), twice);
    }
    let spec = consume_spec(span_at(1, 2), span_at(3, 4), span_at(0, 9));
    let body = tdef("App", "c59");
    let defs = admit_v2(&[&body], &program, &HashSet::<_>::new(), &lang(), span());
    let defs = defs.expect("no constant names itself");
    let closed = Closed::new(&spec, &body, &defs, &Data::new(), "old", &lang());
    assert!(matches!(closed, Err(ContractFailure::Exhausted { .. })));
}

#[test]
fn a_closed_term_without_the_declaration_of_a_type_is_refused() {
    let any = Arm {
        pat: Pat::Wild,
        body: tint(1),
    };
    let body = t(TermKind::Match(Rc::new(tlight("Red")), vec![any].into()));
    let spec = consume_spec(span_at(1, 2), span_at(3, 4), span_at(0, 9));
    let (defs, data) = (AdmittedV2::default(), Data::new());
    let closed = Closed::new(&spec, &body, &defs, &data, "old", &lang());
    let Err(ContractFailure::Refused(refused)) = closed else {
        panic!("{closed:?}");
    };
    assert_eq!(refused.why, "the type `Light` is outside the domain");
}

#[test]
fn a_type_without_equality_is_not_compared() {
    let mut spec = consume_spec(span_at(1, 2), span_at(3, 4), span_at(0, 9));
    spec.result_ty = Ty::Fun(Box::new(Ty::Int), Box::new(Ty::Int));
    let (defs, data) = (AdmittedV2::default(), Data::new());
    let closed = Closed::new(&spec, &tvar("used"), &defs, &data, "old", &lang());
    assert!(matches!(closed, Err(ContractFailure::Refused(_))));
}
