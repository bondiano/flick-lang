//! Calls in a clause. A clause computes over the integers, so an argument may
//! be no `Int`, and a callee's contract says nothing of such a call.

use super::super::{
    ContractCert, ContractFailure, ContractSpec, INT_MAX, IntCmpOp, PathCert, Term, TermKind,
    VerifiedContracts, check_contract_cert, prove_contract,
};
use super::{
    FakeProgram, bin, int_lit, lang, span, span_at, t, tadd, tand, tapp, tcmp, tdef, tint, tlam,
    tvar,
};
use crate::diagnostics::codes;
use crate::logic::term::tuple;
use crate::logic::{Data, Def, TUPLES, Ty};
use flick_ir::{Arith, BinOp, Dict, Expr, Num};
use std::rc::Rc;

fn at_most(x: Term, n: i128) -> Term {
    tcmp(IntCmpOp::Le, x, tint(n))
}

fn is_zero(x: Term) -> Term {
    tcmp(IntCmpOp::Eq, x, tint(0))
}

fn spec(name: &str, param: (&str, Ty), requires: Vec<Term>, ensure: Term) -> ContractSpec {
    ContractSpec {
        module: "App".into(),
        name: name.into(),
        decl_span: span_at(0, 9),
        contract_span: span_at(0, 9),
        params: vec![(param.0.into(), param.1)],
        result_ty: Ty::Int,
        requires: requires.into_iter().map(|r| (r, span_at(1, 2))).collect(),
        ensures: vec![(tlam("r", ensure), span_at(3, 4))],
    }
}

/// `bounded x = 0` with `ensure (fun r -> r == 0 && x <= 2147483647)`, true of
/// each `Int`.
fn bounded() -> VerifiedContracts {
    let mut verified = VerifiedContracts::new();
    let bounded = spec(
        "bounded",
        ("x", Ty::Int),
        vec![],
        tand(is_zero(tvar("r")), at_most(tvar("x"), INT_MAX)),
    );
    verified
        .prove_and_record(
            &bounded,
            &tint(0),
            &Data::new(),
            &FakeProgram::default(),
            &lang(),
        )
        .expect("every `Int` is bounded");
    verified
}

/// `f y = 0` with `ensure (fun r -> bounded (y + 1) == 0 && y <= 2147483646)`,
/// false at `2147483647`.
fn wrong(requires: Vec<Term>) -> ContractSpec {
    let call = tapp(
        tdef("App", "bounded"),
        tadd(tvar("y"), tint(1), span()),
        span_at(5, 6),
    );
    let ensure = tand(is_zero(call), at_most(tvar("y"), INT_MAX - 1));
    spec("f", ("y", Ty::Int), requires, ensure)
}

fn prove(
    spec: &ContractSpec,
    verified: &VerifiedContracts,
) -> Result<ContractCert, ContractFailure> {
    let (data, program) = (Data::new(), FakeProgram::default());
    prove_contract(spec, &tint(0), &data, &program, verified, &lang())
}

/// `cert` with no range proof in front of a call's preconditions.
fn without_ranges(cert: &PathCert) -> PathCert {
    let go = |c: &PathCert| Box::new(without_ranges(c));
    match cert {
        PathCert::Range { next, .. } => without_ranges(next),
        PathCert::Call { callee, pre, post } => PathCert::Call {
            callee: callee.clone(),
            pre: go(pre),
            post: go(post),
        },
        PathCert::Branch {
            then_branch,
            else_branch,
        } => PathCert::Branch {
            then_branch: go(then_branch),
            else_branch: go(else_branch),
        },
        PathCert::And(parts) => PathCert::And(parts.iter().map(without_ranges).collect()),
        other => other.clone(),
    }
}

#[test]
fn a_clause_assumes_a_contract_only_of_int_arguments() {
    let verified = bounded();
    let failure = prove(&wrong(vec![]), &verified).expect_err("false at the largest `Int`");
    let diagnostic = failure.diagnostic("f");
    assert_eq!(diagnostic.code, codes::T088);
    assert_eq!(
        diagnostic.message,
        "an argument of `bounded` may leave the range of `Int` \
         (`-2147483648..=2147483647`) at this call, e.g. when `y = 2147483647`"
    );

    // the same clause where each argument is an `Int`
    let guarded = wrong(vec![at_most(tvar("y"), INT_MAX - 1)]);
    let cert = prove(&guarded, &verified).expect("`y + 1` is an `Int`");
    let check = |spec: &ContractSpec, root: PathCert| {
        let cert = ContractCert {
            root,
            ..cert.clone()
        };
        let (data, program) = (Data::new(), FakeProgram::default());
        check_contract_cert(spec, &tint(0), &cert, &data, &program, &verified, &lang())
    };
    check(&guarded, cert.root.clone()).expect("the kernel accepts it");
    let missing = check(&guarded, without_ranges(&cert.root)).expect_err("no range proof");
    assert_eq!(missing.diagnostic("f").code, codes::T083, "{missing:?}");
    let other = check(&wrong(vec![]), cert.root.clone()).expect_err("a proof of another path");
    assert_eq!(other.diagnostic("f").code, codes::T083, "{other:?}");
}

#[test]
fn an_int_inside_an_argument_is_one_too() {
    let pair = Ty::Data {
        module: TUPLES.into(),
        name: String::new(),
        args: vec![Ty::Int, Ty::Int],
    };
    let mut verified = VerifiedContracts::new();
    let any = spec("any", ("p", pair), vec![], is_zero(tvar("r")));
    let (data, program) = (Data::new(), FakeProgram::default());
    verified
        .prove_and_record(&any, &tint(0), &data, &program, &lang())
        .expect("a constant");
    let con = tapp(t(TermKind::Con(tuple(2))), tint(0), span());
    let arg = tapp(con, tadd(tvar("y"), tint(1), span()), span());
    let ensure = is_zero(tapp(tdef("App", "any"), arg, span_at(5, 6)));
    let failure = prove(&spec("f", ("y", Ty::Int), vec![], ensure), &verified)
        .expect_err("a field past the largest `Int`");
    assert_eq!(failure.diagnostic("f").code, codes::T088, "{failure:?}");
}

#[test]
fn a_method_of_a_class_may_not_compute_in_a_clause() {
    let of = |weight: Expr| {
        let mut program = FakeProgram::default();
        let methods = vec![("weight".into(), weight)];
        program.add_instance("App", "Weighed Int", ("App", "Weighed"), methods);
        program
    };
    let dict = Dict::Instance {
        module: "App".into(),
        name: "Weighed Int".into(),
        args: Vec::new(),
    };
    let weight = t(TermKind::Def(Rc::new(Def::Method {
        dict,
        name: "weight".into(),
    })));
    let within = tcmp(IntCmpOp::Le, tvar("y"), weight);
    let f = spec("f", ("y", Ty::Int), vec![within], at_most(tvar("y"), 2));
    let (data, none) = (Data::new(), VerifiedContracts::new());
    let prove =
        |program: &FakeProgram| prove_contract(&f, &tint(0), &data, program, &none, &lang());

    let written = of(int_lit(2));
    let cert = prove(&written).expect("a method that computes nothing");
    let check = |program: &FakeProgram| {
        check_contract_cert(&f, &tint(0), &cert, &data, program, &none, &lang())
    };
    check(&written).expect("the kernel accepts it");

    // the same value, of arithmetic that the program does in `Int`
    let sum = BinOp::Arith(Arith::Add, Num::Int);
    let computed = of(bin(sum, int_lit(1), int_lit(1)));
    let refused = |result: Result<(), ContractFailure>| {
        let failure = result.expect_err("the program may wrap there");
        assert_eq!(failure.diagnostic("f").code, codes::T082, "{failure:?}");
    };
    refused(prove(&computed).map(|_| ()));
    refused(check(&computed));
}
