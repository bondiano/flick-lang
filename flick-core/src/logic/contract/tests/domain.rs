//! Whether a contract allows an input: each answer has its evidence.

use std::rc::Rc;

use crate::logic::contract::domain::meets;
use crate::logic::contract::{
    Arm, Budgets, Context, ContractFailure, ContractSpec, Domain, INT_MAX, INT_MIN, IntCmpOp, Pat,
    Term, TermKind, Value, VerifiedContracts, domain,
};
use crate::logic::{Ctor, Data, DataDecl, Ty};

use super::{FakeProgram, lang, span_at, t, tadd, tand, tbool, tcmp, tint, tnot, tor, tvar};

/// What is found of a contract with these parameters and clauses, after a
/// check that an input it names meets them.
fn found(
    params: &[(&str, Ty)],
    requires: Vec<Term>,
    data: &Data,
    budgets: Budgets,
) -> Result<Domain, ContractFailure> {
    let spec = ContractSpec {
        module: "App".into(),
        name: "f".into(),
        decl_span: span_at(0, 9),
        contract_span: span_at(0, 9),
        params: (params.iter())
            .map(|(name, ty)| ((*name).into(), ty.clone()))
            .collect(),
        result_ty: Ty::Int,
        requires: requires.into_iter().map(|r| (r, span_at(1, 2))).collect(),
        ensures: Vec::new(),
    };
    let (program, verified, lang) = (FakeProgram::default(), VerifiedContracts::new(), lang());
    let context = Context {
        data,
        program: &program,
        verified: &verified,
        lang: &lang,
        budgets,
    };
    let found = domain(&spec, context)?;
    if let Domain::Inhabited(input) = &found {
        assert!(meets(&spec, input, context));
        // the check reads the input, not the search
        if let [Value::Int(n)] = input[..] {
            let other = if n == INT_MAX { INT_MIN } else { n + 1 };
            let others = meets(&spec, &[Value::Int(other)], context);
            assert!(!others || spec.requires.is_empty(), "{other} meets it too");
        }
    }
    Ok(found)
}

fn of_ints(names: &[&str], requires: Vec<Term>) -> Domain {
    let params: Vec<(&str, Ty)> = names.iter().map(|name| (*name, Ty::Int)).collect();
    found(&params, requires, &Data::new(), Budgets::default()).expect("in the domain")
}

fn compare(op: IntCmpOp, left: &str, right: i128) -> Term {
    tcmp(op, tvar(left), tint(right))
}

#[test]
fn an_input_is_found_at_each_bound_and_in_the_branch_that_has_one() {
    use IntCmpOp::{Eq, Ge, Gt, Le, Lt};
    let only = |n| Domain::Inhabited(vec![Value::Int(n)]);
    assert!(matches!(of_ints(&["x"], vec![]), Domain::Inhabited(input) if input.len() == 1));
    assert_eq!(
        of_ints(&["x"], vec![compare(Ge, "x", INT_MAX)]),
        only(INT_MAX)
    );
    assert_eq!(
        of_ints(&["x"], vec![compare(Le, "x", INT_MIN)]),
        only(INT_MIN)
    );
    let neither = tand(compare(Lt, "x", 0), compare(Gt, "x", 0));
    assert_eq!(
        of_ints(&["x"], vec![tor(neither, compare(Eq, "x", 5))]),
        only(5)
    );
    // a parameter no clause names has a value too
    let input = of_ints(&["$unused1", "x$2"], vec![compare(Eq, "x$2", 7)]);
    assert!(matches!(input, Domain::Inhabited(input) if input[1] == Value::Int(7)));
}

#[test]
fn clauses_no_input_meets_leave_an_empty_domain() {
    use IntCmpOp::{Gt, Lt};
    let falsehood = || tbool(false);
    assert_eq!(of_ints(&["x"], vec![falsehood()]), Domain::Empty);
    assert_eq!(of_ints(&[], vec![falsehood()]), Domain::Empty);
    let apart = vec![compare(Lt, "x", 0), compare(Gt, "x", 0)];
    assert_eq!(of_ints(&["x"], apart), Domain::Empty);
    assert_eq!(
        of_ints(&["x"], vec![compare(Gt, "x", INT_MAX)]),
        Domain::Empty
    );

    let flag = || tvar("flag");
    let both = vec![flag(), tnot(flag())];
    let found = found(
        &[("flag", Ty::Bool)],
        both,
        &Data::new(),
        Budgets::default(),
    );
    assert_eq!(found, Ok(Domain::Empty));
}

#[test]
fn an_input_at_which_a_clause_leaves_the_range_is_allowed() {
    use IntCmpOp::{Ge, Gt};
    // a clause is over the integers
    let next = tcmp(Gt, tadd(tvar("x"), tint(1), span_at(1, 2)), tvar("x"));
    let clauses = vec![compare(Ge, "x", INT_MAX), next];
    let greatest = Domain::Inhabited(vec![Value::Int(INT_MAX)]);
    assert_eq!(of_ints(&["x"], clauses), greatest);
}

#[test]
fn a_budget_that_ran_out_and_a_refused_clause_say_nothing_of_the_domain() {
    let falsehood = || vec![compare(IntCmpOp::Gt, "x", INT_MAX)];
    let int = [("x", Ty::Int)];
    let none = Budgets {
        max_steps: 0,
        ..Budgets::default()
    };
    let exhausted = found(&int, falsehood(), &Data::new(), none);
    assert!(
        matches!(exhausted, Err(ContractFailure::Exhausted { .. })),
        "{exhausted:?}"
    );
    let text = [("x", Ty::Refused("`String` is outside the domain".into()))];
    let refused = found(&text, falsehood(), &Data::new(), Budgets::default());
    assert!(
        matches!(refused, Err(ContractFailure::Refused(_))),
        "{refused:?}"
    );
}

#[test]
fn an_input_is_built_of_the_constructors_of_its_types() {
    let option = ("Prelude".to_owned(), "Option".to_owned());
    let some = Ctor {
        module: "Prelude".into(),
        ty: "Option".into(),
        name: "Some".into(),
        arity: 1,
    };
    let mut data = Data::new();
    let constructors = vec![
        ("Some".into(), vec![Ty::Rigid("a".into())]),
        ("None".into(), vec![]),
    ];
    let declared = DataDecl {
        params: vec!["a".into()],
        constructors,
        recursive: false,
    };
    data.insert(option.clone(), declared);
    let option_of = |arg| Ty::Data {
        module: option.0.clone(),
        name: option.1.clone(),
        args: vec![arg],
    };
    let three = Arm {
        pat: Pat::Con(Rc::new(some.clone()), vec![Pat::Bind("n".into())]),
        body: compare(IntCmpOp::Eq, "n", 3),
    };
    let other = Arm {
        pat: Pat::Wild,
        body: tbool(false),
    };
    let clause = t(TermKind::Match(
        Rc::new(tvar("size")),
        vec![three, other].into(),
    ));
    let params = [
        ("size", option_of(Ty::Int)),
        ("rest", option_of(option_of(Ty::Rigid("b".into())))),
    ];
    let found = found(&params, vec![clause], &data, Budgets::default());
    let Ok(Domain::Inhabited(input)) = found else {
        panic!("{found:?}");
    };
    let shown: Vec<String> = input.iter().map(Value::to_string).collect();
    assert_eq!(shown, ["Some 3", "Some (Some ())"]);
    assert_eq!(input[0], Value::Con(some, vec![Value::Int(3)]));
}
