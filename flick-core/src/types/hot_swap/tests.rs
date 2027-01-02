use super::*;
use crate::types::ArrowStage;
use crate::types::{Atom, Binder, Effects, Elem, Elided, Kind, Row, builtins};

fn int_ty() -> Type {
    Type::con("Prelude", "Int")
}

fn bool_ty() -> Type {
    Type::con("Prelude", "Bool")
}

fn unit_ty() -> Type {
    Type::con("Prelude", "Unit")
}

fn pure_fun(param: Type, result: Type) -> Type {
    Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(param),
        effects: None,
        stage: ArrowStage::Pure,
        result: Box::new(result),
    }
}

fn rt_fun(param: Type, services: Type, errors: Type, result: Type) -> Type {
    Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(param),
        effects: Some(Box::new(Effects::new(services, errors))),
        stage: ArrowStage::Pure,
        result: Box::new(result),
    }
}

fn owner_ty(region: &str) -> Type {
    Type::app(Type::con("Fiber", "Owner"), Type::Var(region.to_owned()))
}

fn named_row(module: &str, name: &str) -> Type {
    Type::Row(Row {
        entries: vec![(
            Elem::Named(format!("{module}.{name}")),
            Type::con(module, name),
        )],
        tail: None,
        ..Row::default()
    })
}

fn two_row(a: (&str, &str), b: (&str, &str)) -> Type {
    let mut entries = vec![
        (Elem::Named(format!("{}.{}", a.0, a.1)), Type::con(a.0, a.1)),
        (Elem::Named(format!("{}.{}", b.0, b.1)), Type::con(b.0, b.1)),
    ];
    Row::sort_entries(&mut entries);
    Type::Row(Row {
        entries,
        tail: None,
        ..Row::default()
    })
}

fn unit_thunk(captures: Option<Type>) -> Type {
    let arrow = rt_fun(unit_ty(), Type::empty_row(), Type::empty_row(), unit_ty());
    match captures {
        Some(caps) => Type::Captured {
            ty: Box::new(arrow),
            captures: Box::new(caps),
            value: false,
            elided: Elided::default(),
        },
        None => arrow,
    }
}

fn region_cap(region: &str) -> Type {
    super::super::regions::admit_owner(Type::Row(Row {
        entries: vec![(
            Elem::Capture(Atom::Var(region.to_owned())),
            Type::Var(region.to_owned()),
        )],
        tail: None,
        ..Row::default()
    }))
}

fn cap_var_row(var: &str) -> Type {
    super::super::regions::admit_owner(Type::Row(Row {
        entries: Vec::new(),
        tail: Some(Box::new(Type::Var(var.to_owned()))),
        ..Row::default()
    }))
}

#[test]
fn generalizes_monomorphic_and_rejects_narrowing_polymorphic() {
    let built = builtins();
    let mono_int = pure_fun(int_ty(), int_ty());
    let poly_id = Type::Forall {
        vars: vec![Binder::new("a".to_owned(), Kind::Type)],
        constraints: Vec::new(),
        body: Box::new(pure_fun(
            Type::Var("a".to_owned()),
            Type::Var("a".to_owned()),
        )),
    };

    assert!(
        check_scheme_subsumes(&poly_id, &mono_int, &[], built).is_ok(),
        "generalizing Int -> Int to forall a. a -> a must succeed"
    );
    assert!(
        check_scheme_subsumes(&mono_int, &poly_id, &[], built).is_err(),
        "narrowing forall a. a -> a to Int -> Int must fail"
    );
}

#[test]
fn accepts_effect_narrowing_and_rejects_effect_widening() {
    let built = builtins();
    let log = named_row("Demo", "Log");
    let log_counter = two_row(("Demo", "Log"), ("Demo", "Counter"));
    let oops = named_row("Demo", "Oops");
    let oops_bad = two_row(("Demo", "Oops"), ("Demo", "Bad"));

    let pure_fn = pure_fun(int_ty(), int_ty());
    let rt_empty = rt_fun(int_ty(), Type::empty_row(), Type::empty_row(), int_ty());
    let rt_log = rt_fun(int_ty(), log, Type::empty_row(), int_ty());
    let rt_log_counter = rt_fun(int_ty(), log_counter, Type::empty_row(), int_ty());
    let rt_oops = rt_fun(int_ty(), Type::empty_row(), oops, int_ty());
    let rt_oops_bad = rt_fun(int_ty(), Type::empty_row(), oops_bad, int_ty());
    let poly_row = Type::Forall {
        vars: vec![Binder::new("r".to_owned(), Kind::ServiceRow)],
        constraints: Vec::new(),
        body: Box::new(rt_fun(
            int_ty(),
            Type::Var("r".to_owned()),
            Type::empty_row(),
            int_ty(),
        )),
    };

    let rt_alloc = rt_fun(
        int_ty(),
        super::super::effects::sealed::SealedEffect::Alloc.row(),
        Type::empty_row(),
        int_ty(),
    );
    // Narrowing, empty-row equivalence (`->{} == ->`), and generalization accepted:
    assert!(check_scheme_subsumes(&pure_fn, &rt_empty, &[], built).is_ok());
    assert!(check_scheme_subsumes(&rt_empty, &pure_fn, &[], built).is_ok());
    assert!(check_scheme_subsumes(&pure_fn, &rt_log, &[], built).is_ok());
    assert!(check_scheme_subsumes(&rt_log, &rt_log_counter, &[], built).is_ok());
    assert!(check_scheme_subsumes(&rt_oops, &rt_oops_bad, &[], built).is_ok());
    assert!(check_scheme_subsumes(&poly_row, &rt_log, &[], built).is_ok());

    // Widening rejected:
    assert!(check_scheme_subsumes(&rt_alloc, &pure_fn, &[], built).is_err());
    assert!(check_scheme_subsumes(&rt_log, &pure_fn, &[], built).is_err());
    assert!(check_scheme_subsumes(&rt_log_counter, &rt_log, &[], built).is_err());
    assert!(check_scheme_subsumes(&rt_oops_bad, &rt_oops, &[], built).is_err());
    assert!(check_scheme_subsumes(&rt_log, &poly_row, &[], built).is_err());
}

#[test]
fn enforces_contravariant_and_covariant_capture_region_qualifiers() {
    let built = builtins();

    let param_s = Type::Forall {
        vars: vec![Binder::new("s".to_owned(), Kind::Region)],
        constraints: Vec::new(),
        body: Box::new(rt_fun(
            unit_thunk(Some(region_cap("s"))),
            Type::empty_row(),
            Type::empty_row(),
            unit_ty(),
        )),
    };
    let param_empty = rt_fun(
        unit_thunk(None),
        Type::empty_row(),
        Type::empty_row(),
        unit_ty(),
    );
    let param_poly_c = Type::Forall {
        vars: vec![Binder::new("c".to_owned(), Kind::CaptureRow)],
        constraints: Vec::new(),
        body: Box::new(rt_fun(
            unit_thunk(Some(cap_var_row("c"))),
            Type::empty_row(),
            Type::empty_row(),
            unit_ty(),
        )),
    };

    // Contravariant param capture narrowing `^{s} -> ^∅` rejected:
    assert!(check_scheme_subsumes(&param_empty, &param_s, &[], built).is_err());
    // Contravariant param capture widening `^∅ -> ^c` and `^{s} -> ^c` accepted:
    assert!(check_scheme_subsumes(&param_poly_c, &param_empty, &[], built).is_ok());
    assert!(check_scheme_subsumes(&param_poly_c, &param_s, &[], built).is_ok());

    let thunk_rec = |caps: Option<Type>| {
        Type::Record(Row {
            entries: vec![(Elem::Named("run".to_owned()), unit_thunk(caps))],
            tail: None,
            ..Row::default()
        })
    };
    let ret_empty = Type::Forall {
        vars: vec![Binder::new("s".to_owned(), Kind::Region)],
        constraints: Vec::new(),
        body: Box::new(pure_fun(owner_ty("s"), thunk_rec(None))),
    };
    let ret_s = Type::Forall {
        vars: vec![Binder::new("s".to_owned(), Kind::Region)],
        constraints: Vec::new(),
        body: Box::new(pure_fun(owner_ty("s"), thunk_rec(Some(region_cap("s"))))),
    };

    // Covariant callable capture widening `^∅ -> ^{s}` rejected:
    assert!(check_scheme_subsumes(&ret_s, &ret_empty, &[], built).is_err());
    // Covariant callable capture shrinking `^{s} -> ^∅` accepted:
    assert!(check_scheme_subsumes(&ret_empty, &ret_s, &[], built).is_ok());
}

#[test]
fn checks_pure_migration_function_scheme() {
    let built = builtins();
    let pair_ty = Type::Tuple(vec![int_ty(), bool_ty()]);
    let valid = pure_fun(int_ty(), pair_ty.clone());
    let effectful = rt_fun(
        int_ty(),
        named_row("Demo", "Log"),
        Type::empty_row(),
        pair_ty.clone(),
    );
    let wrong_ret = pure_fun(int_ty(), bool_ty());

    assert!(check_migration_scheme(&valid, &int_ty(), &pair_ty, &[], built).is_ok());
    assert!(check_migration_scheme(&effectful, &int_ty(), &pair_ty, &[], built).is_err());
    assert!(check_migration_scheme(&wrong_ret, &int_ty(), &pair_ty, &[], built).is_err());

    // Polymorphic pure identity `forall a. a -> a` is a valid pure migration for `Int -> Int`.
    let poly_id = Type::Forall {
        vars: vec![Binder::new("a".to_owned(), Kind::Type)],
        constraints: Vec::new(),
        body: Box::new(pure_fun(
            Type::Var("a".to_owned()),
            Type::Var("a".to_owned()),
        )),
    };
    assert!(check_migration_scheme(&poly_id, &int_ty(), &int_ty(), &[], built).is_ok());

    // Under unified effects, `Int ->{} Int` is equivalent to pure `Int -> Int`,
    // whereas `Int ->{Alloc} Int` is rejected for pure migrations.
    let rt_empty = rt_fun(int_ty(), Type::empty_row(), Type::empty_row(), int_ty());
    assert!(check_migration_scheme(&rt_empty, &int_ty(), &int_ty(), &[], built).is_ok());
    let rt_alloc = rt_fun(
        int_ty(),
        super::super::effects::sealed::SealedEffect::Alloc.row(),
        Type::empty_row(),
        int_ty(),
    );
    assert!(check_migration_scheme(&rt_alloc, &int_ty(), &int_ty(), &[], built).is_err());
}

#[test]
fn enforces_class_constraint_subsumption() {
    let built = builtins();
    let unconstrained = Type::Forall {
        vars: vec![Binder::new("a".to_owned(), Kind::Type)],
        constraints: Vec::new(),
        body: Box::new(pure_fun(
            Type::Var("a".to_owned()),
            Type::Var("a".to_owned()),
        )),
    };
    let eq_constrained = Type::Forall {
        vars: vec![Binder::new("a".to_owned(), Kind::Type)],
        constraints: vec![Type::app(
            Type::con("Prelude", "Eq"),
            Type::Var("a".to_owned()),
        )],
        body: Box::new(pure_fun(
            Type::Var("a".to_owned()),
            Type::Var("a".to_owned()),
        )),
    };

    // Dropping a class constraint generalizes the scheme (accepted):
    assert!(check_scheme_subsumes(&unconstrained, &eq_constrained, &[], built).is_ok());
    // Adding a class constraint narrows the scheme (rejected):
    assert!(check_scheme_subsumes(&eq_constrained, &unconstrained, &[], built).is_err());

    // Code that was compiled for one of them cannot call the other:
    let mono = pure_fun(int_ty(), int_ty());
    for (new, old, why) in [
        (
            &unconstrained,
            &eq_constrained,
            "passes `Eq a`, and the new definition takes no evidence",
        ),
        (
            &eq_constrained,
            &mono,
            "passes no evidence, and the new definition takes `Eq Int`",
        ),
    ] {
        assert!(check_scheme_subsumes(new, old, &[], built).is_ok());
        let refused = check_replacement(new, old, &[], built).expect_err("other evidence");
        assert!(refused.reason.contains(why), "{}", refused.reason);
    }
    for same in [&eq_constrained, &unconstrained, &mono] {
        assert!(check_replacement(same, same, &[], built).is_ok());
    }
    assert!(check_replacement(&unconstrained, &mono, &[], built).is_ok());
}
