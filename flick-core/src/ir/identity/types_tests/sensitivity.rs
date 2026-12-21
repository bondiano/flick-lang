//! Sensitivity tests proving distinct `TypeHash` / `InterfaceHash` for every semantic difference.

use flick_ir::{EnumLit, JsClass, OpClass};

use crate::types::lang::Lang;
use crate::types::{
    Abi, ArrowStage, Atom, Binder, Effects, Elem, Elided, Form, Fundep, Kind, ModuleRequirement,
    ModuleSignature, Operation, Ownership, ParamName, Row, Type, TypeDef, Variance,
};

use super::super::{canonical_module_signature, canonical_type_def};
use super::{
    assert_distinct_type, assert_iface_round_trip, binder, bool_ty, int_ty, str_ty, unit_ty,
};

#[test]
fn distinguishes_open_row_tails_and_without_exclusions() {
    let closed = Type::Record(Row::closed(vec![(Elem::named("id"), int_ty())]));
    let open_r = Type::Forall {
        vars: vec![
            binder("r", Kind::Row(Box::new(Kind::Type))),
            binder("s", Kind::Row(Box::new(Kind::Type))),
        ],
        constraints: vec![],
        body: Box::new(Type::Record(Row {
            entries: vec![(Elem::named("id"), int_ty())],
            tail: Some(Box::new(Type::Var("r".into()))),
            ..Row::default()
        })),
    };
    let open_s = Type::Forall {
        vars: vec![
            binder("r", Kind::Row(Box::new(Kind::Type))),
            binder("s", Kind::Row(Box::new(Kind::Type))),
        ],
        constraints: vec![],
        body: Box::new(Type::Record(Row {
            entries: vec![(Elem::named("id"), int_ty())],
            tail: Some(Box::new(Type::Var("s".into()))),
            ..Row::default()
        })),
    };
    let closed_under_binders = Type::Forall {
        vars: vec![
            binder("r", Kind::Row(Box::new(Kind::Type))),
            binder("s", Kind::Row(Box::new(Kind::Type))),
        ],
        constraints: vec![],
        body: Box::new(closed),
    };
    let open_without = Type::Forall {
        vars: vec![
            binder("r", Kind::Row(Box::new(Kind::Type))),
            binder("s", Kind::Row(Box::new(Kind::Type))),
        ],
        constraints: vec![],
        body: Box::new(Type::Record(Row {
            entries: vec![(Elem::named("id"), int_ty())],
            tail: Some(Box::new(Type::Without {
                row: Box::new(Type::Var("r".into())),
                gone: vec![Elem::named("secret")],
            })),
            ..Row::default()
        })),
    };
    assert_distinct_type(&open_r, &open_s);
    assert_distinct_type(&open_r, &closed_under_binders);
    assert_distinct_type(&open_r, &open_without);
}

#[test]
fn distinguishes_captures_regions_bounds_and_ownership() {
    let make_cap = |reg: &str, value: bool| Type::Forall {
        vars: vec![binder("r1", Kind::Region), binder("r2", Kind::Region)],
        constraints: vec![],
        body: Box::new(Type::Captured {
            ty: Box::new(Type::pure_fun(int_ty(), int_ty())),
            captures: Box::new(Type::Row(Row::closed(vec![(
                Elem::Capture(Atom::Var(reg.into())),
                Type::Var(reg.into()),
            )]))),
            value,
            elided: Elided(false),
        }),
    };
    let cap_r1 = make_cap("r1", false);
    let cap_r2 = make_cap("r2", false);
    let cap_r1_value = make_cap("r1", true);
    let bounded_r1 = Type::Forall {
        vars: vec![binder("r1", Kind::Region), binder("r2", Kind::Region)],
        constraints: vec![],
        body: Box::new(Type::Bounded {
            ty: Box::new(Type::pure_fun(int_ty(), int_ty())),
            captures: Box::new(Type::Row(Row::closed(vec![(
                Elem::Capture(Atom::Var("r1".into())),
                Type::Var("r1".into()),
            )]))),
        }),
    };
    let bare = Type::Forall {
        vars: vec![binder("r1", Kind::Region), binder("r2", Kind::Region)],
        constraints: vec![],
        body: Box::new(Type::pure_fun(int_ty(), int_ty())),
    };
    assert_distinct_type(&cap_r1, &cap_r2);
    assert_distinct_type(&cap_r1, &cap_r1_value);
    assert_distinct_type(&cap_r1, &bounded_r1);
    assert_distinct_type(&cap_r1, &bare);

    let make_own = |ownership: Ownership| Type::Forall {
        vars: vec![Binder::with_ownership("a".into(), Kind::Type, ownership)],
        constraints: vec![],
        body: Box::new(Type::pure_fun(Type::Var("a".into()), Type::Var("a".into()))),
    };
    let unrestricted = make_own(Ownership::Unrestricted);
    let affine = make_own(Ownership::Affine);
    let linear = make_own(Ownership::Linear);
    assert_distinct_type(&unrestricted, &affine);
    assert_distinct_type(&unrestricted, &linear);
    assert_distinct_type(&affine, &linear);
}

#[test]
fn distinguishes_effects_services_errors_sync_direct_and_provides() {
    let base_eff = Effects {
        services: Type::Row(Row::closed(vec![(
            Elem::named("App.Db"),
            Type::con("App", "Db"),
        )])),
        errors: Type::Row(Row::closed(vec![(
            Elem::named("App.Miss"),
            Type::con("App", "Miss"),
        )])),
        sync: false,
        direct: false,
        provides: None,
        widened_from_pure: None,
        written: Effects::new(Type::empty_row(), Type::empty_row()).written,
    };
    let wrap = |eff: Effects| Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(int_ty()),
        effects: Some(Box::new(eff)),
        stage: ArrowStage::Pure,
        result: Box::new(int_ty()),
    };

    let base = wrap(base_eff.clone());
    let pure = Type::pure_fun(int_ty(), int_ty());
    let diff_service = wrap(Effects {
        services: Type::Row(Row::closed(vec![(
            Elem::named("App.Cache"),
            Type::con("App", "Cache"),
        )])),
        ..base_eff.clone()
    });
    let diff_error = wrap(Effects {
        errors: Type::Row(Row::closed(vec![(
            Elem::named("App.Gone"),
            Type::con("App", "Gone"),
        )])),
        ..base_eff.clone()
    });
    let sync = wrap(Effects {
        sync: true,
        ..base_eff.clone()
    });
    let direct = wrap(Effects {
        direct: true,
        ..base_eff.clone()
    });
    let provides_a = wrap(Effects {
        provides: Some(Type::Row(Row::closed(vec![(
            Elem::named("App.Clock"),
            Type::con("App", "Clock"),
        )]))),
        ..base_eff.clone()
    });
    let provides_b = wrap(Effects {
        provides: Some(Type::Row(Row::closed(vec![(
            Elem::named("App.Logger"),
            Type::con("App", "Logger"),
        )]))),
        ..base_eff
    });

    // `Effects::eq` intentionally ignores `direct` and `provides`, yet canonical
    // hashing MUST distinguish both because calling convention and Layer.run observe them.
    assert_eq!(base, direct);
    assert_eq!(base, provides_a);
    assert_eq!(provides_a, provides_b);

    assert_distinct_type(&base, &pure);
    assert_distinct_type(&base, &diff_service);
    assert_distinct_type(&base, &diff_error);
    assert_distinct_type(&base, &sync);
    assert_distinct_type(&base, &direct);
    assert_distinct_type(&sync, &direct);
    assert_distinct_type(&base, &provides_a);
    assert_distinct_type(&provides_a, &provides_b);
}

#[test]
fn distinguishes_higher_rank_scopes_and_argument_order() {
    let rank2 = Type::pure_fun(
        Type::Forall {
            vars: vec![binder("a", Kind::Type)],
            constraints: vec![],
            body: Box::new(Type::pure_fun(Type::Var("a".into()), Type::Var("a".into()))),
        },
        int_ty(),
    );
    let rank1 = Type::Forall {
        vars: vec![binder("a", Kind::Type)],
        constraints: vec![],
        body: Box::new(Type::pure_fun(
            Type::pure_fun(Type::Var("a".into()), Type::Var("a".into())),
            int_ty(),
        )),
    };
    assert_distinct_type(&rank2, &rank1);

    let nested = Type::Forall {
        vars: vec![binder("a", Kind::Type)],
        constraints: vec![],
        body: Box::new(Type::Forall {
            vars: vec![binder("b", Kind::Type)],
            constraints: vec![],
            body: Box::new(Type::pure_fun(Type::Var("a".into()), Type::Var("b".into()))),
        }),
    };
    let flat = Type::Forall {
        vars: vec![binder("a", Kind::Type), binder("b", Kind::Type)],
        constraints: vec![],
        body: Box::new(Type::pure_fun(Type::Var("a".into()), Type::Var("b".into()))),
    };
    assert_distinct_type(&nested, &flat);

    let int_then_str = Type::pure_fun(int_ty(), Type::pure_fun(str_ty(), bool_ty()));
    let str_then_int = Type::pure_fun(str_ty(), Type::pure_fun(int_ty(), bool_ty()));
    assert_distinct_type(&int_then_str, &str_then_int);

    let app_a = Type::apps(Type::con("App", "Either"), [int_ty(), str_ty()]);
    let app_b = Type::apps(Type::con("App", "Either"), [str_ty(), int_ty()]);
    assert_distinct_type(&app_a, &app_b);

    assert_distinct_type(
        &Type::Tuple(vec![int_ty(), str_ty()]),
        &Type::Tuple(vec![str_ty(), int_ty()]),
    );
}

#[test]
fn distinguishes_stages_constraint_order_and_gadt_type_eq() {
    let eff = Effects::new(
        Type::Row(Row::closed(vec![(
            Elem::named("App.Db"),
            Type::con("App", "Db"),
        )])),
        Type::empty_row(),
    );
    let pure_then_rt = Type::pure_fun(
        int_ty(),
        Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(int_ty()),
            effects: Some(Box::new(eff.clone())),
            stage: ArrowStage::Pure,
            result: Box::new(int_ty()),
        },
    );
    let rt_then_pure = Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(int_ty()),
        effects: Some(Box::new(eff)),
        stage: ArrowStage::Pure,
        result: Box::new(Type::pure_fun(int_ty(), int_ty())),
    };
    assert_distinct_type(&pure_then_rt, &rt_then_pure);

    let show_a = Type::app(Type::con("Prelude", "Show"), Type::Var("a".into()));
    let eq_a = Type::app(Type::con("Prelude", "Eq"), Type::Var("a".into()));
    let c_order_1 = Type::Forall {
        vars: vec![binder("a", Kind::Type)],
        constraints: vec![show_a.clone(), eq_a.clone()],
        body: Box::new(Type::pure_fun(Type::Var("a".into()), str_ty())),
    };
    let c_order_2 = Type::Forall {
        vars: vec![binder("a", Kind::Type)],
        constraints: vec![eq_a, show_a],
        body: Box::new(Type::pure_fun(Type::Var("a".into()), str_ty())),
    };
    assert_distinct_type(&c_order_1, &c_order_2);

    let gadt_eq_1 = Type::Forall {
        vars: vec![binder("a", Kind::Type)],
        constraints: vec![Type::apps(
            Type::lang(Lang::TypeEq),
            [Type::Var("a".into()), int_ty()],
        )],
        body: Box::new(Type::pure_fun(
            int_ty(),
            Type::app(Type::con("App", "Expr"), Type::Var("a".into())),
        )),
    };
    let gadt_eq_2 = Type::Forall {
        vars: vec![binder("a", Kind::Type)],
        constraints: vec![Type::apps(
            Type::lang(Lang::TypeEq),
            [int_ty(), Type::Var("a".into())],
        )],
        body: Box::new(Type::pure_fun(
            int_ty(),
            Type::app(Type::con("App", "Expr"), Type::Var("a".into())),
        )),
    };
    let gadt_no_eq = Type::Forall {
        vars: vec![binder("a", Kind::Type)],
        constraints: vec![],
        body: Box::new(Type::pure_fun(
            int_ty(),
            Type::app(Type::con("App", "Expr"), Type::Var("a".into())),
        )),
    };
    assert_distinct_type(&gadt_eq_1, &gadt_eq_2);
    assert_distinct_type(&gadt_eq_1, &gadt_no_eq);
}

#[test]
fn distinguishes_typedef_stores_ownership_variance_native_and_waits() {
    let nominal_base = TypeDef {
        kind: Kind::arrow(Kind::Type, Kind::Type),
        form: Form::Nominal {
            literals: vec![EnumLit::Int(1)],
            hidden: false,
        },
        variance: vec![Variance::Covariant],
        native: None,
        stores: false,
        waits: vec![],
        ownership: Ownership::Unrestricted,
        capabilities: Vec::new(),
    };
    let variants = [
        TypeDef {
            form: Form::Nominal {
                literals: vec![EnumLit::Int(1)],
                hidden: true,
            },
            ..nominal_base.clone()
        },
        TypeDef {
            variance: vec![Variance::Invariant],
            ..nominal_base.clone()
        },
        TypeDef {
            native: Some("js".into()),
            ..nominal_base.clone()
        },
        TypeDef {
            native: Some("js".into()),
            stores: true,
            ..nominal_base.clone()
        },
        TypeDef {
            stores: true,
            ..nominal_base.clone()
        },
        TypeDef {
            ownership: Ownership::Linear,
            ..nominal_base.clone()
        },
        TypeDef {
            ownership: Ownership::Affine,
            ..nominal_base.clone()
        },
        TypeDef {
            waits: vec![Type::Var("$0".into())],
            ..nominal_base.clone()
        },
    ];
    let base_hash = canonical_type_def(&nominal_base).expect("base").hash();
    for variant in &variants {
        let h = canonical_type_def(variant).expect("variant");
        assert_iface_round_trip(&h);
        assert_ne!(base_hash, h.hash());
    }
}

#[test]
fn distinguishes_class_fundeps_and_param_ownership() {
    let make_class = |fundeps: Vec<Fundep>, own: Vec<Ownership>| {
        TypeDef::of(
            Kind::arrow(Kind::Type, Kind::arrow(Kind::Type, Kind::Constraint)),
            Form::Class {
                params: vec!["a".into(), "b".into()],
                param_ownership: own,
                supers: vec![],
                fundeps,
                methods: vec!["conv".into()],
                defaults: vec![],
                default_sigs: vec![],
                derive: false,
            },
        )
    };
    let fd_ab = canonical_type_def(&make_class(
        vec![Fundep {
            from: vec![0],
            to: vec![1],
        }],
        vec![],
    ))
    .expect("fd a->b");
    let fd_ba = canonical_type_def(&make_class(
        vec![Fundep {
            from: vec![1],
            to: vec![0],
        }],
        vec![],
    ))
    .expect("fd b->a");
    let fd_linear = canonical_type_def(&make_class(
        vec![Fundep {
            from: vec![0],
            to: vec![1],
        }],
        vec![Ownership::Linear, Ownership::Unrestricted],
    ))
    .expect("fd linear");
    assert_ne!(fd_ab.hash(), fd_ba.hash());
    assert_ne!(fd_ab.hash(), fd_linear.hash());
}

#[test]
fn distinguishes_service_op_class_adt_abi_and_module_group_size() {
    let svc_tail = TypeDef::of(
        Kind::Service,
        Form::Service {
            params: vec![],
            operations: vec![Operation {
                name: "op".into(),
                ty: Type::pure_fun(unit_ty(), int_ty()),
                class: OpClass::Tail,
            }],
            effect: false,
        },
    );
    let svc_abort = TypeDef::of(
        Kind::Service,
        Form::Service {
            params: vec![],
            operations: vec![Operation {
                name: "op".into(),
                ty: Type::pure_fun(unit_ty(), int_ty()),
                class: OpClass::Abort,
            }],
            effect: false,
        },
    );
    let svc_eff = TypeDef::of(
        Kind::Service,
        Form::Service {
            params: vec![],
            operations: vec![Operation {
                name: "op".into(),
                ty: Type::pure_fun(unit_ty(), int_ty()),
                class: OpClass::Tail,
            }],
            effect: true,
        },
    );
    assert_ne!(
        canonical_type_def(&svc_tail).expect("tail").hash(),
        canonical_type_def(&svc_abort).expect("abort").hash()
    );
    assert_ne!(
        canonical_type_def(&svc_tail).expect("tail").hash(),
        canonical_type_def(&svc_eff).expect("eff").hash()
    );

    let adt_tagged = TypeDef::of(
        Kind::Type,
        Form::Adt {
            constructors: vec!["A".into()],
            abi: Abi::Tagged,
        },
    );
    let adt_untagged = TypeDef::of(
        Kind::Type,
        Form::Adt {
            constructors: vec!["A".into()],
            abi: Abi::Untagged(vec![JsClass::Number]),
        },
    );
    assert_ne!(
        canonical_type_def(&adt_tagged).expect("tagged").hash(),
        canonical_type_def(&adt_untagged).expect("untagged").hash()
    );

    let make_grouped = |group_size: usize| ModuleSignature::Parameterized {
        group_size,
        binder: "P".into(),
        parameter: Box::new(ModuleSignature::Structure {
            requirements: vec![ModuleRequirement::Value {
                name: "x".into(),
                ty: int_ty(),
            }],
        }),
        result: Box::new(ModuleSignature::Structure {
            requirements: vec![],
        }),
    };
    assert_ne!(
        canonical_module_signature(&make_grouped(1))
            .expect("g1")
            .hash(),
        canonical_module_signature(&make_grouped(2))
            .expect("g2")
            .hash()
    );
}

#[test]
fn distinguishes_optional_record_fields_from_required_option() {
    let opt_str = Type::app(Type::lang(Lang::Option), str_ty());
    let required = Type::Record(Row::closed(vec![
        (Elem::named("a"), int_ty()),
        (Elem::named("b"), opt_str.clone()),
    ]));
    let optional = Type::Record(Row {
        entries: vec![(Elem::named("a"), int_ty()), (Elem::named("b"), opt_str)],
        tail: None,
        optional: Row::box_optional(vec![Elem::named("b")]),
        ..Row::default()
    });
    assert_distinct_type(&required, &optional);
}
