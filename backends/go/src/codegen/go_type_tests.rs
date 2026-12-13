//! Unit tests for `OptRepr::of` layout selection and substitution invariance.

use std::collections::BTreeMap;

use flick_backend_support::Known;
use flick_ir::{
    Constraint, ConstructorDecl, IrType, Lang, LangItem, Namespace, Rep, TypeDecl, TypeRef,
};

use super::adt::{AdtShape, AdtSlot};
use super::arith::Native;
use super::go_type::{GoType, OptPayload, OptRepr, TypeDeclInfo, TypeDecls};
use super::record::{RecordShape, RecordSlot};

fn own_decl(decl: &TypeDecl) -> TypeDeclInfo<'_> {
    TypeDeclInfo {
        decl,
        own: true,
        package: None,
    }
}

fn lang_type(role: Lang, name: &str) -> LangItem {
    LangItem {
        lang: role.name().into(),
        module: "Prelude".into(),
        namespace: Namespace::Type,
        name: name.into(),
        package: None,
    }
}

fn opt_of(payload: IrType) -> IrType {
    IrType::Named {
        module: "Prelude".into(),
        name: "Option".into(),
        args: vec![TypeRef::new(payload)],
    }
}

#[test]
fn unconstrained_forall_errors_and_service_impl_stay_erased() {
    let items = [
        lang_type(Lang::Option, "Option"),
        lang_type(Lang::Unknown, "Unknown"),
        lang_type(Lang::Int, "Int"),
        lang_type(Lang::Errors, "Errors"),
        lang_type(Lang::ServiceImpl, "ServiceImpl"),
    ];
    let lang = Known::of(&items);
    let decls = TypeDecls::new();

    for body in [
        named_ir("Prelude", "Unknown", vec![]),
        named_ir("Prelude", "Int", vec![]),
    ] {
        let unconstrained = IrType::Forall {
            vars: vec!["a".into()],
            constraints: vec![],
            body: TypeRef::new(body),
        };
        assert_eq!(
            OptRepr::of(&lang, &decls, Some(&opt_of(unconstrained))),
            None
        );
    }

    let constrained = IrType::Forall {
        vars: vec!["a".into()],
        constraints: vec![Constraint {
            module: "Prelude".into(),
            class: "Show".into(),
            args: vec![TypeRef::new(IrType::Var("a".into()))],
        }],
        body: TypeRef::new(IrType::Var("a".into())),
    };
    assert_eq!(
        OptRepr::of(&lang, &decls, Some(&opt_of(constrained))),
        Some(OptRepr::RefSentinel)
    );

    for erased in [
        named_ir("Prelude", "Errors", vec![]),
        named_ir("Prelude", "ServiceImpl", vec![]),
    ] {
        assert_eq!(OptRepr::of(&lang, &decls, Some(&opt_of(erased))), None);
    }
}

fn alias_decl(name: &str, params: &[&str], target: IrType) -> TypeDecl {
    TypeDecl {
        name: name.into(),
        params: params.iter().map(|&p| p.into()).collect(),
        error: false,
        alias: Some(TypeRef::new(target)),
        constructors: vec![],
        foreign_forms: vec![],
    }
}

#[test]
fn opaque_alias_unfolding_handles_higher_kinded_recursive_and_cyclic_aliases() {
    let items = [
        lang_type(Lang::Option, "Option"),
        lang_type(Lang::Int, "Int"),
        lang_type(Lang::Float, "Float"),
    ];
    let lang = Known::of(&items);
    let user_id = alias_decl("UserId", &[], named_ir("Prelude", "Int", vec![]));
    let maybe = alias_decl("Maybe", &[], named_ir("Prelude", "Option", vec![]));
    let pair = alias_decl(
        "Pair",
        &["a", "b"],
        IrType::Tuple(vec![
            TypeRef::new(IrType::Var("a".into())),
            TypeRef::new(IrType::Var("b".into())),
        ]),
    );
    let stream = alias_decl(
        "Stream",
        &[],
        opt_of(IrType::Tuple(vec![
            TypeRef::new(named_ir("Prelude", "Float", vec![])),
            TypeRef::new(named_ir("App", "Stream", vec![])),
        ])),
    );
    let bad_opt = alias_decl("BadOpt", &[], opt_of(named_ir("App", "BadOpt", vec![])));
    let mut decls = TypeDecls::new();
    for decl in [&user_id, &maybe, &pair, &stream, &bad_opt] {
        decls.insert(("App", decl.name.as_str()), own_decl(decl));
    }

    let uid = named_ir("App", "UserId", vec![]);
    assert_eq!(
        GoType::of(&lang, &decls, Some(&uid)),
        Some(GoType::Scalar(Native::Int))
    );
    assert_eq!(
        OptRepr::of(&lang, &decls, Some(&opt_of(uid.clone()))),
        Some(OptRepr::Flag(OptPayload::Int))
    );
    let maybe_int = named_ir("App", "Maybe", vec![uid]);
    assert_eq!(
        OptRepr::of(&lang, &decls, Some(&maybe_int)),
        Some(OptRepr::Flag(OptPayload::Int))
    );
    let stream_ty = named_ir("App", "Stream", vec![]);
    assert_eq!(
        OptRepr::of(&lang, &decls, Some(&stream_ty)),
        Some(OptRepr::RefSentinel)
    );
    assert_eq!(
        OptRepr::of(&lang, &decls, Some(&opt_of(stream_ty))),
        Some(OptRepr::Flag(OptPayload::Nested(Box::new(
            OptRepr::RefSentinel
        ))))
    );

    let partial_pair = named_ir("App", "Pair", vec![named_ir("Prelude", "Int", vec![])]);
    let cyclic = named_ir("App", "BadOpt", vec![]);
    assert_eq!(
        OptRepr::of(&lang, &decls, Some(&opt_of(partial_pair))),
        None
    );
    assert_eq!(OptRepr::of(&lang, &decls, Some(&opt_of(cyclic))), None);
}

#[test]
fn record_option_uses_flag_payload_and_field_stays_erased() {
    let items = [
        lang_type(Lang::Option, "Option"),
        lang_type(Lang::Int, "Int"),
        LangItem {
            lang: Lang::Field.name().into(),
            module: "Record".into(),
            namespace: Namespace::Type,
            name: "Field".into(),
            package: None,
        },
    ];
    let lang = Known::of(&items);
    let decls = TypeDecls::new();

    let int_ty = IrType::Named {
        module: "Prelude".into(),
        name: "Int".into(),
        args: vec![],
    };
    let rec_ty = IrType::Record {
        fields: vec![("x".into(), TypeRef::new(int_ty.clone()))],
        tail: None,
    };
    let open_rec = IrType::Record {
        fields: vec![("x".into(), TypeRef::new(int_ty.clone()))],
        tail: Some("r".into()),
    };
    let field_int = IrType::Named {
        module: "Record".into(),
        name: "Field".into(),
        args: vec![TypeRef::new(int_ty)],
    };
    let field_poly = IrType::Named {
        module: "Record".into(),
        name: "Field".into(),
        args: vec![TypeRef::new(IrType::Var("a".into()))],
    };

    let rec_shape = RecordShape::of(&lang, &decls, Some(&rec_ty)).expect("closed record");
    assert_eq!(
        OptRepr::of(&lang, &decls, Some(&opt_of(rec_ty))),
        Some(OptRepr::Flag(OptPayload::Record(Box::new(rec_shape))))
    );
    assert_eq!(OptRepr::of(&lang, &decls, Some(&opt_of(open_rec))), None);
    assert_eq!(OptRepr::of(&lang, &decls, Some(&opt_of(field_int))), None);
    assert_eq!(
        OptRepr::of(&lang, &decls, Some(&opt_of(field_poly.clone()))),
        None
    );
    assert_eq!(
        OptRepr::of(&lang, &decls, Some(&opt_of(opt_of(field_poly)))),
        None
    );
}

#[test]
fn record_shape_canonical_order_and_substitution_invariance() {
    let items = [
        lang_type(Lang::Int, "Int"),
        lang_type(Lang::Float, "Float"),
        lang_type(Lang::Bool, "Bool"),
        lang_type(Lang::String, "String"),
        lang_type(Lang::List, "List"),
    ];
    let lang = Known::of(&items);
    let user_id = alias_decl("UserId", &[], named_ir("Prelude", "Int", vec![]));
    let mut decls = TypeDecls::new();
    decls.insert(("App", "UserId"), own_decl(&user_id));

    let int_ty = TypeRef::new(named_ir("Prelude", "Int", vec![]));
    let float_ty = TypeRef::new(named_ir("Prelude", "Float", vec![]));
    let list_poly = named_ir("Prelude", "List", vec![IrType::Var("a".into())]);
    let fn_ty = IrType::Fun {
        param: int_ty.clone(),
        stage: flick_ir::Stage::Pure,
        result: int_ty.clone(),
    };
    let list_fn = TypeRef::new(named_ir("Prelude", "List", vec![fn_ty]));
    let list_int = TypeRef::new(named_ir(
        "Prelude",
        "List",
        vec![named_ir("Prelude", "Int", vec![])],
    ));

    let empty = IrType::Record {
        fields: vec![],
        tail: None,
    };
    let empty_shape = RecordShape::of(&lang, &decls, Some(&empty)).expect("empty closed record");
    assert_eq!(empty_shape.go_type(), "R_empty");
    assert!(empty_shape.is_go_comparable());

    let canonical = IrType::Record {
        fields: vec![
            ("b".into(), int_ty.clone()),
            ("10".into(), float_ty),
            ("2".into(), list_fn),
            ("xs".into(), list_int),
            ("a".into(), int_ty.clone()),
        ],
        tail: None,
    };
    let shape = RecordShape::of(&lang, &decls, Some(&canonical)).expect("closed record shape");
    assert_eq!(
        shape.fields,
        vec![
            ("2".into(), RecordSlot::Value),
            ("10".into(), RecordSlot::Scalar(Native::Float)),
            ("a".into(), RecordSlot::Scalar(Native::Int)),
            ("b".into(), RecordSlot::Scalar(Native::Int)),
            (
                "xs".into(),
                RecordSlot::List(Box::new(GoType::Scalar(Native::Int)))
            ),
        ]
    );
    assert!(!shape.is_go_comparable());

    let open = IrType::Record {
        fields: vec![("x".into(), int_ty.clone())],
        tail: Some("r".into()),
    };
    assert_eq!(RecordShape::of(&lang, &decls, Some(&open)), None);

    let alias_rec = IrType::Record {
        fields: vec![("x".into(), TypeRef::new(named_ir("App", "UserId", vec![])))],
        tail: None,
    };
    let underlying_rec = IrType::Record {
        fields: vec![("x".into(), int_ty.clone())],
        tail: None,
    };
    assert_eq!(
        RecordShape::of(&lang, &decls, Some(&alias_rec)),
        RecordShape::of(&lang, &decls, Some(&underlying_rec))
    );

    for field_ty in [
        IrType::Var("a".into()),
        list_poly,
        IrType::Forall {
            vars: vec!["a".into()],
            constraints: vec![],
            body: int_ty.clone(),
        },
    ] {
        let rec = IrType::Record {
            fields: vec![("x".into(), TypeRef::new(field_ty))],
            tail: None,
        };
        assert_eq!(RecordShape::of(&lang, &decls, Some(&rec)), None);
        assert_eq!(GoType::of(&lang, &decls, Some(&rec)), None);
    }

    let int_pair = IrType::Record {
        fields: vec![("x".into(), int_ty.clone()), ("y".into(), int_ty)],
        tail: None,
    };
    let pair_shape = RecordShape::of(&lang, &decls, Some(&int_pair)).expect("int pair shape");
    assert!(pair_shape.is_go_comparable());
}

fn named_ir(module: &str, name: &str, args: Vec<IrType>) -> IrType {
    IrType::Named {
        module: module.into(),
        name: name.into(),
        args: args.into_iter().map(TypeRef::new).collect(),
    }
}

fn tagged_ctor(name: &str, fields: Vec<IrType>) -> ConstructorDecl {
    ConstructorDecl {
        name: name.into(),
        fields: fields.into_iter().map(TypeRef::new).collect(),
        rep: Rep::Tagged,
        record: None,
        record_written_order: None,
        type_params: vec![],
        existentials: vec![],
        constraints: vec![],
        result_args: None,
    }
}

fn adt_lang_items() -> Vec<LangItem> {
    vec![
        lang_type(Lang::Int, "Int"),
        lang_type(Lang::Float, "Float"),
        lang_type(Lang::Bool, "Bool"),
        lang_type(Lang::String, "String"),
        lang_type(Lang::Option, "Option"),
        lang_type(Lang::Result, "Result"),
        LangItem {
            lang: Lang::Err.name().into(),
            module: "Prelude".into(),
            namespace: Namespace::Value,
            name: "Err".into(),
            package: None,
        },
        LangItem {
            lang: Lang::Ok.name().into(),
            module: "Prelude".into(),
            namespace: Namespace::Value,
            name: "Ok".into(),
            package: None,
        },
    ]
}

#[test]
fn adt_shape_slot_pooling_and_ineligible_shapes() {
    let items = adt_lang_items();
    let lang = Known::of(&items);
    let int_ty = named_ir("Prelude", "Int", vec![]);
    let float_ty = named_ir("Prelude", "Float", vec![]);
    let str_ty = named_ir("Prelude", "String", vec![]);

    let shape_decl = TypeDecl {
        name: "Shape".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![
            tagged_ctor("Dot", vec![]),
            tagged_ctor("Circle", vec![float_ty.clone()]),
            tagged_ctor("Rect", vec![float_ty.clone(), float_ty]),
        ],
        foreign_forms: vec![],
    };
    let chain_decl = TypeDecl {
        name: "Chain".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![
            tagged_ctor("End", vec![]),
            tagged_ctor(
                "Link",
                vec![int_ty.clone(), named_ir("App", "Chain", vec![])],
            ),
        ],
        foreign_forms: vec![],
    };
    let huge_decl = TypeDecl {
        name: "Huge".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![
            tagged_ctor("Empty", vec![]),
            tagged_ctor(
                "Big",
                vec![
                    str_ty.clone(),
                    str_ty.clone(),
                    str_ty.clone(),
                    str_ty,
                    int_ty,
                ],
            ),
        ],
        foreign_forms: vec![],
    };

    let mut decls = TypeDecls::new();
    decls.insert(("App", "Shape"), own_decl(&shape_decl));
    decls.insert(("App", "Chain"), own_decl(&chain_decl));
    decls.insert(("App", "Huge"), own_decl(&huge_decl));

    let shape = AdtShape::of(&lang, &decls, Some(&named_ir("App", "Shape", vec![])))
        .expect("Shape eligible");
    assert_eq!(shape.go_type(), "A_App__Shape");
    assert_eq!(
        shape.slots,
        vec![
            AdtSlot::Scalar(Native::Float),
            AdtSlot::Scalar(Native::Float)
        ]
    );
    assert!(!shape.is_go_comparable());
    assert_eq!(
        AdtShape::of(&lang, &decls, Some(&named_ir("App", "Chain", vec![]))),
        None
    );
    assert_eq!(
        AdtShape::of(&lang, &decls, Some(&named_ir("App", "Huge", vec![]))),
        None
    );
}

#[test]
fn concrete_result_and_record_substitution_invariance() {
    let items = adt_lang_items();
    let lang = Known::of(&items);
    let int_ty = named_ir("Prelude", "Int", vec![]);
    let str_ty = named_ir("Prelude", "String", vec![]);
    let result_decl = TypeDecl {
        name: "Result".into(),
        params: vec!["e".into(), "a".into()],
        error: false,
        alias: None,
        constructors: vec![
            tagged_ctor("Err", vec![IrType::Var("e".into())]),
            tagged_ctor("Ok", vec![IrType::Var("a".into())]),
        ],
        foreign_forms: vec![],
    };
    let mut decls = TypeDecls::new();
    decls.insert(
        ("Prelude", "Result"),
        TypeDeclInfo {
            decl: &result_decl,
            own: false,
            package: Some("core"),
        },
    );

    let concrete_result = named_ir("Prelude", "Result", vec![str_ty, int_ty.clone()]);
    let adt = AdtShape::of(&lang, &decls, Some(&concrete_result)).expect("Result eligible");
    assert!(adt.is_result);
    assert!(adt.go_type().starts_with("AI_Prelude__Result__"));
    assert_eq!(
        adt.slots,
        vec![
            AdtSlot::Scalar(Native::String),
            AdtSlot::Scalar(Native::Int)
        ]
    );
    assert!(adt.is_go_comparable());

    let poly_result = named_ir("Prelude", "Result", vec![IrType::Var("e".into()), int_ty]);
    assert_eq!(AdtShape::of(&lang, &decls, Some(&poly_result)), None);
    let poly_record = IrType::Record {
        fields: vec![("r".into(), TypeRef::new(poly_result))],
        tail: None,
    };
    assert_eq!(RecordShape::of(&lang, &decls, Some(&poly_record)), None);
    let concrete_record = IrType::Record {
        fields: vec![("r".into(), TypeRef::new(concrete_result))],
        tail: None,
    };
    let record_shape =
        RecordShape::of(&lang, &decls, Some(&concrete_record)).expect("record with Result");
    assert_eq!(
        record_shape.fields,
        vec![("r".into(), RecordSlot::Adt(adt))]
    );
}

#[test]
fn adt_show_strips_flattened_submodule_prefix() {
    let items = [lang_type(Lang::Int, "Int")];
    let lang = Known::of(&items);
    let int_ty = named_ir("Prelude", "Int", vec![]);
    let pair_decl = TypeDecl {
        name: "Points$Pair".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![tagged_ctor("Points$Pair", vec![int_ty.clone(), int_ty])],
        foreign_forms: vec![],
    };
    let mut decls = TypeDecls::new();
    decls.insert(("App", "Points$Pair"), own_decl(&pair_decl));
    let shape = AdtShape::of(&lang, &decls, Some(&named_ir("App", "Points$Pair", vec![])))
        .expect("Points$Pair eligible");
    let mut shapes = BTreeMap::new();
    shapes.insert(shape, super::adt::AdtOps::SHOW);
    let emitted = super::adt_emit::file(
        &shapes,
        &super::own::Records::new(),
        &super::own::CtorFields::new(),
    );
    assert!(
        emitted.contains("func Show_A_App__Points_x24_Pair("),
        "{emitted}"
    );
    assert!(emitted.contains("return \"Pair\" + \" \" +"), "{emitted}");
    assert!(!emitted.contains("return \"Points$Pair\""), "{emitted}");
    assert!(!emitted.contains("\"math/big\""), "{emitted}");
}

#[test]
fn bigint_scalar_opt_record_and_adt_layouts_emit_math_big_import() {
    let items = [
        lang_type(Lang::BigInt, "BigInt"),
        lang_type(Lang::Option, "Option"),
        lang_type(Lang::Int, "Int"),
    ];
    let lang = Known::of(&items);
    let big_ty = named_ir("Prelude", "BigInt", vec![]);
    let byte_size = alias_decl("ByteSize", &[], big_ty.clone());
    let box_decl = TypeDecl {
        name: "Box".into(),
        params: vec![],
        error: false,
        alias: None,
        constructors: vec![tagged_ctor(
            "Box",
            vec![big_ty.clone(), opt_of(big_ty.clone())],
        )],
        foreign_forms: vec![],
    };
    let mut decls = TypeDecls::new();
    decls.insert(("App", "ByteSize"), own_decl(&byte_size));
    decls.insert(("App", "Box"), own_decl(&box_decl));

    assert_eq!(
        GoType::of(&lang, &decls, Some(&big_ty)),
        Some(GoType::Scalar(Native::BigInt))
    );
    assert_eq!(
        OptRepr::of(
            &lang,
            &decls,
            Some(&opt_of(named_ir("App", "ByteSize", vec![])))
        ),
        Some(OptRepr::Flag(OptPayload::BigInt))
    );

    let rec_ty = IrType::Record {
        fields: vec![("n".into(), TypeRef::new(big_ty))],
        tail: None,
    };
    let rec_shape = RecordShape::of(&lang, &decls, Some(&rec_ty)).expect("BigInt record");
    assert!(!rec_shape.is_go_comparable());
    assert!(rec_shape.has_pointers());
    let mut rec_map = BTreeMap::new();
    rec_map.insert(rec_shape, super::adt::AdtOps::default());
    let rec_go = super::record_emit::file(&rec_map);
    assert!(rec_go.contains("import \"math/big\""), "{rec_go}");
    assert!(rec_go.contains("*big.Int"), "{rec_go}");
    assert!(rec_go.contains("flickrt.EqBigInt("), "{rec_go}");

    let adt_shape =
        AdtShape::of(&lang, &decls, Some(&named_ir("App", "Box", vec![]))).expect("Box ADT");
    assert!(!adt_shape.is_go_comparable());
    assert!(adt_shape.has_pointers());
    let mut adt_map = BTreeMap::new();
    adt_map.insert(
        adt_shape,
        super::adt::AdtOps::EQ_WITH
            .with(super::adt::AdtOps::ORD)
            .with(super::adt::AdtOps::HASH)
            .with(super::adt::AdtOps::SHOW),
    );
    let adt_go = super::adt_emit::file(
        &adt_map,
        &super::own::Records::new(),
        &super::own::CtorFields::new(),
    );
    assert!(adt_go.contains("import \"math/big\""), "{adt_go}");
    assert!(adt_go.contains("flickrt.Opt[*big.Int]"), "{adt_go}");
    assert!(adt_go.contains("flickrt.EqOptBigInt("), "{adt_go}");
}
