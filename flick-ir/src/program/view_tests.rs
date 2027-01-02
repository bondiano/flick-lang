//! Tests of `ProgramView` zero-clone encoding, span remapping, and reachability.

use std::collections::{BTreeMap, BTreeSet};

use super::{Program, VERSION};
use crate::{
    Expr, ExprKind, FileId, IrType, Item, ItemKind, LangItem, Lit, Module, Namespace, Span,
    TypeInterner,
};

#[test]
#[allow(clippy::too_many_lines)]
fn program_view_matches_owned_program_encoding_and_remaps_spans() {
    let mut interner = TypeInterner::new();
    let float_ty = interner.named("Prelude", "Float", Vec::new());
    let pair_ty = interner.tuple(vec![float_ty.clone(), float_ty.clone()]);

    let app_span_a = Span::new(FileId::new(7), 1, 8);
    let app_span_b = Span::new(FileId::new(9), 10, 20);
    let std_span = Span::new(FileId::new(3), 2, 6);

    let app = Module {
        builtin: false,
        name: "App".into(),
        items: vec![Item {
            kind: ItemKind::Value {
                name: "pair".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: Some(pair_ty.clone()),
                inline: Some(crate::InlineHint::Always),
                optimize: None,
                body: Expr::with_ty(
                    ExprKind::Tuple(vec![
                        Expr::with_ty(
                            ExprKind::Lit(Lit::Float(1.0)),
                            app_span_a,
                            Some(float_ty.clone()),
                        ),
                        Expr::with_ty(
                            ExprKind::Lit(Lit::Float(2.0)),
                            app_span_b,
                            Some(float_ty.clone()),
                        ),
                    ]),
                    app_span_a,
                    Some(pair_ty),
                ),
            },
            span: app_span_a,
        }],
        types: Vec::new(),
        preambles: vec![crate::InlineCode {
            code: "const K = 1;".into(),
            span: app_span_b,
        }],
        labels: BTreeMap::default(),
        initialization: crate::Initialization::default(),
        records: BTreeMap::default(),
        package: None,
        exports: crate::Exports {
            ownership_evidence: Vec::new(),
            no_alloc: Vec::new(),
            values: vec![crate::Exported {
                name: "pair".into(),
                sync: Some(0),
                projection: None,
                ownership: None,
            }],
            reexports: Vec::new(),
            host: vec![crate::HostExport {
                name: "pair".into(),
                export_name: "pair".into(),
                span: app_span_b,
            }],
        },
    };
    let std_mod = Module {
        builtin: false,
        name: "Prelude".into(),
        items: vec![Item {
            kind: ItemKind::Value {
                name: "id".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: Some(float_ty.clone()),
                inline: None,
                optimize: None,
                body: Expr::with_ty(ExprKind::Lit(Lit::Float(3.0)), std_span, Some(float_ty)),
            },
            span: std_span,
        }],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::default(),
        initialization: crate::Initialization::default(),
        records: BTreeMap::default(),
        package: None,
        exports: crate::Exports::default(),
    };

    let app_map = crate::FileMap::Map(BTreeMap::from([
        (FileId::new(7), FileId::new(0)),
        (FileId::new(9), FileId::new(1)),
    ]));
    let view = crate::ProgramView {
        ir_version: VERSION.to_owned(),
        compiler: "flick test".to_owned(),
        files: vec!["app7.fl".into(), "app9.fl".into(), "std.fl".into()],
        modules: vec![
            crate::ModuleView {
                module: (&app).into(),
                builtin: false,
                files: app_map,
            },
            crate::ModuleView {
                module: (&std_mod).into(),
                builtin: true,
                files: crate::FileMap::Constant(FileId::new(2)),
            },
        ],
        lang: vec![LangItem {
            lang: "float".into(),
            module: "Prelude".into(),
            namespace: Namespace::Type,
            name: "Float".into(),
            package: None,
        }],
    };

    let owned = view.to_owned_program();
    assert!(!owned.modules[0].builtin);
    assert!(owned.modules[1].builtin);
    assert_eq!(owned.modules[0].items[0].span.file, FileId::new(0));
    assert_eq!(owned.modules[0].preambles[0].span.file, FileId::new(1));
    assert_eq!(owned.modules[0].exports.host[0].span.file, FileId::new(1));
    assert_eq!(owned.modules[1].items[0].span.file, FileId::new(2));

    assert_eq!(view.to_json(), owned.to_json());
    assert_eq!(Program::from_json(&view.to_json()), Ok(owned.clone()));
    #[cfg(feature = "cbor")]
    {
        let view_cbor = view.to_cbor();
        assert_eq!(view_cbor, owned.to_cbor());
        assert_eq!(Program::from_cbor(&view_cbor), Ok(owned.clone()));
        assert_eq!(
            crate::from_cbor_slice::<Program>(&view_cbor),
            Ok(owned.clone())
        );
        assert_eq!(
            crate::from_cbor_slice::<Program>(&crate::to_cbor(&owned)),
            Ok(owned.clone())
        );
    }

    let valid_files: BTreeSet<FileId> = (0..u32::try_from(view.files.len()).expect("file count"))
        .map(FileId::new)
        .collect();
    assert_eq!(
        crate::validate_view(&view, &|_| false, &valid_files),
        crate::validate(&owned, &|_| false, &valid_files)
    );

    let mut bad_files = valid_files;
    bad_files.remove(&FileId::new(2));
    assert_eq!(
        crate::validate_view(&view, &|_| false, &bad_files),
        crate::validate(&owned, &|_| false, &bad_files)
    );
    assert!(!crate::validate_view(&view, &|_| false, &bad_files).is_empty());
}

#[test]
#[allow(clippy::too_many_lines)]
fn each_referenced_module_finds_every_ir_module_reference() {
    let span = Span::new(FileId::new(0), 0, 1);
    let mut interner = TypeInterner::new();
    let named_ty = interner.named("M.TypeNamed", "T", Vec::new());
    let premise_ty = interner.named("M.PremiseType", "T", Vec::new());
    let forall_ty = interner.intern(IrType::Forall {
        vars: vec!["a".into()],
        constraints: vec![crate::Constraint {
            module: "M.ForallConstraint".into(),
            class: "Show".into(),
            args: vec![named_ty.clone()],
            quantified: Some(Box::new(crate::Quantified {
                vars: vec!["b".into()],
                premises: vec![crate::Constraint {
                    module: "M.Premise".into(),
                    class: "Eq".into(),
                    args: vec![premise_ty],
                    quantified: None,
                }],
            })),
        }],
        body: named_ty.clone(),
    });
    let unit = || Expr::new(ExprKind::Lit(Lit::Unit), span);
    let ctor = |module: &str| crate::Constructor {
        module: module.into(),
        ty: "T".into(),
        name: "Mk".into(),
        arity: 0,
        rep: crate::Rep::Tagged,
        dicts: 0,
        fields: Vec::new(),
        type_args: Vec::new(),
    };

    let body = Expr::with_ty(
        ExprKind::Tuple(vec![
            Expr::new(
                ExprKind::Global {
                    module: "M.Global".into(),
                    name: "g".into(),
                    type_args: Vec::new(),
                },
                span,
            ),
            Expr::new(
                ExprKind::Method {
                    dict: crate::Dict::Instance {
                        module: "M.Dict".into(),
                        name: "d".into(),
                        args: Vec::new(),
                    },
                    name: "m".into(),
                    type_args: Vec::new(),
                },
                span,
            ),
            Expr::new(ExprKind::Con(ctor("M.CtorExpr")), span),
            Expr::new(
                ExprKind::Match(
                    Box::new(unit()),
                    vec![crate::Arm {
                        pat: crate::Pat::Con(ctor("M.CtorPat"), Vec::new()),
                        binder_types: Vec::new(),
                        guard: None,
                        body: unit(),
                    }],
                ),
                span,
            ),
            Expr::new(
                ExprKind::Perform {
                    effect: "M.Perform.Op".into(),
                    op: "op".into(),
                    stages: Vec::new(),
                },
                span,
            ),
            Expr::new(ExprKind::ServiceTag("M.ServiceTag.S".into()), span),
            Expr::new(
                ExprKind::Handle(Box::new(crate::Handler {
                    effects: vec![crate::Handled {
                        record: false,
                        effect: "M.Handle.E".into(),
                        operations: vec![crate::OpArm {
                            name: "op".into(),
                            class: crate::OpClass::Tail,
                            dicts: 0,
                            arity: 0,
                            covers: true,
                            function: unit(),
                        }],
                    }],
                    body: unit(),
                    ret: None,
                    errors: Vec::new(),
                })),
                span,
            ),
        ]),
        span,
        Some(forall_ty),
    );

    let module = Module {
        builtin: false,
        name: "App".into(),
        items: vec![
            Item {
                kind: ItemKind::Value {
                    name: "v".into(),
                    type_params: Vec::new(),
                    dicts: Vec::new(),
                    dict_constraints: vec![crate::Constraint {
                        module: "M.Constraint".into(),
                        class: "Eq".into(),
                        args: Vec::new(),
                        quantified: None,
                    }],
                    ty: None,
                    inline: None,
                    optimize: None,
                    body,
                },
                span,
            },
            Item {
                kind: ItemKind::Constructor(ctor("M.CtorItem")),
                span,
            },
            Item {
                kind: ItemKind::Instance {
                    info: Box::new(crate::InstanceInfo {
                        module: "App".into(),
                        name: "inst".into(),
                        class: ("M.Class".into(), "Eq".into()),
                        span: (0, 1),
                        context: Vec::new(),
                        supers: vec![(
                            "Super".into(),
                            crate::Dict::Value {
                                module: "M.Super".into(),
                                name: "s".into(),
                            },
                        )],
                        derived: Some((
                            vec![crate::Dict::Value {
                                module: "M.DerivedDict".into(),
                                name: "dd".into(),
                            }],
                            Some(vec![ctor("M.DerivedCtor")]),
                        )),
                        defaults: Vec::new(),
                        generic: Some(crate::GenericInfo {
                            cases: vec![(ctor("M.GenericCase"), None)],
                            inl: ctor("M.GenericRep"),
                            inr: ctor("M.GenericRep"),
                            con: ctor("M.GenericRep"),
                            field: ctor("M.GenericRep"),
                        }),
                        enumerates: None,
                    }),
                    methods: Vec::new(),
                },
                span,
            },
            Item {
                kind: ItemKind::Service {
                    name: "S".into(),
                    key: "M.ServiceItem.S".into(),
                },
                span,
            },
        ],
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::default(),
        initialization: crate::Initialization::default(),
        records: BTreeMap::default(),
        package: None,
        exports: crate::Exports {
            ownership_evidence: Vec::new(),
            no_alloc: Vec::new(),
            values: Vec::new(),
            reexports: vec![crate::Reexport {
                module: "M.Reexport".into(),
                namespace: Namespace::Value,
                name: "x".into(),
            }],
            host: Vec::new(),
        },
    };

    let mut refs = BTreeSet::new();
    module.each_referenced_module(&mut |m| {
        refs.insert(m.to_owned());
    });
    let expected: BTreeSet<String> = [
        "M.Global",
        "M.Dict",
        "M.CtorExpr",
        "M.CtorPat",
        "M.Perform",
        "M.ServiceTag",
        "M.Handle",
        "M.CtorItem",
        "M.Class",
        "M.Super",
        "M.DerivedDict",
        "M.DerivedCtor",
        "M.GenericCase",
        "M.GenericRep",
        "M.ServiceItem",
        "M.Reexport",
        "M.Constraint",
        "M.TypeNamed",
        "M.ForallConstraint",
        "M.Premise",
        "M.PremiseType",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    assert_eq!(refs, expected);
}
