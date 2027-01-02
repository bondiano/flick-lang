use flick_ir::{
    AtomicAccess, Constructor, Dict, EnumLit, Expr, ExprKind, Handled, Handler, JsClass, Lift, Lit,
    Num, OpArm, OpClass, Param, Pat, RecordField, Rep, Stage, Stmt, StorageExpr, StorageFieldMode,
    StorageOp, StorageOrder, StorageOwner, TypeInterner,
};

use super::{assert_cbor_round_trip, base_origins, mk_expr, mk_lit_int, mk_value};
use crate::ir::identity::{ValueId, canonical_body};
use crate::ir::print;

#[test]
fn field_slot_and_within_owner_evidence_preserve_scope_and_specialization() {
    let origins = base_origins("Synthetic");

    let field_item = |slot: Option<usize>| {
        mk_value(
            "f",
            Vec::new(),
            None,
            mk_expr(ExprKind::Lambda {
                params: vec![Param {
                    pat: Pat::Bind("r".to_owned()),
                    stage: Stage::Pure,
                    ty: None,
                    binder_types: Vec::new(),
                }],
                body: Box::new(mk_expr(ExprKind::Field(
                    Box::new(mk_expr(ExprKind::Local("r".to_owned()))),
                    RecordField {
                        label: "x".to_owned(),
                        slot,
                    },
                ))),
            }),
        )
    };
    let f_none = canonical_body(&field_item(None), &origins).expect("slot None");
    let f_slot0 = canonical_body(&field_item(Some(0)), &origins).expect("slot 0");
    let f_slot1 = canonical_body(&field_item(Some(1)), &origins).expect("slot 1");
    assert_cbor_round_trip(&f_none);
    assert_cbor_round_trip(&f_slot0);
    assert_cbor_round_trip(&f_slot1);
    assert_ne!(f_none.hash(), f_slot0.hash());
    assert_ne!(f_slot0.hash(), f_slot1.hash());

    let within_item = |o1: &str, o2: &str, chosen: &str| {
        mk_value(
            "w",
            Vec::new(),
            None,
            mk_expr(ExprKind::Block(
                vec![
                    Stmt::let_bind(
                        Pat::Bind(o1.to_owned()),
                        mk_expr(ExprKind::ReadOwnerEvidence),
                    ),
                    Stmt::let_bind(
                        Pat::Bind(o2.to_owned()),
                        mk_expr(ExprKind::ReadOwnerEvidence),
                    ),
                ],
                Box::new(mk_expr(ExprKind::Within(
                    chosen.to_owned(),
                    Box::new(mk_expr(ExprKind::WithOwnerEvidence(
                        Box::new(mk_expr(ExprKind::Local(chosen.to_owned()))),
                        Box::new(mk_expr(ExprKind::Await(Box::new(mk_lit_int(1))))),
                    ))),
                ))),
            )),
        )
    };
    let w_inner_a = canonical_body(&within_item("a", "b", "b"), &origins).expect("within inner a");
    let w_inner_b = canonical_body(&within_item("x", "y", "y"), &origins).expect("within inner b");
    let w_outer = canonical_body(&within_item("a", "b", "a"), &origins).expect("within outer");
    assert_cbor_round_trip(&w_inner_a);
    assert_eq!(w_inner_a.bytes(), w_inner_b.bytes());
    assert_ne!(w_inner_a.hash(), w_outer.hash());
}

#[test]
fn dictionary_abstraction_method_and_error_rejection_invariants() {
    let mut interner = TypeInterner::new();
    let int_ty = interner.named("Prelude", "Int", Vec::new());
    let origins = base_origins("Synthetic");

    let dict_expr = |g1: &str, g2: &str, use_given: &str, opened: &str, field_dict: &str| {
        let ctor = Constructor {
            module: "Synthetic".to_owned(),
            ty: "Boxed".to_owned(),
            name: "Boxed".to_owned(),
            arity: 0,
            rep: Rep::Typeof(JsClass::Array),
            dicts: 1,
            fields: Vec::new(),
            type_args: Vec::new(),
        };
        let complex_dict = Dict::Instance {
            module: "Synthetic".to_owned(),
            name: "inst".to_owned(),
            args: vec![
                Dict::Given(use_given.to_owned()),
                Dict::Value {
                    module: "Synthetic".to_owned(),
                    name: "named_dict".to_owned(),
                },
                Dict::Opened {
                    binder: opened.to_owned(),
                    field: "eq".to_owned(),
                },
                Dict::Field(field_dict.to_owned()),
                Dict::Super {
                    dict: Box::new(Dict::Structural {
                        class: "Eq".to_owned(),
                        fields: vec![Dict::Primitive {
                            constraint: "Has".to_owned(),
                            labels: vec!["x".to_owned()],
                        }],
                    }),
                    class: "Base".to_owned(),
                },
                Dict::Site {
                    place: "test.fl:1:1".to_owned(),
                    definition: "d".to_owned(),
                },
            ],
        };
        mk_value(
            "d",
            Vec::new(),
            None,
            mk_expr(ExprKind::Abstract(
                vec![g1.to_owned(), g2.to_owned()],
                Box::new(mk_expr(ExprKind::Block(
                    vec![
                        Stmt::let_bind(Pat::Bind(opened.to_owned()), mk_lit_int(0)),
                        Stmt::let_bind(
                            Pat::Con(ctor, vec![Pat::Bind(field_dict.to_owned())]),
                            mk_lit_int(0),
                        ),
                    ],
                    Box::new(mk_expr(ExprKind::Dicts(
                        Box::new(mk_expr(ExprKind::Method {
                            dict: complex_dict.clone(),
                            name: "eq".to_owned(),
                            type_args: vec![int_ty.clone()],
                        })),
                        vec![complex_dict],
                    ))),
                ))),
            )),
        )
    };
    let d1 = canonical_body(&dict_expr("$d1", "$d2", "$d2", "m1", "fd1"), &origins).expect("d1");
    let d2 = canonical_body(&dict_expr("$a", "$b", "$b", "m2", "fd2"), &origins).expect("d2");
    let d_swap =
        canonical_body(&dict_expr("$d1", "$d2", "$d1", "m1", "fd1"), &origins).expect("d_swap");
    assert_cbor_round_trip(&d1);
    assert_eq!(d1.bytes(), d2.bytes());
    assert_ne!(d1.hash(), d_swap.hash());
    assert!(d1.references.contains(&ValueId {
        origin: "workspace:synthetic".to_owned(),
        module: "Synthetic".to_owned(),
        name: "named_dict".to_owned(),
    }));

    let bad_dict = mk_value(
        "bad",
        Vec::new(),
        None,
        mk_expr(ExprKind::Method {
            dict: Dict::Error,
            name: "eq".to_owned(),
            type_args: Vec::new(),
        }),
    );
    assert!(canonical_body(&bad_dict, &origins).is_none());
}

#[test]
fn storage_borrow_atomic_and_transfer_canonicalize_alpha_invariantly() {
    let mut interner = TypeInterner::new();
    let int_ty = interner.named("Prelude", "Int", Vec::new());
    let unit_ty = interner.named("Prelude", "Unit", Vec::new());
    let origins = base_origins("Synthetic");

    let mut borrow_item = |region: &str, param_name: &str| {
        let local_handle = interner.storage_handle(
            StorageOwner::Local(region.to_owned()),
            vec![("n".to_owned(), StorageFieldMode::Atomic, int_ty.clone())],
        );
        let exclusive_handle = interner.storage_handle(
            StorageOwner::Exclusive,
            vec![("n".to_owned(), StorageFieldMode::Atomic, int_ty.clone())],
        );
        let mut atomic_cas = mk_expr(ExprKind::Storage(Box::new(StorageExpr {
            evidence: None,
            op: StorageOp::Atomic {
                owner: StorageOwner::Local(region.to_owned()),
                field: "n".to_owned(),
                access: AtomicAccess::CompareExchange {
                    success: StorageOrder::AcqRel,
                    failure: StorageOrder::Acquire,
                },
            },
            operands: vec![
                mk_expr(ExprKind::Local(param_name.to_owned())),
                mk_lit_int(1),
                mk_lit_int(2),
            ],
        })));
        atomic_cas.ty = Some(unit_ty.clone());
        let callback = mk_expr(ExprKind::Lambda {
            params: vec![Param {
                pat: Pat::Bind(param_name.to_owned()),
                stage: Stage::Sync,
                ty: Some(local_handle.clone()),
                binder_types: vec![(param_name.to_owned(), local_handle)],
            }],
            body: Box::new(atomic_cas),
        });
        let transfer = mk_expr(ExprKind::Storage(Box::new(StorageExpr {
            evidence: None,
            op: StorageOp::Transfer,
            operands: vec![mk_expr(ExprKind::Storage(Box::new(StorageExpr {
                evidence: None,
                op: StorageOp::Alloc {
                    owner: StorageOwner::Exclusive,
                    labels: vec!["n".to_owned()],
                },
                operands: vec![mk_lit_int(1)],
            })))],
        })));
        mk_value(
            "borrow",
            Vec::new(),
            Some(exclusive_handle),
            mk_expr(ExprKind::Storage(Box::new(StorageExpr {
                evidence: None,
                op: StorageOp::Borrow {
                    region: region.to_owned(),
                },
                operands: vec![transfer, callback],
            }))),
        )
    };
    let b1 = canonical_body(&borrow_item("borrow@10", "h1"), &origins).expect("borrow 1");
    let b2 = canonical_body(&borrow_item("borrow@999", "h2"), &origins).expect("borrow 2");
    assert_cbor_round_trip(&b1);
    assert_eq!(b1.bytes(), b2.bytes());
}

fn storage_expr(op: StorageOp, operands: Vec<Expr>) -> Expr {
    mk_expr(ExprKind::Storage(Box::new(StorageExpr {
        evidence: None,
        op,
        operands,
    })))
}

#[test]
fn misc_ir_expressions_and_abort_handler_canonicalize() {
    let mut interner = TypeInterner::new();
    let int_ty = interner.named("Prelude", "Int", Vec::new());
    let origins = base_origins("Synthetic");

    let rec = |label: &str, value: i32| {
        Box::new(mk_expr(ExprKind::Record(vec![(
            label.to_owned(),
            mk_lit_int(value),
        )])))
    };
    let misc_item = mk_value(
        "misc",
        Vec::new(),
        None,
        mk_expr(ExprKind::Tuple(vec![
            mk_expr(ExprKind::Con(Constructor {
                module: "Synthetic".to_owned(),
                ty: "Tag".to_owned(),
                name: "A".to_owned(),
                arity: 0,
                rep: Rep::Literal(EnumLit::String("a".to_owned())),
                dicts: 0,
                fields: Vec::new(),
                type_args: Vec::new(),
            })),
            mk_expr(ExprKind::ServiceTag("Synthetic.Svc".to_owned())),
            mk_expr(ExprKind::Label("field".to_owned())),
            mk_expr(ExprKind::Each {
                stop: Some(Box::new(mk_expr(ExprKind::Lit(Lit::Bool(false))))),
                pat: Pat::Bind("el".to_owned()),
                binder_types: vec![("el".to_owned(), int_ty)],
                source: Box::new(mk_expr(ExprKind::List(vec![mk_lit_int(1)]))),
                body: Box::new(mk_expr(ExprKind::Yield(Box::new(mk_expr(
                    ExprKind::Local("el".to_owned()),
                ))))),
            }),
            mk_expr(ExprKind::Loop {
                condition: Box::new(mk_expr(ExprKind::Lit(Lit::Bool(false)))),
                body: Box::new(mk_expr(ExprKind::Lit(Lit::Unit))),
            }),
            mk_expr(ExprKind::Dictionary(vec![("m".to_owned(), mk_lit_int(1))])),
            mk_expr(ExprKind::Update(
                rec("x", 1),
                vec![("x".to_owned(), mk_lit_int(2))],
            )),
            mk_expr(ExprKind::RecordOverlay(rec("a", 1), rec("b", 2))),
            mk_expr(ExprKind::Unwrap(Box::new(mk_lit_int(1)))),
            mk_expr(ExprKind::Neg(Num::Int64, Box::new(mk_lit_int(5)))),
            mk_expr(ExprKind::Lift(
                Box::new(mk_lit_int(0)),
                Lift::Eff(Box::new(Lift::Stage {
                    param: None,
                    from: Stage::Pure,
                    to: Stage::Runtime,
                    result: None,
                })),
            )),
            storage_expr(
                StorageOp::AtOnce,
                vec![storage_expr(
                    StorageOp::ArrayLength,
                    vec![storage_expr(
                        StorageOp::ArrayMake {
                            owner: StorageOwner::Confined,
                        },
                        vec![mk_lit_int(3), mk_lit_int(0)],
                    )],
                )],
            ),
            mk_expr(ExprKind::Handle(Box::new(Handler {
                effects: vec![Handled {
                    record: false,
                    effect: "Synthetic.Svc".to_owned(),
                    operations: vec![OpArm {
                        name: "abort_op".to_owned(),
                        class: OpClass::Abort,
                        dicts: 0,
                        arity: 1,
                        covers: true,
                        function: mk_expr(ExprKind::Lambda {
                            params: vec![Param {
                                pat: Pat::Bind("v".to_owned()),
                                stage: Stage::Runtime,
                                ty: None,
                                binder_types: Vec::new(),
                            }],
                            body: Box::new(mk_expr(ExprKind::Local("v".to_owned()))),
                        }),
                    }],
                }],
                body: mk_lit_int(0),
                ret: None,
                errors: Vec::new(),
            }))),
        ])),
    );
    let misc = canonical_body(&misc_item, &origins).expect("misc");
    assert_cbor_round_trip(&misc);
}

#[test]
fn memory_obligations_and_preferences_change_the_body_identity() {
    use flick_ir::{MemoryEvidence, MemoryProperty};
    let origins = base_origins("Synthetic");
    let make = |alignment, required| {
        let op = StorageOp::ArrayMake {
            owner: StorageOwner::Confined,
        };
        let mut request = MemoryEvidence::access(&op).expect("allocation");
        if required {
            request.required.push(MemoryProperty::Alignment(alignment));
        } else {
            request.preferred.push(MemoryProperty::Alignment(alignment));
        }
        let body = mk_expr(ExprKind::Storage(Box::new(StorageExpr {
            op,
            operands: vec![mk_lit_int(2), mk_lit_int(7)],
            evidence: Some(Box::new(request)),
        })));
        canonical_body(&mk_value("make", vec![], None, body), &origins)
            .expect("canonical request")
            .hash()
    };
    assert_ne!(make(32, true), make(32, false));
    assert_ne!(make(32, true), make(16, true));
    assert_eq!(make(32, true), make(32, true));
}

#[test]
fn whether_a_handler_is_a_record_changes_the_body_identity_and_the_print() {
    let origins = base_origins("Synthetic");
    let handler = |record| {
        mk_expr(ExprKind::Handle(Box::new(Handler {
            effects: vec![Handled {
                record,
                effect: "Synthetic.Svc".to_owned(),
                operations: vec![OpArm {
                    name: "op".to_owned(),
                    class: OpClass::Tail,
                    dicts: 0,
                    arity: 1,
                    covers: true,
                    function: mk_lit_int(1),
                }],
            }],
            body: mk_lit_int(0),
            ret: None,
            errors: Vec::new(),
        })))
    };
    let hash = |record| {
        canonical_body(&mk_value("given", vec![], None, handler(record)), &origins)
            .expect("canonical handler")
            .hash()
    };
    assert_ne!(hash(true), hash(false));
    assert_ne!(handler(true), handler(false));
    assert!(print::expr(&handler(true)).contains("record Synthetic.Svc.op"));
    assert!(!print::expr(&handler(false)).contains("record"));
}
