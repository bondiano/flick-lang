use std::collections::BTreeSet;

use super::{at, program};
use crate::{
    Exported, Expr, ExprKind, FileId, Item, ItemKind, Lit, Module, OWNERSHIP_EVIDENCE_VERSION,
    OwnershipCapability, OwnershipEvidence, OwnershipFact, OwnershipSite, OwnershipSummary, Param,
    ParamOwnership, ParamRetention, Pat, Program, ResultOwnership, Stage, Stmt, StorageExpr,
    StorageOp, StorageOwner, SubobjectPath, validate,
};

fn val_item(name: &str, params: &[&str], body: Expr) -> Item {
    let body = if params.is_empty() {
        body
    } else {
        at(ExprKind::Lambda {
            params: params
                .iter()
                .map(|p| Param {
                    pat: Pat::Bind((*p).into()),
                    stage: Stage::Pure,
                    ty: None,
                    binder_types: Vec::new(),
                })
                .collect(),
            body: Box::new(body),
        })
    };
    Item {
        kind: ItemKind::Value {
            name: name.into(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body,
        },
        span: at(ExprKind::Lit(Lit::Unit)).span,
    }
}

fn check(prog: &Program) -> Vec<String> {
    let files = BTreeSet::from([FileId::new(0)]);
    validate(prog, &|_| true, &files)
}

#[test]
fn valid_move_exclusive_and_read_loan_evidence_passes_and_round_trips() {
    let body = at(ExprKind::Block(
        vec![Stmt::let_bind(
            Pat::Bind("r".into()),
            at(ExprKind::Record(vec![(
                "x".into(),
                at(ExprKind::Lit(Lit::Int(1))),
            )])),
        )],
        Box::new(at(ExprKind::Update(
            Box::new(at(ExprKind::Local("r".into()))),
            vec![("x".into(), at(ExprKind::Lit(Lit::Int(2))))],
        ))),
    ));
    let mut prog = program(at(ExprKind::Lit(Lit::Unit)));
    prog.modules[0].items = vec![val_item("f", &["h"], body)];
    prog.modules[0].exports.values = vec![Exported {
        name: "f".into(),
        sync: None,
        projection: None,
        ownership: Some(OwnershipSummary {
            version: OWNERSHIP_EVIDENCE_VERSION,
            params: vec![ParamOwnership {
                non_duplicable: true,
                retention: ParamRetention::ConsumedNoRetain,
                exclusive_subobjects: vec![SubobjectPath::field("x")],
                read_loan_fields: vec!["tag".into()],
            }],
            result: ResultOwnership::FreshExclusive,
            required_capabilities: Vec::new(),
        }),
    }];
    prog.modules[0].exports.ownership_evidence = vec![
        OwnershipEvidence {
            version: OWNERSHIP_EVIDENCE_VERSION,
            item: "f".into(),
            fact: OwnershipFact::ExclusiveAllocation {
                path: SubobjectPath::root(),
            },
            site: OwnershipSite::RecordUpdate {
                binding: "r".into(),
                fields: vec!["x".into()],
            },
            required_capability: None,
        },
        OwnershipEvidence {
            version: OWNERSHIP_EVIDENCE_VERSION,
            item: "f".into(),
            fact: OwnershipFact::ReadOnlyLoan {
                path: SubobjectPath::field("tag"),
                parent_may_be_shared: true,
            },
            site: OwnershipSite::MoveLocal {
                binding: "r".into(),
            },
            required_capability: None,
        },
    ];
    assert!(check(&prog).is_empty(), "{:?}", check(&prog));
    #[cfg(feature = "json")]
    assert_eq!(Program::from_json(&prog.to_json()), Ok(prog.clone()));
    #[cfg(feature = "cbor")]
    assert_eq!(Program::from_cbor(&prog.to_cbor()), Ok(prog));
}

#[test]
fn corrupt_and_stale_ownership_claims_fail_closed() {
    // 1. Live old version after update rejects ExclusiveAllocation.
    let shared_twin = at(ExprKind::Block(
        vec![
            Stmt::let_bind(
                Pat::Bind("r".into()),
                at(ExprKind::Record(vec![(
                    "x".into(),
                    at(ExprKind::Lit(Lit::Int(1))),
                )])),
            ),
            Stmt::let_bind(
                Pat::Bind("r2".into()),
                at(ExprKind::Update(
                    Box::new(at(ExprKind::Local("r".into()))),
                    vec![("x".into(), at(ExprKind::Lit(Lit::Int(2))))],
                )),
            ),
        ],
        Box::new(at(ExprKind::Tuple(vec![
            at(ExprKind::Local("r".into())),
            at(ExprKind::Local("r2".into())),
        ]))),
    ));
    let mut prog = program(at(ExprKind::Lit(Lit::Unit)));
    prog.modules[0].items = vec![val_item("twin", &[], shared_twin)];
    prog.modules[0].exports.ownership_evidence = vec![OwnershipEvidence {
        version: OWNERSHIP_EVIDENCE_VERSION,
        item: "twin".into(),
        fact: OwnershipFact::ExclusiveAllocation {
            path: SubobjectPath::root(),
        },
        site: OwnershipSite::RecordUpdate {
            binding: "r".into(),
            fields: vec!["x".into()],
        },
        required_capability: None,
    }];
    let errors = check(&prog);
    assert!(
        errors
            .iter()
            .any(|e| e.contains("old version remains live")),
        "expected live-after-update rejection, got {errors:?}"
    );

    // 2. Unknown callback rejects ExclusiveAllocation.
    let cb_body = at(ExprKind::Block(
        vec![
            Stmt::let_bind(
                Pat::Bind("r".into()),
                at(ExprKind::Record(vec![(
                    "x".into(),
                    at(ExprKind::Lit(Lit::Int(1))),
                )])),
            ),
            Stmt::Expr(at(ExprKind::App {
                func: Box::new(at(ExprKind::Local("cb".into()))),
                arg: Box::new(at(ExprKind::Local("r".into()))),
                stage: Stage::Pure,
                arg_first: false,
            })),
        ],
        Box::new(at(ExprKind::Update(
            Box::new(at(ExprKind::Local("r".into()))),
            vec![("x".into(), at(ExprKind::Lit(Lit::Int(2))))],
        ))),
    ));
    prog.modules[0].items = vec![val_item("cb_test", &["cb"], cb_body)];
    prog.modules[0].exports.ownership_evidence[0].item = "cb_test".into();
    let errors = check(&prog);
    assert!(
        errors.iter().any(|e| e.contains("unknown callback")),
        "expected unknown-callback rejection, got {errors:?}"
    );
}

#[test]
fn retained_slice_rejects_exclusive_ownership_claim() {
    let mut prog = program(at(ExprKind::Lit(Lit::Unit)));
    let slice_body = at(ExprKind::Block(
        vec![
            Stmt::let_bind(
                Pat::Bind("xs".into()),
                at(ExprKind::List(vec![at(ExprKind::Lit(Lit::Int(1)))])),
            ),
            Stmt::let_bind(
                Pat::Bind("s".into()),
                at(ExprKind::App {
                    func: Box::new(at(ExprKind::Global {
                        module: "List".into(),
                        name: "tail".into(),
                        type_args: Vec::new(),
                    })),
                    arg: Box::new(at(ExprKind::Local("xs".into()))),
                    stage: Stage::Pure,
                    arg_first: false,
                }),
            ),
        ],
        Box::new(at(ExprKind::Local("s".into()))),
    ));
    prog.modules[0].items = vec![val_item("slice_test", &[], slice_body)];
    prog.modules[0].exports.ownership_evidence = vec![OwnershipEvidence {
        version: OWNERSHIP_EVIDENCE_VERSION,
        item: "slice_test".into(),
        fact: OwnershipFact::ExclusiveAllocation {
            path: SubobjectPath::root(),
        },
        site: OwnershipSite::MoveLocal {
            binding: "xs".into(),
        },
        required_capability: None,
    }];
    let errors = check(&prog);
    assert!(
        errors.iter().any(|e| e.contains("retained slice")),
        "expected retained-slice rejection, got {errors:?}"
    );
}

#[test]
fn move_read_loan_and_shared_shape_invariants_fail_closed() {
    // NonDuplicableMove cannot authorize RecordUpdate; ReadOnlyLoan cannot authorize writes.
    let mut bad_move = OwnershipEvidence {
        version: OWNERSHIP_EVIDENCE_VERSION,
        item: "slice_test".into(),
        fact: OwnershipFact::NonDuplicableMove,
        site: OwnershipSite::RecordUpdate {
            binding: "xs".into(),
            fields: vec!["x".into()],
        },
        required_capability: None,
    };
    assert!(bad_move.validate_shape().is_err());
    bad_move.fact = OwnershipFact::ReadOnlyLoan {
        path: SubobjectPath::root(),
        parent_may_be_shared: true,
    };
    assert!(bad_move.validate_shape().is_err());

    // ExclusiveAllocation on shared storage op fails closed.
    let shared_claim = OwnershipEvidence {
        version: OWNERSHIP_EVIDENCE_VERSION,
        item: "slice_test".into(),
        fact: OwnershipFact::ExclusiveAllocation {
            path: SubobjectPath::root(),
        },
        site: OwnershipSite::Storage {
            op: StorageOp::Store {
                owner: StorageOwner::Shared,
                field: "v".into(),
            },
            read_only: false,
        },
        required_capability: None,
    };
    assert!(shared_claim.validate_shape().is_err());
}

#[test]
fn required_ownership_capability_surfaces_in_program_requirements() {
    let mut prog = program(at(ExprKind::Storage(Box::new(StorageExpr {
        evidence: None,
        op: StorageOp::AtOnce,
        operands: vec![at(ExprKind::Lit(Lit::Unit))],
    }))));
    let item_name = match &prog.modules[0].items[0].kind {
        ItemKind::Value { name, .. } => name.clone(),
        _ => unreachable!(),
    };
    prog.modules[0].exports.ownership_evidence = vec![OwnershipEvidence {
        version: OWNERSHIP_EVIDENCE_VERSION,
        item: item_name,
        fact: OwnershipFact::NonDuplicableMove,
        site: OwnershipSite::Storage {
            op: StorageOp::AtOnce,
            read_only: false,
        },
        required_capability: Some(OwnershipCapability::ZeroCopyMove),
    }];
    let reqs = prog.storage_requirements();
    assert!(reqs.contains("ownership.zero-copy-move"), "{reqs:?}");
    let _: &Module = &prog.modules[0];
}
