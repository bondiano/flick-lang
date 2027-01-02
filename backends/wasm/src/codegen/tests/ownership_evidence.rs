use flick_ir::{
    Arith, BinOp, Exported, ExprKind, IrType, ItemKind, Lit, Num, OWNERSHIP_EVIDENCE_VERSION,
    OptimizeMode, OwnershipEvidence, OwnershipFact, OwnershipSite, OwnershipSummary,
    ParamOwnership, ParamRetention, Pat, ResultOwnership, Stmt, SubobjectPath, TypeRef,
};
use wasmtime::{Engine, Instance, Store};

use super::{emit, expr, int, lambda, parameter, program, span};

#[test]
fn exclusive_update_reuses_cell_while_shared_twin_preserves_old_version_and_zero_reuses() {
    let rec_ty = TypeRef::new(IrType::Record {
        fields: vec![("x".into(), int())],
        tail: None,
    });
    let field = |n| ("x".into(), expr(ExprKind::Lit(Lit::Int(n)), int()));
    let make_r = || expr(ExprKind::Record(vec![field(11)]), rec_ty.clone());
    let local_r = || expr(ExprKind::Local("v".into()), rec_ty.clone());

    // Eligible exclusive path: `v` dies at the update.
    let excl_body = expr(
        ExprKind::Block(
            vec![Stmt::let_typed(
                Pat::Bind("v".into()),
                vec![("v".into(), rec_ty.clone())],
                make_r(),
            )],
            Box::new(
                expr(
                    ExprKind::Update(Box::new(local_r()), vec![field(42)]),
                    rec_ty.clone(),
                )
                .read_field("x".into(), span()),
            ),
        ),
        int(),
    );

    // Shared twin: old `v` remains live after update (`v.x + v2.x == 11 + 42 == 53`).
    let twin_body = expr(
        ExprKind::Block(
            vec![
                Stmt::let_typed(
                    Pat::Bind("v".into()),
                    vec![("v".into(), rec_ty.clone())],
                    make_r(),
                ),
                Stmt::let_typed(
                    Pat::Bind("v2".into()),
                    vec![("v2".into(), rec_ty.clone())],
                    expr(
                        ExprKind::Update(Box::new(local_r()), vec![field(42)]),
                        rec_ty.clone(),
                    ),
                ),
            ],
            Box::new(expr(
                ExprKind::Binary(
                    BinOp::Arith(Arith::Add, Num::Int),
                    Box::new(local_r().read_field("x".into(), span())),
                    Box::new(
                        expr(ExprKind::Local("v2".into()), rec_ty.clone())
                            .read_field("x".into(), span()),
                    ),
                ),
                int(),
            )),
        ),
        int(),
    );

    let ir = program(vec![("excl", excl_body), ("twin", twin_body)]);
    let bytes = emit(
        &ir,
        &[
            ("Example".into(), "excl".into()),
            ("Example".into(), "twin".into()),
        ],
    )
    .expect("emit Wasm");
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, bytes).expect("validate Wasm");
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[]).expect("instantiate");
    let excl = instance
        .get_typed_func::<(), i32>(&mut store, "Example.excl")
        .expect("excl");
    let twin = instance
        .get_typed_func::<(), i32>(&mut store, "Example.twin")
        .expect("twin");
    let in_place = instance
        .get_typed_func::<(), u32>(&mut store, "flick_heap_in_place_reuses")
        .expect("in_place");
    let live = instance
        .get_typed_func::<(), u32>(&mut store, "flick_heap_live_objects")
        .expect("live");

    // Shared twin must keep old `v.x == 11` intact and perform 0 in-place rewrites!
    assert_eq!(twin.call(&mut store, ()).expect("run twin"), 53);
    assert_eq!(in_place.call(&mut store, ()).expect("reuses"), 0);
    assert_eq!(live.call(&mut store, ()).expect("live"), 0);

    // Eligible exclusive path performs 1 in-place cell rewrite and leaves 0 live objects!
    assert_eq!(excl.call(&mut store, ()).expect("run excl"), 42);
    assert_eq!(in_place.call(&mut store, ()).expect("reuses"), 1);
    assert_eq!(live.call(&mut store, ()).expect("live"), 0);
}

#[test]
fn read_only_loan_summary_runs_cleanly_and_corrupt_claim_fails_closed() {
    let inner_ty = TypeRef::new(IrType::Record {
        fields: vec![("x".into(), int())],
        tail: None,
    });
    let outer_ty = TypeRef::new(IrType::Record {
        fields: vec![("inner".into(), inner_ty.clone()), ("tag".into(), int())],
        tail: None,
    });
    // Reads pointer field `r.inner` while `r` stays live for `r.tag`, exercising the
    // `is_read_loan_param` pointer-projection fast path without double-retaining `inner`!
    let reader = lambda(
        vec![parameter("r", outer_ty.clone())],
        expr(
            ExprKind::Binary(
                BinOp::Arith(Arith::Add, Num::Int),
                Box::new(
                    expr(ExprKind::Local("r".into()), outer_ty.clone())
                        .read_field("inner".into(), span())
                        .read_field("x".into(), span()),
                ),
                Box::new(
                    expr(ExprKind::Local("r".into()), outer_ty.clone())
                        .read_field("tag".into(), span()),
                ),
            ),
            int(),
        ),
    );
    let caller = expr(
        ExprKind::App {
            func: Box::new(expr(
                ExprKind::Global {
                    module: "Example".into(),
                    name: "get_x".into(),
                    type_args: vec![],
                },
                reader.ty.clone().expect("reader ty"),
            )),
            arg: Box::new(expr(
                ExprKind::Record(vec![
                    (
                        "inner".into(),
                        expr(
                            ExprKind::Record(vec![(
                                "x".into(),
                                expr(ExprKind::Lit(Lit::Int(70)), int()),
                            )]),
                            inner_ty,
                        ),
                    ),
                    ("tag".into(), expr(ExprKind::Lit(Lit::Int(7)), int())),
                ]),
                outer_ty,
            )),
            stage: flick_ir::Stage::Pure,
            arg_first: false,
        },
        int(),
    );

    let mut ir = program(vec![("get_x", reader), ("run", caller)]);
    ir.modules[0].exports.values.push(Exported {
        name: "get_x".into(),
        sync: None,
        projection: None,
        ownership: Some(OwnershipSummary {
            version: OWNERSHIP_EVIDENCE_VERSION,
            params: vec![ParamOwnership {
                non_duplicable: false,
                retention: ParamRetention::ReadLoanOnly,
                exclusive_subobjects: vec![],
                read_loan_fields: vec!["inner".into(), "tag".into()],
            }],
            result: ResultOwnership::SharedOrUnknown,
            required_capabilities: vec![],
        }),
    });

    let bytes = emit(&ir, &[("Example".into(), "run".into())]).expect("valid read loan emits");
    let engine = Engine::default();
    let module = wasmtime::Module::new(&engine, bytes).expect("validate Wasm");
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[]).expect("instantiate");
    let run = instance
        .get_typed_func::<(), i32>(&mut store, "Example.run")
        .expect("run");
    let live = instance
        .get_typed_func::<(), u32>(&mut store, "flick_heap_live_objects")
        .expect("live");
    assert_eq!(run.call(&mut store, ()).expect("run"), 77);
    assert_eq!(live.call(&mut store, ()).expect("live"), 0);
}

#[test]
fn corrupt_ownership_claim_fails_closed_in_wasm_emit() {
    let one = expr(ExprKind::Lit(Lit::Int(1)), int());
    let mut ir = program(vec![
        ("run", one.clone()),
        ("annotated", lambda(vec![parameter("x", int())], one)),
    ]);
    ir.modules[0]
        .exports
        .ownership_evidence
        .push(OwnershipEvidence {
            version: OWNERSHIP_EVIDENCE_VERSION,
            item: "run".into(),
            fact: OwnershipFact::ReadOnlyLoan {
                path: SubobjectPath::root(),
                parent_may_be_shared: true,
            },
            site: OwnershipSite::RecordUpdate {
                binding: "r".into(),
                fields: vec!["x".into()],
            },
            required_capability: None,
        });
    let err = emit(&ir, &[("Example".into(), "run".into())])
        .expect_err("corrupt ownership evidence must be rejected");
    assert!(err.to_string().contains("ownership evidence"), "{err}");

    let ItemKind::Value { optimize, .. } = &mut ir.modules[0].items[1].kind else {
        unreachable!();
    };
    *optimize = Some(OptimizeMode::Speed);
    let err = super::super::optimize(&mut ir)
        .expect_err("reconciliation must not discard a corrupt input claim");
    assert!(err.to_string().contains("ownership evidence"), "{err}");
}
