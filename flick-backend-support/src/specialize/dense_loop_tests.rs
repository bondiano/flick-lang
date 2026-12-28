//! Unit tests for `#2562` symbolic dense collection loop proofs and negative
//! premise-mutation refusals.

use std::collections::{BTreeMap, BTreeSet};

use flick_ir::{
    Arith, BinOp, FileId, IrType, Lang, LangItem, Lit, MemoryEvidence, MemoryProperty, Namespace,
    Num, OWNERSHIP_EVIDENCE_VERSION, OwnershipEvidence, OwnershipFact, OwnershipSite, Span, Stage,
    StorageOp, StorageOwner, SubobjectPath, TypeRef,
};

use super::dense_loop::{
    AliasingProof, BytePred, ByteScanExit, DenseCollectionKind, DenseElemKind, DenseLoopContext,
    DenseLoopKind, DenseLoopSkipReason, MAX_DENSE_LOOP_NODES, prove_dense_each_loop,
    prove_dense_while_loop,
};
use super::{SpecExpr, SpecExprKind, SpecPat, SpecStmt, SymbolId, ValueRep};

fn sp() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn lang_items() -> Vec<LangItem> {
    [
        (Lang::Int, "Int"),
        (Lang::Int64, "Int64"),
        (Lang::UInt8, "UInt8"),
        (Lang::Float, "Float"),
        (Lang::Bool, "Bool"),
        (Lang::String, "String"),
        (Lang::Unit, "Unit"),
    ]
    .into_iter()
    .map(|(l, n)| LangItem {
        lang: l.name().into(),
        module: "Prelude".into(),
        namespace: Namespace::Type,
        name: n.into(),
        package: None,
    })
    .collect()
}

fn named(module: &str, name: &str, args: Vec<TypeRef>) -> TypeRef {
    TypeRef::new(IrType::Named {
        module: module.into(),
        name: name.into(),
        args,
    })
}

fn int_ty() -> TypeRef {
    named("Prelude", "Int", Vec::new())
}

fn float_ty() -> TypeRef {
    named("Prelude", "Float", Vec::new())
}

fn str_ty() -> TypeRef {
    named("Prelude", "String", Vec::new())
}

fn local_arr_ty(elem: TypeRef) -> TypeRef {
    named(
        "Local.Array",
        "Array",
        vec![named("$native-region", "r", Vec::new()), elem],
    )
}

fn list_ty(elem: TypeRef) -> TypeRef {
    named("List", "List", vec![elem])
}

fn se(kind: SpecExprKind, ty: Option<TypeRef>) -> SpecExpr {
    SpecExpr {
        kind,
        span: sp(),
        ty,
        rep: ValueRep::Boxed,
    }
}

fn lit_i(v: i32) -> SpecExpr {
    se(SpecExprKind::Lit(Lit::Int(v)), Some(int_ty()))
}

fn var(name: &str) -> SpecExpr {
    se(SpecExprKind::Var(name.into()), Some(int_ty()))
}

fn local(name: &str, ty: Option<TypeRef>) -> SpecExpr {
    se(SpecExprKind::Local(name.into()), ty)
}

fn bin(op: BinOp, l: SpecExpr, r: SpecExpr) -> SpecExpr {
    se(SpecExprKind::Binary(op, Box::new(l), Box::new(r)), None)
}

fn app(func: SpecExpr, arg: SpecExpr) -> SpecExpr {
    se(
        SpecExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        },
        None,
    )
}

fn bytes_at(idx: SpecExpr, buf: &str) -> SpecExpr {
    let f = se(
        SpecExprKind::CallForeign {
            target: SymbolId("bytes_at".into()),
            module: "Bytes".into(),
            name: "bytes_at".into(),
            polymorphic: false,
            dicts: Vec::new(),
        },
        None,
    );
    app(app(f, idx), local(buf, None))
}

fn step_stmt(step: i32) -> SpecStmt {
    SpecStmt::Assign(
        "i".into(),
        bin(BinOp::Arith(Arith::Add, Num::Int), var("i"), lit_i(step)),
    )
}

fn resolve_rt(module: &str, name: &str) -> Option<(String, String)> {
    match (module, name) {
        ("Bytes", "bytes_at") => Some(("flick:rt".into(), "bytesAt".into())),
        ("Bytes", "bytes_len") => Some(("flick:rt".into(), "bytesLength".into())),
        ("Int", "bit_and") => Some(("flick:rt".into(), "bitAnd".into())),
        _ => None,
    }
}

fn make_ctx<'a>(
    zero_vars: &'a BTreeSet<String>,
    len_map: &'a BTreeMap<String, (String, DenseCollectionKind)>,
    fresh: &'a BTreeSet<String>,
    ev: &'a [OwnershipEvidence],
    lang: &'a [LangItem],
) -> DenseLoopContext<'a> {
    DenseLoopContext {
        known_zero_vars: zero_vars,
        known_len_bindings: len_map,
        fresh_exclusive_buffers: fresh,
        ownership_evidence: ev,
        current_item: Some("kernel"),
        lang,
        foreign_resolver: &resolve_rt,
    }
}

#[test]
fn proves_byte_search_utf8_ascii_and_json_delimiter_scans() {
    let lang = lang_items();
    let zeros = BTreeSet::from(["i".to_owned()]);
    let lens = BTreeMap::from([(
        "n".to_owned(),
        ("bs".to_owned(), DenseCollectionKind::Bytes),
    )]);
    let fresh = BTreeSet::new();
    let ctx = make_ctx(&zeros, &lens, &fresh, &[], &lang);
    let cond = bin(BinOp::Lt, var("i"), local("n", Some(int_ty())));

    // 1. Byte search with dynamic needle (`b == needle`)
    let pred_search = bin(
        BinOp::Eq,
        local("b", Some(int_ty())),
        local("needle", Some(int_ty())),
    );
    // 2. UTF-8 ASCII prefix scan (`b >= 128`)
    let pred_ascii = bin(BinOp::Ge, local("b", Some(int_ty())), lit_i(128));
    // 3. JSON delimiter/string scan (`b == 34 || b == 92 || b < 32`)
    let pred_json = bin(
        BinOp::Or,
        bin(
            BinOp::Or,
            bin(BinOp::Eq, local("b", Some(int_ty())), lit_i(34)),
            bin(BinOp::Eq, local("b", Some(int_ty())), lit_i(92)),
        ),
        bin(BinOp::Lt, local("b", Some(int_ty())), lit_i(32)),
    );

    for (pred, expected_preds) in [
        (pred_search, vec![BytePred::EqLocal("needle".into())]),
        (pred_ascii, vec![BytePred::GeConst(128)]),
        (
            pred_json,
            vec![
                BytePred::EqConst(34),
                BytePred::EqConst(92),
                BytePred::LtConst(32),
            ],
        ),
    ] {
        let body = se(
            SpecExprKind::Block(
                vec![
                    SpecStmt::Let {
                        pat: SpecPat::Bind("b".into()),
                        binder_reps: Vec::new(),
                        value: bytes_at(var("i"), "bs"),
                    },
                    SpecStmt::Expr(se(
                        SpecExprKind::If(
                            Box::new(pred),
                            Box::new(se(
                                SpecExprKind::LoopExit {
                                    id: "L0".into(),
                                    value: Some(Box::new(var("i"))),
                                },
                                None,
                            )),
                            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
                        ),
                        None,
                    )),
                    step_stmt(1),
                ],
                Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
            ),
            None,
        );
        let proof =
            prove_dense_while_loop(&cond, &body, Some("L0"), &ctx).expect("byte scan proves");
        assert!(proof.bounds_proven);
        assert_eq!(proof.non_aliasing, AliasingProof::ReadOnly);
        assert_eq!(proof.stride, 1);
        assert_eq!(proof.elem_kind, DenseElemKind::Byte);
        let DenseLoopKind::ByteScan(plan) = &proof.loop_kind else {
            panic!("expected ByteScan, got {:?}", proof.loop_kind);
        };
        assert_eq!(plan.predicates, expected_preds);
        assert_eq!(
            plan.exit_kind,
            ByteScanExit::BreakIndex {
                loop_id: "L0".into(),
                wrap_some: false,
            }
        );

        // Structural path stability: cloning `body` produces the exact same proof!
        let cloned_proof =
            prove_dense_while_loop(&cond, &body.clone(), Some("L0"), &ctx).expect("cloned proof");
        assert_eq!(proof, cloned_proof);
    }
}

#[test]
fn proves_two_buffer_transform_with_runtime_guard_and_ownership_evidence_disjointness() {
    let lang = lang_items();
    let owner = StorageOwner::Local("r".into());
    let arr_ty = local_arr_ty(int_ty());
    let load_op = StorageOp::ArrayLoad {
        owner: owner.clone(),
    };
    let store_op = StorageOp::ArrayStore { owner };
    let mut load_ev = MemoryEvidence::access(&load_op).expect("access");
    load_ev.required.push(MemoryProperty::Alignment(16));
    let mut store_ev = MemoryEvidence::access(&store_op).expect("access");
    store_ev.required.push(MemoryProperty::Alignment(16));

    let load = se(
        SpecExprKind::Storage(
            load_op,
            vec![local("src", Some(arr_ty.clone())), var("i")],
            Some(Box::new(load_ev)),
        ),
        Some(int_ty()),
    );
    let calc = bin(
        BinOp::Arith(Arith::Add, Num::Int),
        bin(BinOp::Arith(Arith::Mul, Num::Int), load, lit_i(3)),
        lit_i(7),
    );
    let store = se(
        SpecExprKind::Storage(
            store_op,
            vec![local("dst", Some(arr_ty)), var("i"), calc],
            Some(Box::new(store_ev)),
        ),
        None,
    );
    let body = se(
        SpecExprKind::Block(
            vec![SpecStmt::Expr(store), step_stmt(1)],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    let cond = bin(BinOp::Lt, var("i"), local("n", Some(int_ty())));

    let zeros = BTreeSet::from(["i".to_owned()]);
    let lens = BTreeMap::from([(
        "n".to_owned(),
        ("src".to_owned(), DenseCollectionKind::LocalArray),
    )]);
    let empty = BTreeSet::new();

    // Without ownership evidence: requires runtime overlap & dst-len guard, still records 16B alignment!
    let ctx_guarded = make_ctx(&zeros, &lens, &empty, &[], &lang);
    let p_guarded = prove_dense_while_loop(&cond, &body, None, &ctx_guarded).expect("proves");
    assert_eq!(p_guarded.non_aliasing, AliasingProof::RequiresRuntimeGuard);
    assert_eq!(p_guarded.alignment_known, Some(16));
    assert!(!p_guarded.bounds_proven);
    assert!(p_guarded.needs_runtime_guard());
    assert_eq!(p_guarded.loop_kind, DenseLoopKind::Transform);

    // With validated OwnershipEvidence certifying `dst` as ExclusiveAllocation: statically disjoint!
    let ev = vec![OwnershipEvidence {
        version: OWNERSHIP_EVIDENCE_VERSION,
        item: "kernel".into(),
        fact: OwnershipFact::ExclusiveAllocation {
            path: SubobjectPath::root(),
        },
        site: OwnershipSite::AggregateSlot {
            binding: "dst".into(),
        },
        required_capability: None,
    }];
    let ctx_owned = make_ctx(&zeros, &lens, &empty, &ev, &lang);
    let p_owned = prove_dense_while_loop(&cond, &body, None, &ctx_owned).expect("proves disjoint");
    assert_eq!(p_owned.non_aliasing, AliasingProof::ProvenDisjoint);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "exercises all 10 proof-premise mutation refusal cases in one fixture setup"
)]
fn negative_proof_premise_mutations_record_exact_skip_reasons() {
    let lang = lang_items();
    let owner = StorageOwner::Local("r".into());
    let arr_ty = local_arr_ty(int_ty());
    let flt_arr_ty = local_arr_ty(float_ty());
    let str_arr_ty = local_arr_ty(str_ty());
    let zeros = BTreeSet::from(["i".to_owned()]);
    let lens = BTreeMap::new();
    let fresh = BTreeSet::new();
    let ctx = make_ctx(&zeros, &lens, &fresh, &[], &lang);
    let cond = bin(BinOp::Lt, var("i"), local("n", Some(int_ty())));

    let load_i = se(
        SpecExprKind::Storage(
            StorageOp::ArrayLoad {
                owner: owner.clone(),
            },
            vec![local("a", Some(arr_ty.clone())), var("i")],
            None,
        ),
        Some(int_ty()),
    );

    // 1. Non-unit stride (`i = i + 2`)
    let non_unit = se(
        SpecExprKind::Block(
            vec![
                SpecStmt::Assign(
                    "acc".into(),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Int),
                        var("acc"),
                        load_i.clone(),
                    ),
                ),
                step_stmt(2),
            ],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    assert_eq!(
        prove_dense_while_loop(&cond, &non_unit, None, &ctx),
        Err(DenseLoopSkipReason::NonUnitStride {
            index_var: "i".into()
        })
    );

    // 2. Mutated index inside body (extra assignment to `i`)
    let double_step = se(
        SpecExprKind::Block(
            vec![step_stmt(1), step_stmt(1)],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    assert_eq!(
        prove_dense_while_loop(&cond, &double_step, None, &ctx),
        Err(DenseLoopSkipReason::MutatedIndexInBody {
            index_var: "i".into()
        })
    );

    // 3. Mutated bound variable (`n = n - 1`)
    let mut_bound = se(
        SpecExprKind::Block(
            vec![
                SpecStmt::Assign(
                    "n".into(),
                    bin(
                        BinOp::Arith(Arith::Sub, Num::Int),
                        local("n", Some(int_ty())),
                        lit_i(1),
                    ),
                ),
                step_stmt(1),
            ],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    assert_eq!(
        prove_dense_while_loop(&cond, &mut_bound, None, &ctx),
        Err(DenseLoopSkipReason::MutatedBoundOrBuffer { name: "n".into() })
    );

    // 4. Floating-point reduction (`sum = sum + arr[i]`) preserves IEEE 754 order by refusing!
    let load_f = se(
        SpecExprKind::Storage(
            StorageOp::ArrayLoad {
                owner: owner.clone(),
            },
            vec![local("af", Some(flt_arr_ty)), var("i")],
            None,
        ),
        Some(float_ty()),
    );
    let fp_reduce = se(
        SpecExprKind::Block(
            vec![
                SpecStmt::Assign(
                    "sum".into(),
                    bin(
                        BinOp::Arith(Arith::Add, Num::Float),
                        se(SpecExprKind::Var("sum".into()), Some(float_ty())),
                        load_f,
                    ),
                ),
                step_stmt(1),
            ],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    assert_eq!(
        prove_dense_while_loop(&cond, &fp_reduce, None, &ctx),
        Err(DenseLoopSkipReason::FloatingPointReductionOrder {
            acc_var: "sum".into()
        })
    );

    // 5. Trapping / division op (`a[i] / d`)
    let div_body = se(
        SpecExprKind::Block(
            vec![
                SpecStmt::Assign(
                    "acc".into(),
                    bin(
                        BinOp::Arith(Arith::Div, Num::Int),
                        load_i,
                        local("d", Some(int_ty())),
                    ),
                ),
                step_stmt(1),
            ],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    assert!(matches!(
        prove_dense_while_loop(&cond, &div_body, None, &ctx),
        Err(DenseLoopSkipReason::TrappingOrSideEffectingOp { .. })
    ));

    // 6. Effect `Perform` inside body
    let eff_body = se(
        SpecExprKind::Block(
            vec![
                SpecStmt::Expr(se(
                    SpecExprKind::Perform {
                        effect: "IO".into(),
                        op: "tick".into(),
                        stages: vec![Stage::Runtime],
                        dicts: Vec::new(),
                    },
                    None,
                )),
                step_stmt(1),
            ],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    assert_eq!(
        prove_dense_while_loop(&cond, &eff_body, None, &ctx),
        Err(DenseLoopSkipReason::EffectfulOrSuspending)
    );

    // 7. Offset index `a[i + 1]` fails bounds proof
    let bad_idx = se(
        SpecExprKind::Block(
            vec![
                SpecStmt::Expr(se(
                    SpecExprKind::Storage(
                        StorageOp::ArrayLoad {
                            owner: owner.clone(),
                        },
                        vec![
                            local("a", Some(arr_ty)),
                            bin(BinOp::Arith(Arith::Add, Num::Int), var("i"), lit_i(1)),
                        ],
                        None,
                    ),
                    Some(int_ty()),
                )),
                step_stmt(1),
            ],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    assert_eq!(
        prove_dense_while_loop(&cond, &bad_idx, None, &ctx),
        Err(DenseLoopSkipReason::UnprovenBounds { buffer: "a".into() })
    );

    // 8. Boxed element (`Local.Array String`)
    let boxed_body = se(
        SpecExprKind::Block(
            vec![
                SpecStmt::Expr(se(
                    SpecExprKind::Storage(
                        StorageOp::ArrayLoad { owner },
                        vec![local("as", Some(str_arr_ty)), var("i")],
                        None,
                    ),
                    Some(str_ty()),
                )),
                step_stmt(1),
            ],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    assert_eq!(
        prove_dense_while_loop(&cond, &boxed_body, None, &ctx),
        Err(DenseLoopSkipReason::BoxedOrUnsupportedElement {
            buffer: "as".into()
        })
    );

    // 9. Oversized body (> MAX_DENSE_LOOP_NODES)
    let mut big_stmts = Vec::new();
    for k in 0..MAX_DENSE_LOOP_NODES {
        big_stmts.push(SpecStmt::Let {
            pat: SpecPat::Bind(format!("t{k}")),
            binder_reps: Vec::new(),
            value: lit_i(0),
        });
    }
    let big_body = se(
        SpecExprKind::Block(big_stmts, Box::new(se(SpecExprKind::Lit(Lit::Unit), None))),
        None,
    );
    assert!(matches!(
        prove_dense_while_loop(&cond, &big_body, None, &ctx),
        Err(DenseLoopSkipReason::BodyTooLarge { .. })
    ));

    // 10. Flat List `Each` proves cleanly while boxed `List String` declines.
    let each_body = se(
        SpecExprKind::Block(
            vec![SpecStmt::Assign(
                "acc".into(),
                bin(
                    BinOp::Arith(Arith::Add, Num::Int),
                    var("acc"),
                    local("x", Some(int_ty())),
                ),
            )],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    let flat_each =
        prove_dense_each_loop(&local("xs", Some(list_ty(int_ty()))), "x", &each_body, &ctx)
            .expect("flat list each proves");
    assert!(flat_each.bounds_proven);
    assert_eq!(flat_each.loop_kind, DenseLoopKind::IntReduction);

    assert_eq!(
        prove_dense_each_loop(&local("ss", Some(list_ty(str_ty()))), "x", &each_body, &ctx),
        Err(DenseLoopSkipReason::BoxedOrUnsupportedElement {
            buffer: "ss".into()
        })
    );

    // 11. Non-byte-scan `i < len && !done` refuses.
    let sc = bin(
        BinOp::And,
        cond,
        se(SpecExprKind::Not(Box::new(var("done"))), None),
    );
    let sb = se(
        SpecExprKind::Block(
            vec![
                SpecStmt::Expr(se(
                    SpecExprKind::Storage(
                        StorageOp::ArrayLoad {
                            owner: StorageOwner::Local("r".into()),
                        },
                        vec![local("a", Some(local_arr_ty(int_ty()))), var("i")],
                        None,
                    ),
                    Some(int_ty()),
                )),
                step_stmt(1),
            ],
            Box::new(se(SpecExprKind::Lit(Lit::Unit), None)),
        ),
        None,
    );
    assert_eq!(
        prove_dense_while_loop(&sc, &sb, None, &ctx),
        Err(DenseLoopSkipReason::UnsupportedEarlyExit)
    );
}
