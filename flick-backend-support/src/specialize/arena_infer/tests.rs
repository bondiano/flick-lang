//! Unit tests for conservative bounded-arena escape inference (`#2564`).

use std::collections::BTreeMap;

use flick_ir::{Arith, BinOp, Constructor, FileId, IrType, Lit, Num, Rep, Span, Stage, TypeRef};

use super::{ArenaAllocKind, ArenaConfig, ArenaScopeKind, ArenaSkipReason, infer_arenas};
use crate::specialize::{
    DefMode, SpecArm, SpecExpr, SpecExprKind, SpecParam, SpecPat, SpecStmt, SpecializeStats,
    SpecializedDef, SpecializedProgram, SymbolId, ValueRep,
};

fn sp() -> Span {
    Span::new(FileId::new(0), 0, 1)
}

fn int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Int".into(),
        args: Vec::new(),
    })
}

fn bool_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "Bool".into(),
        args: Vec::new(),
    })
}

fn str_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "String".into(),
        args: Vec::new(),
    })
}

fn node_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Parser".into(),
        name: "Node".into(),
        args: Vec::new(),
    })
}

fn list_int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".into(),
        name: "List".into(),
        args: vec![int_ty()],
    })
}

fn se(kind: SpecExprKind, ty: TypeRef) -> SpecExpr {
    SpecExpr::unboxed(kind, sp(), Some(ty))
}

fn local(name: &str, ty: TypeRef) -> SpecExpr {
    se(SpecExprKind::Local(name.into()), ty)
}

fn int_lit(n: i32) -> SpecExpr {
    se(SpecExprKind::Lit(Lit::Int(n)), int_ty())
}

fn str_lit(s: &str) -> SpecExpr {
    se(SpecExprKind::Lit(Lit::String(s.into())), str_ty())
}

fn concat_lit(a: &str, b: &str) -> SpecExpr {
    se(
        SpecExprKind::Binary(BinOp::Concat, Box::new(str_lit(a)), Box::new(str_lit(b))),
        str_ty(),
    )
}

fn app(func: SpecExpr, arg: SpecExpr, ret: TypeRef) -> SpecExpr {
    se(
        SpecExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        },
        ret,
    )
}

fn foreign_call(module: &str, name: &str, args: Vec<SpecExpr>, ret: &TypeRef) -> SpecExpr {
    let mut cur = se(
        SpecExprKind::CallForeign {
            target: SymbolId(format!("{module}.{name}")),
            module: module.into(),
            name: name.into(),
            polymorphic: false,
            dicts: Vec::new(),
        },
        ret.clone(),
    );
    for a in args {
        cur = app(cur, a, ret.clone());
    }
    cur
}

fn param(name: &str, ty: &TypeRef) -> SpecParam {
    SpecParam {
        #[cfg(feature = "perceus")]
        boxed_ty: None,
        pat: SpecPat::Bind(name.into()),
        stage: Stage::Pure,
        rep: ValueRep::Unboxed(ty.clone()),
        binder_reps: vec![(name.into(), ValueRep::Unboxed(ty.clone()))],
    }
}

fn let_bind(name: &str, ty: &TypeRef, value: SpecExpr) -> SpecStmt {
    SpecStmt::Let {
        pat: SpecPat::Bind(name.into()),
        binder_reps: vec![(name.into(), ValueRep::Unboxed(ty.clone()))],
        value,
    }
}

fn mk_node(val: SpecExpr, text: SpecExpr) -> SpecExpr {
    let ctor = Constructor {
        module: "Parser".into(),
        ty: "Node".into(),
        name: "Leaf".into(),
        arity: 2,
        rep: Rep::Tagged,
        dicts: 0,
        fields: vec![int_ty(), str_ty()],
        type_args: Vec::new(),
    };
    let head = se(
        SpecExprKind::Construct {
            ctor,
            boxed: false,
            dicts: Vec::new(),
        },
        node_ty(),
    );
    app(app(head, val, node_ty()), text, node_ty())
}

fn make_program(defs: Vec<(&str, SpecExpr, TypeRef)>) -> SpecializedProgram {
    let mut definitions = BTreeMap::new();
    let mut roots = BTreeMap::new();
    for (name, body, ty) in defs {
        let sym = SymbolId(format!("Test.{name}"));
        roots.insert(("Test".into(), name.into()), sym.clone());
        definitions.insert(
            sym.clone(),
            SpecializedDef {
                symbol: sym,
                source: ("Test".into(), name.into()),
                mode: DefMode::Specialized,
                direct_method: None,
                type_args: Vec::new(),
                runtime_dicts: Vec::new(),
                ty: Some(ty.clone()),
                inline: None,
                optimize: None,
                rep: ValueRep::Unboxed(ty),
                ownership: None,
                span: sp(),
                body,
            },
        );
    }
    SpecializedProgram {
        roots,
        definitions,
        constructors: BTreeMap::new(),
        instances: BTreeMap::new(),
        foreigns: BTreeMap::new(),
        layouts: BTreeMap::new(),
        stats: SpecializeStats::default(),
        diagnostics: Vec::new(),
    }
}

#[test]
fn pure_scalar_function_fast_bails_out() {
    let body = se(
        SpecExprKind::Lambda {
            params: vec![param("x", &int_ty())],
            body: Box::new(se(
                SpecExprKind::Binary(
                    BinOp::Arith(Arith::Add, Num::Int),
                    Box::new(local("x", int_ty())),
                    Box::new(int_lit(1)),
                ),
                int_ty(),
            )),
        },
        int_ty(),
    );
    let prog = make_program(vec![("scalar_inc", body, int_ty())]);
    let (plan, report) = infer_arenas(&prog, &ArenaConfig::default());
    assert_eq!(report.fast_skipped_functions, 1);
    assert_eq!(report.analyzed_functions, 0);
    assert!(plan.functions.is_empty());
}

#[test]
fn non_escaping_group_admits_function_arena_and_tracks_mixed_child() {
    let body = se(
        SpecExprKind::Lambda {
            params: vec![param("caller_str", &str_ty())],
            body: Box::new(se(
                SpecExprKind::Block(
                    vec![
                        let_bind("tmp_s", &str_ty(), concat_lit("a", "b")),
                        let_bind(
                            "n1",
                            &node_ty(),
                            mk_node(int_lit(1), local("tmp_s", str_ty())),
                        ),
                        let_bind(
                            "n2",
                            &node_ty(),
                            mk_node(int_lit(2), local("caller_str", str_ty())),
                        ),
                    ],
                    Box::new(foreign_call(
                        "String",
                        "length",
                        vec![local("tmp_s", str_ty())],
                        &int_ty(),
                    )),
                ),
                int_ty(),
            )),
        },
        int_ty(),
    );
    let prog = make_program(vec![("parse_req", body, int_ty())]);
    let (plan, report) = infer_arenas(&prog, &ArenaConfig::default());

    assert_eq!(report.admitted_functions, 1);
    assert_eq!(report.admitted_allocs, 3);
    assert_eq!(report.mixed_finalizable_allocs, 1);
    assert!(report.omitted_rc_ops >= 3);
    let fn_plan = plan
        .for_fn(&SymbolId("Test.parse_req".into()))
        .expect("plan");
    assert_eq!(fn_plan.scopes.len(), 1);
    assert_eq!(fn_plan.scopes[0].kind, ArenaScopeKind::Function);
    assert_eq!(fn_plan.scopes[0].finalizable_nodes.len(), 1);

    let (_, report_no_mixed) =
        infer_arenas(&prog, &ArenaConfig::default().with_mixed_rc_children(false));
    assert_eq!(
        report_no_mixed
            .skipped
            .get(&ArenaSkipReason::MixedChildNotFinalizable),
        Some(&1)
    );
}

#[test]
fn single_alloc_function_declines_below_cost_threshold_while_loop_admits() {
    let single_body = se(
        SpecExprKind::Lambda {
            params: vec![param("n", &int_ty())],
            body: Box::new(se(
                SpecExprKind::Block(
                    vec![let_bind("s", &str_ty(), concat_lit("a", "b"))],
                    Box::new(foreign_call(
                        "String",
                        "length",
                        vec![local("s", str_ty())],
                        &int_ty(),
                    )),
                ),
                int_ty(),
            )),
        },
        int_ty(),
    );
    let loop_body = se(
        SpecExprKind::Lambda {
            params: vec![param("n", &int_ty())],
            body: Box::new(se(
                SpecExprKind::Loop {
                    condition: Box::new(se(SpecExprKind::Lit(Lit::Bool(false)), bool_ty())),
                    body: Box::new(se(
                        SpecExprKind::Block(
                            vec![let_bind("s", &str_ty(), concat_lit("req:", "body"))],
                            Box::new(foreign_call(
                                "String",
                                "length",
                                vec![local("s", str_ty())],
                                &int_ty(),
                            )),
                        ),
                        int_ty(),
                    )),
                },
                int_ty(),
            )),
        },
        int_ty(),
    );
    let prog = make_program(vec![
        ("single_fn", single_body, int_ty()),
        ("loop_fn", loop_body, int_ty()),
    ]);
    let (plan, report) = infer_arenas(&prog, &ArenaConfig::default());
    assert!(plan.for_fn(&SymbolId("Test.single_fn".into())).is_none());
    assert_eq!(
        report.skipped.get(&ArenaSkipReason::BelowCostThreshold),
        Some(&1)
    );
    let lp = plan
        .for_fn(&SymbolId("Test.loop_fn".into()))
        .expect("loop plan");
    assert_eq!(lp.scopes.len(), 1);
    assert!(matches!(
        lp.scopes[0].kind,
        ArenaScopeKind::LoopIteration { .. }
    ));
}

#[test]
fn small_slice_of_large_arena_input_promotes_slice_and_keeps_large_input_in_arena() {
    let body = se(
        SpecExprKind::Lambda {
            params: vec![param("k", &int_ty())],
            body: Box::new(se(
                SpecExprKind::Block(
                    vec![
                        let_bind(
                            "big",
                            &str_ty(),
                            concat_lit("large-request-payload", "-end"),
                        ),
                        let_bind(
                            "ast",
                            &node_ty(),
                            mk_node(local("k", int_ty()), local("big", str_ty())),
                        ),
                    ],
                    Box::new(foreign_call(
                        "String",
                        "slice",
                        vec![local("big", str_ty()), int_lit(0), int_lit(4)],
                        &str_ty(),
                    )),
                ),
                str_ty(),
            )),
        },
        str_ty(),
    );
    let prog = make_program(vec![("extract_token", body, str_ty())]);
    let (plan, report) = infer_arenas(&prog, &ArenaConfig::default());

    assert_eq!(report.admitted_functions, 1);
    assert_eq!(report.admitted_allocs, 2);
    assert_eq!(report.slice_promotions, 1);
    assert_eq!(
        report.skipped.get(&ArenaSkipReason::EscapesReturn),
        Some(&1)
    );
    let fn_plan = plan
        .for_fn(&SymbolId("Test.extract_token".into()))
        .expect("plan");
    assert_eq!(fn_plan.scopes[0].alloc_nodes.len(), 2);
}

#[test]
fn escape_reasons_decline_slice_capture_and_foreign() {
    let list_esc = se(
        SpecExprKind::Block(
            vec![let_bind(
                "xs",
                &list_int_ty(),
                se(
                    SpecExprKind::List(vec![int_lit(1), int_lit(2)]),
                    list_int_ty(),
                ),
            )],
            Box::new(se(
                SpecExprKind::Match(
                    Box::new(local("xs", list_int_ty())),
                    vec![SpecArm {
                        pat: SpecPat::List(
                            vec![SpecPat::Wild],
                            Some(Box::new(SpecPat::Bind("rest".into()))),
                        ),
                        binder_reps: vec![("rest".into(), ValueRep::Unboxed(list_int_ty()))],
                        guard: None,
                        body: local("rest", list_int_ty()),
                    }],
                ),
                list_int_ty(),
            )),
        ),
        list_int_ty(),
    );
    let cap_esc = se(
        SpecExprKind::Block(
            vec![let_bind("s", &str_ty(), concat_lit("a", "b"))],
            Box::new(se(
                SpecExprKind::Lambda {
                    params: vec![param("x", &int_ty())],
                    body: Box::new(foreign_call(
                        "String",
                        "length",
                        vec![local("s", str_ty())],
                        &int_ty(),
                    )),
                },
                int_ty(),
            )),
        ),
        int_ty(),
    );
    let foreign_esc = se(
        SpecExprKind::Block(
            vec![let_bind("s", &str_ty(), concat_lit("a", "b"))],
            Box::new(foreign_call(
                "ExternalC",
                "store_global",
                vec![local("s", str_ty())],
                &int_ty(),
            )),
        ),
        int_ty(),
    );

    let prog = make_program(vec![
        ("list_esc", list_esc, list_int_ty()),
        ("cap_esc", cap_esc, int_ty()),
        ("foreign_esc", foreign_esc, int_ty()),
    ]);
    let (plan, report) = infer_arenas(&prog, &ArenaConfig::default());
    assert!(plan.functions.is_empty());
    assert_eq!(report.skipped.get(&ArenaSkipReason::EscapesSlice), Some(&1));
    assert_eq!(
        report.skipped.get(&ArenaSkipReason::EscapesCapture),
        Some(&1)
    );
    assert_eq!(
        report.skipped.get(&ArenaSkipReason::EscapesForeign),
        Some(&1)
    );
    assert!(report.sites.iter().any(|s| {
        s.kind == ArenaAllocKind::List && s.skip_reason == Some(ArenaSkipReason::EscapesSlice)
    }));
}

#[test]
fn escape_reasons_decline_unbounded_loop_effectful_and_branch_alias() {
    let loop_var_esc = se(
        SpecExprKind::Block(
            vec![
                SpecStmt::Var {
                    name: "acc".into(),
                    rep: ValueRep::Unboxed(str_ty()),
                    value: str_lit(""),
                },
                SpecStmt::Expr(se(
                    SpecExprKind::Loop {
                        condition: Box::new(se(SpecExprKind::Lit(Lit::Bool(false)), bool_ty())),
                        body: Box::new(se(
                            SpecExprKind::Block(
                                vec![SpecStmt::Assign("acc".into(), concat_lit("x", "y"))],
                                Box::new(int_lit(0)),
                            ),
                            int_ty(),
                        )),
                    },
                    int_ty(),
                )),
            ],
            Box::new(int_lit(0)),
        ),
        int_ty(),
    );
    let eff_esc = se(
        SpecExprKind::Block(
            vec![
                let_bind("s", &str_ty(), concat_lit("a", "b")),
                SpecStmt::Expr(se(
                    SpecExprKind::Perform {
                        effect: "Tick".into(),
                        op: "bump".into(),
                        stages: Vec::new(),
                        dicts: Vec::new(),
                    },
                    int_ty(),
                )),
            ],
            Box::new(int_lit(0)),
        ),
        int_ty(),
    );
    // Branching alias: `let chosen = if cond { a } else { b }; chosen` must mark both `a` and `b` escaping.
    let branch_alias_esc = se(
        SpecExprKind::Lambda {
            params: vec![param("cond", &bool_ty())],
            body: Box::new(se(
                SpecExprKind::Block(
                    vec![
                        let_bind("a", &str_ty(), concat_lit("left", "1")),
                        let_bind("b", &str_ty(), concat_lit("right", "2")),
                        let_bind(
                            "chosen",
                            &str_ty(),
                            se(
                                SpecExprKind::If(
                                    Box::new(local("cond", bool_ty())),
                                    Box::new(local("a", str_ty())),
                                    Box::new(local("b", str_ty())),
                                ),
                                str_ty(),
                            ),
                        ),
                    ],
                    Box::new(local("chosen", str_ty())),
                ),
                str_ty(),
            )),
        },
        str_ty(),
    );

    let prog = make_program(vec![
        ("loop_var_esc", loop_var_esc, int_ty()),
        ("eff_esc", eff_esc, int_ty()),
        ("branch_alias_esc", branch_alias_esc, str_ty()),
    ]);
    let (plan, report) = infer_arenas(&prog, &ArenaConfig::default());
    assert!(plan.functions.is_empty());
    assert_eq!(
        report.skipped.get(&ArenaSkipReason::UnboundedGrowth),
        Some(&1)
    );
    assert_eq!(
        report.skipped.get(&ArenaSkipReason::SuspendingOrEffectful),
        Some(&1)
    );
    assert_eq!(
        report.skipped.get(&ArenaSkipReason::EscapesReturn),
        Some(&2)
    );
}
