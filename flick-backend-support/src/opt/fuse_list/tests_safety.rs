//! Soundness, shadowing, and structured `FusionSkipReason` unit tests for `#2561`.

use super::tests::{app, bool_ty, global, int_lit, int_ty, lam1, list_int_ty, local, span};
use super::tests_pipelines::{
    add_lam, bin_i, bytes_ty, extended_lang_table, lt_lam, mul2_lam, seq_int_ty, slice_int_ty,
    sync_app,
};
use super::{FuseMode, FusionReport, FusionSkipReason, PipelineProducerKind, fuse_with_report};
use crate::Known;
use crate::ir::{Arith, BinOp, Expr, ExprKind, Lit, Num, Param, Pat, Stage, Stmt};

#[test]
fn records_skip_reasons_for_mutation_aliasing_and_partial_callbacks() {
    let table = extended_lang_table();
    let known = Known::of(&table);
    let mut fresh = 0;
    let mut rep = FusionReport::default();

    // 1. VisibleMutation: callback assigns outer var
    let mut_cb = lam1(
        "x",
        Expr::new(
            ExprKind::Block(
                vec![Stmt::Assign("outer".to_owned(), int_lit(1))],
                Box::new(local("x", Some(int_ty()))),
            ),
            span(),
        ),
    );
    let mut e_mut = app(
        app(
            app(global("List.Core", "fold_left"), add_lam(), None),
            int_lit(0),
            None,
        ),
        app(
            app(global("List", "map"), mut_cb, None),
            local("xs", Some(list_int_ty())),
            Some(list_int_ty()),
        ),
        Some(int_ty()),
    );
    assert!(!fuse_with_report(
        &mut e_mut,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(rep.reason_count(FusionSkipReason::VisibleMutation), 1);

    // 2. AliasedMutableView: intervening OwnedArray.slice_set between snapshot and fold
    let mut e_alias = Expr::new(
        ExprKind::Block(
            vec![
                Stmt::Let {
                    pat: Pat::Bind("snap".to_owned()),
                    binder_types: Vec::new(),
                    value: sync_app(
                        global("OwnedArray", "slice_to_list"),
                        local("sl", Some(slice_int_ty())),
                        Some(list_int_ty()),
                    ),
                },
                Stmt::Expr(sync_app(
                    app(
                        app(
                            global("OwnedArray", "slice_set"),
                            local("sl", Some(slice_int_ty())),
                            None,
                        ),
                        int_lit(0),
                        None,
                    ),
                    int_lit(99),
                    None,
                )),
            ],
            Box::new(app(
                app(
                    app(global("List.Core", "fold_left"), add_lam(), None),
                    int_lit(0),
                    None,
                ),
                local("snap", Some(list_int_ty())),
                Some(int_ty()),
            )),
        ),
        span(),
    );
    assert!(!fuse_with_report(
        &mut e_alias,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(rep.reason_count(FusionSkipReason::AliasedMutableView), 1);
    assert_eq!(rep.to_json()["by_skip_reason"]["aliased_mutable_view"], 1);
}

#[test]
fn records_skip_reasons_for_partial_order_effects_and_cleanup() {
    let table = extended_lang_table();
    let known = Known::of(&table);
    let mut fresh = 0;
    let mut rep = FusionReport::default();

    // 3. NonTotalCallback: partial map before short-circuit List.take_while
    let partial_cb = lam1(
        "x",
        app(
            app(global("Int", "unsafe_div"), int_lit(10), None),
            local("x", Some(int_ty())),
            Some(int_ty()),
        ),
    );
    let mut e_nt = app(
        app(global("List.Slice", "take_while"), lt_lam(5), None),
        app(
            app(global("List", "map"), partial_cb.clone(), None),
            local("xs", Some(list_int_ty())),
            Some(list_int_ty()),
        ),
        Some(list_int_ty()),
    );
    assert!(!fuse_with_report(
        &mut e_nt,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(rep.reason_count(FusionSkipReason::NonTotalCallback), 1);

    // 4. ChangedFailureOrder: two partial stages
    let mut e_order = app(
        app(global("List", "map"), partial_cb.clone(), None),
        app(
            app(global("List", "map"), partial_cb, None),
            local("xs", Some(list_int_ty())),
            Some(list_int_ty()),
        ),
        Some(list_int_ty()),
    );
    assert!(!fuse_with_report(
        &mut e_order,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(rep.reason_count(FusionSkipReason::ChangedFailureOrder), 1);

    // 5. UnresolvedEffect: effectful Seq.each
    let mut e_eff = Expr::new(
        ExprKind::App {
            func: Box::new(app(global("Seq", "each"), mul2_lam(), None)),
            arg: Box::new(local("s", Some(seq_int_ty()))),
            stage: Stage::Runtime,
            arg_first: false,
        },
        span(),
    );
    assert!(!fuse_with_report(
        &mut e_eff,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(rep.reason_count(FusionSkipReason::UnresolvedEffect), 1);

    // 6. IteratorCleanupProtocol: opaque Seq local
    let mut e_clean = app(
        app(
            app(global("Seq", "fold_pure"), add_lam(), None),
            int_lit(0),
            None,
        ),
        local("opaque_seq", Some(seq_int_ty())),
        Some(int_ty()),
    );
    assert!(!fuse_with_report(
        &mut e_clean,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(
        rep.reason_count(FusionSkipReason::IteratorCleanupProtocol),
        1
    );
    assert_eq!(
        rep.to_json()["by_skip_reason"]["iterator_cleanup_protocol"],
        1
    );
}

#[test]
fn records_skip_reasons_for_materialization_and_duplication() {
    let table = extended_lang_table();
    let known = Known::of(&table);
    let mut fresh = 0;
    let mut rep = FusionReport::default();

    // 7. MultiConsumerMaterialized: escaping shared Bytes.to_list
    let mut e_multi = Expr::new(
        ExprKind::Block(
            vec![Stmt::Let {
                pat: Pat::Bind("xs".to_owned()),
                binder_types: Vec::new(),
                value: app(
                    global("Bytes", "to_list"),
                    local("bs", Some(bytes_ty())),
                    Some(list_int_ty()),
                ),
            }],
            Box::new(Expr::new(
                ExprKind::Tuple(vec![
                    app(
                        global("List.Core", "length"),
                        local("xs", Some(list_int_ty())),
                        Some(int_ty()),
                    ),
                    local("xs", Some(list_int_ty())),
                ]),
                span(),
            )),
        ),
        span(),
    );
    assert!(!fuse_with_report(
        &mut e_multi,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(
        rep.reason_count(FusionSkipReason::MultiConsumerMaterialized),
        1
    );

    // 8. UnboundedCodeDuplication: multi-yield Generate with large step
    let mut big_expr = local("x", Some(int_ty()));
    for _ in 0..80 {
        big_expr = bin_i(
            BinOp::Arith(Arith::Add, Num::Int),
            big_expr,
            int_lit(1),
            Some(int_ty()),
        );
    }
    let gen_two_yields = Expr::new(
        ExprKind::Generate {
            strict: true,
            sync: false,
            limit: None,
            body: Box::new(Expr::new(
                ExprKind::If(
                    Box::new(Expr::new(ExprKind::Lit(Lit::Bool(true)), span())),
                    Box::new(Expr::new(ExprKind::Yield(Box::new(int_lit(1))), span())),
                    Box::new(Expr::new(ExprKind::Yield(Box::new(int_lit(2))), span())),
                ),
                span(),
            )),
        },
        span(),
    );
    let mut e_dup = app(
        app(global("List", "map"), lam1("x", big_expr), None),
        gen_two_yields,
        Some(list_int_ty()),
    );
    assert!(!fuse_with_report(
        &mut e_dup,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(
        rep.reason_count(FusionSkipReason::UnboundedCodeDuplication),
        1
    );
}

#[test]
fn records_skip_reasons_for_mode_stages_and_arg_order() {
    let table = extended_lang_table();
    let known = Known::of(&table);
    let mut fresh = 0;
    let mut rep = FusionReport::default();

    // 9. DeferredByMode: static Bytes in DeferKnownLists
    let static_bs = app(
        global("Bytes", "encode_utf8"),
        Expr::new(ExprKind::Lit(Lit::String("abc".to_owned())), span()),
        Some(bytes_ty()),
    );
    let mut e_def = app(
        global("List.Core", "length"),
        app(global("Bytes", "to_list"), static_bs, Some(list_int_ty())),
        Some(int_ty()),
    );
    assert!(!fuse_with_report(
        &mut e_def,
        &mut fresh,
        &known,
        FuseMode::DeferKnownLists,
        Some(&mut rep)
    ));
    assert_eq!(rep.reason_count(FusionSkipReason::DeferredByMode), 1);

    // 10. InsufficientStages: Seq.from without short-circuit
    let mut e_ins = app(
        app(
            app(global("Seq", "fold_pure"), add_lam(), None),
            int_lit(0),
            None,
        ),
        app(global("Seq", "from"), int_lit(0), Some(seq_int_ty())),
        Some(int_ty()),
    );
    assert!(!fuse_with_report(
        &mut e_ins,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(rep.reason_count(FusionSkipReason::InsufficientStages), 1);

    // 11. ArgumentEvaluationOrder: piped arg_first with non-droppable callback
    let mut e_arg = Expr::with_ty(
        ExprKind::App {
            func: Box::new(app(
                global("List", "map"),
                app(global("User", "make_fn"), int_lit(1), None),
                None,
            )),
            arg: Box::new(local("xs", Some(list_int_ty()))),
            stage: Stage::Pure,
            arg_first: true,
        },
        span(),
        Some(list_int_ty()),
    );
    assert!(!fuse_with_report(
        &mut e_arg,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(
        rep.reason_count(FusionSkipReason::ArgumentEvaluationOrder),
        1
    );

    let json = rep.to_json();
    assert_eq!(json["fused_count"], 0);
    assert!(json["skipped_count"].as_u64().unwrap_or(0) >= 3);
}

#[test]
fn respects_stdlib_shadowing_and_refutable_callback_patterns() {
    let table = extended_lang_table();
    let shadowed = Known::of_program(&table, &["Bytes"]);
    let mut fresh = 0;
    let mut e_shadow = app(
        global("List.Core", "length"),
        app(
            global("Bytes", "to_list"),
            local("bs", Some(bytes_ty())),
            Some(list_int_ty()),
        ),
        Some(int_ty()),
    );
    let mut rep = FusionReport::default();
    assert!(!fuse_with_report(
        &mut e_shadow,
        &mut fresh,
        &shadowed,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(rep.fused_count, 0);
    assert!(
        rep.decisions
            .iter()
            .all(|d| d.producer != PipelineProducerKind::Bytes)
    );

    let known = Known::of(&table);
    let refut_cb = Expr::new(
        ExprKind::Lambda {
            params: vec![Param {
                pat: Pat::Lit(Lit::Int(0)),
                stage: Stage::Pure,
                ty: Some(int_ty()),
                binder_types: Vec::new(),
            }],
            body: Box::new(int_lit(1)),
        },
        span(),
    );
    let mut e_refut = app(
        app(global("List.Core", "any"), lt_lam(2), None),
        app(
            app(global("List", "map"), refut_cb, None),
            local("xs", Some(list_int_ty())),
            Some(list_int_ty()),
        ),
        Some(bool_ty()),
    );
    assert!(!fuse_with_report(
        &mut e_refut,
        &mut fresh,
        &known,
        FuseMode::All,
        Some(&mut rep)
    ));
    assert_eq!(rep.reason_count(FusionSkipReason::NonTotalCallback), 1);
}
