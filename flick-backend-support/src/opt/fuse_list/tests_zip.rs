//! Unit tests for `List.zip` and `List.zip_with` fusion (`#2120`).

use super::tests::{
    app, bool_ty, global, has_global, has_loop, int_lit, int_ty, lam1, lam2, lang_table,
    list_int_ty, local, span,
};
use super::{FuseMode, fuse, fuse_with};
use crate::Known;
use crate::ir::{
    Arith, BinOp, Expr, ExprKind, IrType, LangItem, Namespace, Num, Param, Pat, Stage, Stmt,
    TypeRef,
};

fn zip_lang_table() -> Vec<LangItem> {
    let mut items = lang_table();
    let val = |lang: &str, module: &str, name: &str| LangItem {
        lang: lang.to_owned(),
        module: module.to_owned(),
        namespace: Namespace::Value,
        name: name.to_owned(),
        package: Some("std".to_owned()),
    };
    items.push(val("list_length", "List.Core", "length"));
    items.push(val("list_get", "List.Core", "get"));
    items.push(val("list_zip", "List.Core", "zip"));
    items.push(val("list_zip_with", "List.Transform", "zip_with"));
    items
}

fn pair_int_ty() -> TypeRef {
    TypeRef::new(IrType::Tuple(vec![int_ty(), int_ty()]))
}

fn list_pair_int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".to_owned(),
        name: "List".to_owned(),
        args: vec![pair_int_ty()],
    })
}

fn has_tuple(e: &Expr) -> bool {
    if matches!(&e.kind, ExprKind::Tuple(_)) {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= has_tuple(c));
    found
}

fn pair_lam1(p1: &str, p2: &str, body: Expr) -> Expr {
    Expr::new(
        ExprKind::Lambda {
            params: vec![Param {
                pat: Pat::Tuple(vec![Pat::Bind(p1.to_owned()), Pat::Bind(p2.to_owned())]),
                stage: Stage::Pure,
                ty: Some(pair_int_ty()),
                binder_types: vec![(p1.to_owned(), int_ty()), (p2.to_owned(), int_ty())],
            }],
            body: Box::new(body),
        },
        span(),
    )
}

fn pair_lam2(acc: &str, p1: &str, p2: &str, body: Expr) -> Expr {
    Expr::new(
        ExprKind::Lambda {
            params: vec![
                Param {
                    pat: Pat::Bind(acc.to_owned()),
                    stage: Stage::Pure,
                    ty: Some(int_ty()),
                    binder_types: vec![(acc.to_owned(), int_ty())],
                },
                Param {
                    pat: Pat::Tuple(vec![Pat::Bind(p1.to_owned()), Pat::Bind(p2.to_owned())]),
                    stage: Stage::Pure,
                    ty: Some(pair_int_ty()),
                    binder_types: vec![(p1.to_owned(), int_ty()), (p2.to_owned(), int_ty())],
                },
            ],
            body: Box::new(body),
        },
        span(),
    )
}

fn zip_expr() -> Expr {
    app(
        app(
            global("List.Core", "zip"),
            local("xs", Some(list_int_ty())),
            None,
        ),
        local("ys", Some(list_int_ty())),
        Some(list_pair_int_ty()),
    )
}

fn add_expr(l: Expr, r: Expr) -> Expr {
    Expr::with_ty(
        ExprKind::Binary(BinOp::Arith(Arith::Add, Num::Int), Box::new(l), Box::new(r)),
        span(),
        Some(int_ty()),
    )
}

#[test]
fn fuses_zip_fold_on_all_mode_but_keeps_single_step_zip_on_vm_mode() {
    let table = zip_lang_table();
    let known = Known::of(&table);
    let step = pair_lam2(
        "acc",
        "x",
        "y",
        add_expr(
            add_expr(local("acc", Some(int_ty())), local("x", Some(int_ty()))),
            local("y", Some(int_ty())),
        ),
    );
    let expr = app(
        app(
            app(global("List.Core", "fold_left"), step, None),
            int_lit(0),
            None,
        ),
        zip_expr(),
        Some(int_ty()),
    );

    let mut js_expr = expr.clone();
    let mut fresh = 0;
    assert!(fuse_with(&mut js_expr, &mut fresh, &known, FuseMode::All));
    assert!(has_loop(&js_expr));
    assert!(!has_global(&js_expr, "List.Core", "zip"));
    assert!(!has_global(&js_expr, "List.Core", "fold_left"));
    assert!(has_global(&js_expr, "List.Core", "get"));
    assert!(!has_tuple(&js_expr));

    let mut vm_expr = expr;
    assert!(!fuse_with(
        &mut vm_expr,
        &mut fresh,
        &known,
        FuseMode::MultiStepRange
    ));
    assert!(has_global(&vm_expr, "List.Core", "zip"));
    assert!(has_global(&vm_expr, "List.Core", "fold_left"));
}

#[test]
fn fuses_zip_map_fold_and_zip_with_fold_on_all_targets_without_tuples() {
    let table = zip_lang_table();
    let known = Known::of(&table);
    let add_pair = pair_lam1(
        "x",
        "y",
        add_expr(local("x", Some(int_ty())), local("y", Some(int_ty()))),
    );
    let add_acc = lam2(
        "a",
        "v",
        add_expr(local("a", Some(int_ty())), local("v", Some(int_ty()))),
    );
    let zip_map_fold = app(
        app(
            app(global("List.Core", "fold_left"), add_acc.clone(), None),
            int_lit(0),
            None,
        ),
        app(
            app(global("List", "map"), add_pair, None),
            zip_expr(),
            Some(list_int_ty()),
        ),
        Some(int_ty()),
    );

    for mode in [FuseMode::All, FuseMode::MultiStepRange] {
        let mut e = zip_map_fold.clone();
        let mut fresh = 0;
        assert!(fuse_with(&mut e, &mut fresh, &known, mode));
        assert!(has_loop(&e));
        assert!(!has_global(&e, "List.Core", "zip"));
        assert!(!has_global(&e, "List", "map"));
        assert!(!has_global(&e, "List.Core", "fold_left"));
        assert!(!has_tuple(&e));
    }

    let zw_fn = lam2(
        "x",
        "y",
        add_expr(local("x", Some(int_ty())), local("y", Some(int_ty()))),
    );
    let zw = app(
        app(
            app(
                global("List.Transform", "zip_with"),
                local("ys", Some(list_int_ty())),
                None,
            ),
            zw_fn,
            None,
        ),
        local("xs", Some(list_int_ty())),
        Some(list_int_ty()),
    );
    let zw_fold = app(
        app(
            app(global("List.Core", "fold_left"), add_acc, None),
            int_lit(0),
            None,
        ),
        zw,
        Some(int_ty()),
    );
    for mode in [FuseMode::All, FuseMode::MultiStepRange] {
        let mut e = zw_fold.clone();
        let mut fresh = 0;
        assert!(fuse_with(&mut e, &mut fresh, &known, mode));
        assert!(has_loop(&e));
        assert!(!has_global(&e, "List.Transform", "zip_with"));
        assert!(!has_global(&e, "List.Core", "fold_left"));
        assert!(!has_tuple(&e));
    }
}

#[test]
fn leaves_single_map_over_zip_unfused_and_respects_throwing_prefixes() {
    let table = zip_lang_table();
    let known = Known::of(&table);
    let mut fresh = 0;

    let add_pair = pair_lam1(
        "x",
        "y",
        add_expr(local("x", Some(int_ty())), local("y", Some(int_ty()))),
    );
    let mut single_map = app(
        app(global("List", "map"), add_pair, None),
        zip_expr(),
        Some(list_int_ty()),
    );
    assert!(!fuse(&mut single_map, &mut fresh, &known));
    assert!(has_global(&single_map, "List.Core", "zip"));
    assert!(has_global(&single_map, "List", "map"));

    let throwing_zw = lam2(
        "x",
        "y",
        app(
            global("Other", "boom"),
            add_expr(local("x", Some(int_ty())), local("y", Some(int_ty()))),
            Some(int_ty()),
        ),
    );
    let zw_throw = app(
        app(
            app(
                global("List.Transform", "zip_with"),
                local("ys", Some(list_int_ty())),
                None,
            ),
            throwing_zw,
            None,
        ),
        local("xs", Some(list_int_ty())),
        Some(list_int_ty()),
    );
    let pred = lam1(
        "v",
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::Gt,
                Box::new(local("v", Some(int_ty()))),
                Box::new(int_lit(0)),
            ),
            span(),
            Some(bool_ty()),
        ),
    );
    let mut zw_all_throw = app(
        app(global("List.Core", "all"), pred, None),
        zw_throw.clone(),
        Some(bool_ty()),
    );
    assert!(!fuse(&mut zw_all_throw, &mut fresh, &known));
    assert!(has_global(&zw_all_throw, "List.Transform", "zip_with"));
    assert!(has_global(&zw_all_throw, "List.Core", "all"));

    let throwing_fold = lam2(
        "a",
        "v",
        app(
            global("Other", "bad_acc"),
            add_expr(local("a", Some(int_ty())), local("v", Some(int_ty()))),
            Some(int_ty()),
        ),
    );
    let mut zw_both_throw = app(
        app(
            app(global("List.Core", "fold_left"), throwing_fold, None),
            int_lit(0),
            None,
        ),
        zw_throw,
        Some(int_ty()),
    );
    assert!(!fuse(&mut zw_both_throw, &mut fresh, &known));
    assert!(has_global(&zw_both_throw, "List.Transform", "zip_with"));
    assert!(has_global(&zw_both_throw, "List.Core", "fold_left"));
}

#[test]
fn absorbs_single_use_let_zip_map_into_mut_var_update() {
    let table = zip_lang_table();
    let known = Known::of(&table);
    let diff = pair_lam1(
        "x",
        "y",
        add_expr(local("x", Some(int_ty())), local("y", Some(int_ty()))),
    );
    let add_acc = lam2(
        "a",
        "v",
        add_expr(local("a", Some(int_ty())), local("v", Some(int_ty()))),
    );
    let mapped = app(
        app(global("List", "map"), diff, None),
        zip_expr(),
        Some(list_int_ty()),
    );
    let folded = app(
        app(
            app(global("List.Core", "fold_left"), add_acc, None),
            int_lit(0),
            None,
        ),
        local("gaps", Some(list_int_ty())),
        Some(int_ty()),
    );
    let acc_var = Expr::with_ty(ExprKind::Var("acc".to_owned()), span(), Some(int_ty()));
    let mut block = Expr::new(
        ExprKind::Block(
            vec![
                Stmt::let_typed(
                    Pat::Bind("gaps".to_owned()),
                    vec![("gaps".to_owned(), list_int_ty())],
                    mapped,
                ),
                Stmt::Assign("acc".to_owned(), add_expr(acc_var.clone(), folded)),
            ],
            Box::new(acc_var),
        ),
        span(),
    );
    let mut fresh = 0;
    assert!(fuse_with(
        &mut block,
        &mut fresh,
        &known,
        FuseMode::MultiStepRange
    ));
    assert!(!has_global(&block, "List.Core", "zip"));
    assert!(!has_global(&block, "List", "map"));
    assert!(!has_global(&block, "List.Core", "fold_left"));
    assert!(!has_tuple(&block));
}
