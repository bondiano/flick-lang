//! Unit tests for `fuse_list` IR fusion rules.

use std::{mem, thread};

use super::fuse;
use crate::Known;
use crate::ir::{
    Arith, BinOp, Expr, ExprKind, FileId, IrType, Lang, LangItem, Lit, Namespace, Num, Param, Pat,
    Span, Stage, Stmt, TypeRef,
};

pub(super) fn span() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

pub(super) fn lang_table() -> Vec<LangItem> {
    let val = |lang: &str, module: &str, name: &str| LangItem {
        lang: lang.to_owned(),
        module: module.to_owned(),
        namespace: Namespace::Value,
        name: name.to_owned(),
        package: Some("std".to_owned()),
    };
    let ty = |lang: &str, module: &str, name: &str| LangItem {
        lang: lang.to_owned(),
        module: module.to_owned(),
        namespace: Namespace::Type,
        name: name.to_owned(),
        package: None,
    };
    let con = |lang: &str, module: &str, name: &str| LangItem {
        lang: lang.to_owned(),
        module: module.to_owned(),
        namespace: Namespace::Constructor,
        name: name.to_owned(),
        package: None,
    };
    vec![
        ty("int", "Prelude", "Int"),
        ty("bool", "Prelude", "Bool"),
        ty("unit", "Prelude", "Unit"),
        ty("list", "Prelude", "List"),
        ty("option", "Prelude", "Option"),
        con("some", "Prelude", "Some"),
        val("list_map", "List", "map"),
        val("list_filter", "List.Core", "filter"),
        val("list_range", "List.Core", "range"),
        val("list_filter_map", "List.Core", "filter_map"),
        val("list_take", "List.Core", "take"),
        val("list_fold_left", "List.Core", "fold_left"),
        val("list_length", "List.Core", "length"),
        val("list_sum", "List.Core", "sum"),
        val("list_all", "List.Core", "all"),
        val("list_any", "List.Core", "any"),
        val("list_count_by", "List.Search", "count_by"),
    ]
}

pub(super) fn int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".to_owned(),
        name: "Int".to_owned(),
        args: Vec::new(),
    })
}

pub(super) fn bool_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".to_owned(),
        name: "Bool".to_owned(),
        args: Vec::new(),
    })
}

pub(super) fn list_int_ty() -> TypeRef {
    TypeRef::new(IrType::Named {
        module: "Prelude".to_owned(),
        name: "List".to_owned(),
        args: vec![int_ty()],
    })
}

pub(super) fn global(module: &str, name: &str) -> Expr {
    Expr::new(
        ExprKind::Global {
            module: module.to_owned(),
            name: name.to_owned(),
            type_args: Vec::new(),
        },
        span(),
    )
}

pub(super) fn app(func: Expr, arg: Expr, ty: Option<TypeRef>) -> Expr {
    Expr::with_ty(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        },
        span(),
        ty,
    )
}

pub(super) fn lam1(param: &str, body: Expr) -> Expr {
    Expr::new(
        ExprKind::Lambda {
            params: vec![Param {
                pat: Pat::Bind(param.to_owned()),
                stage: Stage::Pure,
                ty: Some(int_ty()),
                binder_types: vec![(param.to_owned(), int_ty())],
            }],
            body: Box::new(body),
        },
        span(),
    )
}

pub(super) fn lam2(p1: &str, p2: &str, body: Expr) -> Expr {
    Expr::new(
        ExprKind::Lambda {
            params: vec![
                Param {
                    pat: Pat::Bind(p1.to_owned()),
                    stage: Stage::Pure,
                    ty: Some(int_ty()),
                    binder_types: vec![(p1.to_owned(), int_ty())],
                },
                Param {
                    pat: Pat::Bind(p2.to_owned()),
                    stage: Stage::Pure,
                    ty: Some(int_ty()),
                    binder_types: vec![(p2.to_owned(), int_ty())],
                },
            ],
            body: Box::new(body),
        },
        span(),
    )
}

pub(super) fn local(name: &str, ty: Option<TypeRef>) -> Expr {
    Expr::with_ty(ExprKind::Local(name.to_owned()), span(), ty)
}

pub(super) fn int_lit(n: i32) -> Expr {
    Expr::with_ty(ExprKind::Lit(Lit::Int(n)), span(), Some(int_ty()))
}

pub(super) fn has_global(e: &Expr, module: &str, name: &str) -> bool {
    if matches!(&e.kind, ExprKind::Global { module: m, name: n, .. } if m == module && n == name) {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= has_global(c, module, name));
    found
}

pub(super) fn has_loop(e: &Expr) -> bool {
    if matches!(&e.kind, ExprKind::Loop { .. } | ExprKind::Each { .. }) {
        return true;
    }
    let mut found = false;
    e.each_child(&mut |c| found |= has_loop(c));
    found
}

#[test]
fn fuses_range_map_filter_fold_into_single_loop() {
    let table = lang_table();
    let known = Known::of(&table);
    let range = app(
        app(global("List.Core", "range"), int_lit(0), None),
        local("n", Some(int_ty())),
        Some(list_int_ty()),
    );
    let mul = lam1(
        "i",
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::Arith(Arith::Mul, Num::Int),
                Box::new(local("i", Some(int_ty()))),
                Box::new(int_lit(3)),
            ),
            span(),
            Some(int_ty()),
        ),
    );
    let mapped = app(
        app(global("List", "map"), mul, None),
        range,
        Some(list_int_ty()),
    );
    let pred = lam1(
        "x",
        Expr::new(
            ExprKind::Binary(
                BinOp::Eq,
                Box::new(Expr::with_ty(
                    ExprKind::Binary(
                        BinOp::Arith(Arith::Rem, Num::Int),
                        Box::new(local("x", Some(int_ty()))),
                        Box::new(int_lit(2)),
                    ),
                    span(),
                    Some(int_ty()),
                )),
                Box::new(int_lit(0)),
            ),
            span(),
        ),
    );
    let filtered = app(
        app(global("List.Core", "filter"), pred, None),
        mapped,
        Some(list_int_ty()),
    );
    let add = lam2(
        "a",
        "x",
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::Arith(Arith::Add, Num::Int),
                Box::new(local("a", Some(int_ty()))),
                Box::new(local("x", Some(int_ty()))),
            ),
            span(),
            Some(int_ty()),
        ),
    );
    let mut expr = app(
        app(
            app(global("List.Core", "fold_left"), add, None),
            int_lit(0),
            None,
        ),
        filtered,
        Some(int_ty()),
    );
    let mut fresh = 0;
    assert!(fuse(&mut expr, &mut fresh, &known));
    assert!(has_loop(&expr));
    assert!(!has_global(&expr, "List.Core", "range"));
    assert!(!has_global(&expr, "List", "map"));
    assert!(!has_global(&expr, "List.Core", "filter"));
    assert!(!has_global(&expr, "List.Core", "fold_left"));
}

#[test]
fn keeps_intermediate_list_when_both_callbacks_may_throw() {
    let table = lang_table();
    let known = Known::of(&table);
    let throwing_map = lam1(
        "x",
        app(
            global("Other", "boom"),
            local("x", Some(int_ty())),
            Some(int_ty()),
        ),
    );
    let throwing_filter = lam1(
        "y",
        app(
            global("Other", "bad_pred"),
            local("y", Some(int_ty())),
            None,
        ),
    );
    let mapped = app(
        app(global("List", "map"), throwing_map, None),
        local("xs", Some(list_int_ty())),
        Some(list_int_ty()),
    );
    let mut expr = app(
        app(global("List.Core", "filter"), throwing_filter, None),
        mapped,
        Some(list_int_ty()),
    );
    let mut fresh = 0;
    assert!(!fuse(&mut expr, &mut fresh, &known));
    assert!(has_global(&expr, "List", "map"));
    assert!(has_global(&expr, "List.Core", "filter"));
}

#[test]
fn refuses_short_circuit_any_after_throwing_map_but_fuses_after_total_map() {
    let table = lang_table();
    let known = Known::of(&table);
    let pred = lam1(
        "x",
        Expr::new(
            ExprKind::Binary(
                BinOp::Gt,
                Box::new(local("x", Some(int_ty()))),
                Box::new(int_lit(10)),
            ),
            span(),
        ),
    );

    let throwing_map = lam1(
        "i",
        app(
            global("Other", "spin"),
            local("i", Some(int_ty())),
            Some(int_ty()),
        ),
    );
    let mut throwing = app(
        app(global("List.Core", "any"), pred.clone(), None),
        app(
            app(global("List", "map"), throwing_map, None),
            local("xs", Some(list_int_ty())),
            Some(list_int_ty()),
        ),
        None,
    );
    let mut fresh = 0;
    assert!(!fuse(&mut throwing, &mut fresh, &known));
    assert!(has_global(&throwing, "List.Core", "any"));

    let total_map = lam1(
        "i",
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::Arith(Arith::Mul, Num::Int),
                Box::new(local("i", Some(int_ty()))),
                Box::new(int_lit(5)),
            ),
            span(),
            Some(int_ty()),
        ),
    );
    let mut total = app(
        app(global("List.Core", "any"), pred, None),
        app(
            app(global("List", "map"), total_map, None),
            local("xs", Some(list_int_ty())),
            Some(list_int_ty()),
        ),
        None,
    );
    assert!(fuse(&mut total, &mut fresh, &known));
    assert!(has_loop(&total));
    assert!(!has_global(&total, "List.Core", "any"));
    assert!(!has_global(&total, "List", "map"));
}

#[test]
fn absorbs_single_use_let_and_preserves_multi_use_let() {
    let table = lang_table();
    let known = Known::of(&table);
    let inc = lam1(
        "i",
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::Arith(Arith::Add, Num::Int),
                Box::new(local("i", Some(int_ty()))),
                Box::new(int_lit(1)),
            ),
            span(),
            Some(int_ty()),
        ),
    );
    let mapped = app(
        app(global("List", "map"), inc, None),
        local("xs", Some(list_int_ty())),
        Some(list_int_ty()),
    );

    let mut single_use = Expr::new(
        ExprKind::Block(
            vec![Stmt::let_typed(
                Pat::Bind("ys".to_owned()),
                vec![("ys".to_owned(), list_int_ty())],
                mapped.clone(),
            )],
            Box::new(app(
                global("List.Core", "length"),
                local("ys", Some(list_int_ty())),
                Some(int_ty()),
            )),
        ),
        span(),
    );
    let mut fresh = 0;
    assert!(fuse(&mut single_use, &mut fresh, &known));
    assert!(!has_global(&single_use, "List", "map"));
    assert!(!has_global(&single_use, "List.Core", "length"));

    let mut multi_use = Expr::new(
        ExprKind::Block(
            vec![Stmt::let_typed(
                Pat::Bind("ys".to_owned()),
                vec![("ys".to_owned(), list_int_ty())],
                mapped,
            )],
            Box::new(Expr::new(
                ExprKind::Tuple(vec![
                    app(
                        global("List.Core", "length"),
                        local("ys", Some(list_int_ty())),
                        Some(int_ty()),
                    ),
                    local("ys", Some(list_int_ty())),
                ]),
                span(),
            )),
        ),
        span(),
    );
    assert!(!fuse(&mut multi_use, &mut fresh, &known));
    assert!(has_global(&multi_use, "List", "map"));
    assert!(has_global(&multi_use, "List.Core", "length"));
}

#[test]
fn leaves_single_map_over_range_for_backend_preallocation() {
    let table = lang_table();
    let known = Known::of(&table);
    let range = app(
        app(global("List.Core", "range"), int_lit(0), None),
        local("n", Some(int_ty())),
        Some(list_int_ty()),
    );
    let mul = lam1(
        "i",
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::Arith(Arith::Mul, Num::Int),
                Box::new(local("i", Some(int_ty()))),
                Box::new(int_lit(2)),
            ),
            span(),
            Some(int_ty()),
        ),
    );
    let mut expr = app(
        app(global("List", "map"), mul, None),
        range,
        Some(list_int_ty()),
    );
    let mut fresh = 0;
    assert!(!fuse(&mut expr, &mut fresh, &known));
    assert!(has_global(&expr, "List", "map"));
    assert!(has_global(&expr, "List.Core", "range"));
    assert!(known.get(Lang::ListRange).is_some());
}

#[test]
fn multi_step_range_keeps_single_step_and_fuses_two_steps() {
    let table = lang_table();
    let known = Known::of(&table);
    let mk_range = || {
        app(
            app(global("List.Core", "range"), int_lit(0), None),
            local("n", Some(int_ty())),
            Some(list_int_ty()),
        )
    };
    let pred = lam1(
        "x",
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::Lt,
                Box::new(local("x", Some(int_ty()))),
                Box::new(int_lit(0)),
            ),
            span(),
            Some(bool_ty()),
        ),
    );
    let mut single = app(
        app(global("List.Core", "any"), pred.clone(), None),
        mk_range(),
        Some(bool_ty()),
    );
    let mut fresh = 0;
    assert!(!super::fuse_with(
        &mut single,
        &mut fresh,
        &known,
        super::FuseMode::MultiStepRange
    ));
    assert!(has_global(&single, "List.Core", "any"));

    let mul = lam1(
        "i",
        Expr::with_ty(
            ExprKind::Binary(
                BinOp::Arith(Arith::Mul, Num::Int),
                Box::new(local("i", Some(int_ty()))),
                Box::new(int_lit(2)),
            ),
            span(),
            Some(int_ty()),
        ),
    );
    let mapped = app(
        app(global("List", "map"), mul, None),
        mk_range(),
        Some(list_int_ty()),
    );
    let mut multi = app(
        app(global("List.Core", "any"), pred, None),
        mapped,
        Some(bool_ty()),
    );
    assert!(super::fuse_with(
        &mut multi,
        &mut fresh,
        &known,
        super::FuseMode::MultiStepRange
    ));
    assert!(!has_global(&multi, "List.Core", "any"));
    assert!(!has_global(&multi, "List", "map"));
}

/// A chain of single-use lets that the release optimizer nests into one
/// expression thousands deep, `x0 + 1 + 2 + …`: the walk keeps its own
/// stack, so a small thread stack, like a backend component's, holds it.
#[test]
fn a_deep_expression_does_not_grow_the_walk_stack() {
    let table = lang_table();
    let mut chain = local("x0", Some(int_ty()));
    for i in 1..50_000 {
        chain = Expr::with_ty(
            ExprKind::Binary(
                BinOp::Arith(Arith::Add, Num::Int),
                Box::new(chain),
                Box::new(int_lit(i)),
            ),
            span(),
            Some(int_ty()),
        );
    }
    let (changed, chain) = thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let known = Known::of(&table);
            let mut fresh = 0;
            let changed = fuse(&mut chain, &mut fresh, &known);
            (changed, chain)
        })
        .expect("a thread starts")
        .join()
        .expect("the walk fits in a small stack");
    assert!(!changed);
    // dropping a tree this deep recurses too
    mem::forget(chain);
}
