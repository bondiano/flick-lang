//! Regression and equivalence tests for the deterministic dirty-body worklist (#2554).

use std::collections::BTreeMap;

use flick_ir::{
    Arith, BinOp, Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lit, Module,
    Num, Param, Pat, Span, Stage,
};

use super::worklist::expand_dirty_consumers;
use super::{OptimizeContext, eval::EvalConfig, optimize_with_cost};
use crate::Known;

fn sp() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn lit_int(n: i32) -> Expr {
    Expr::new(ExprKind::Lit(Lit::Int(n)), sp())
}

fn local(name: &str) -> Expr {
    Expr::new(ExprKind::Local(name.into()), sp())
}

fn global(module: &str, name: &str) -> Expr {
    Expr::new(
        ExprKind::Global {
            module: module.into(),
            name: name.into(),
            type_args: Vec::new(),
        },
        sp(),
    )
}

fn app(func: Expr, arg: Expr) -> Expr {
    Expr::new(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: false,
        },
        sp(),
    )
}

fn add(a: Expr, b: Expr) -> Expr {
    Expr::new(
        ExprKind::Binary(BinOp::Arith(Arith::Add, Num::Int), Box::new(a), Box::new(b)),
        sp(),
    )
}

fn fun1(param: &str, body: Expr) -> Expr {
    Expr::new(
        ExprKind::Lambda {
            params: vec![Param {
                pat: Pat::Bind(param.into()),
                stage: Stage::Pure,
                ty: None,
                binder_types: Vec::new(),
            }],
            body: Box::new(body),
        },
        sp(),
    )
}

fn val_item(name: &str, body: Expr) -> Item {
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
        span: sp(),
    }
}

fn make_module(items: Vec<Item>) -> Module {
    Module {
        name: "WorklistMod".into(),
        items,
        types: Vec::new(),
        preambles: Vec::new(),
        labels: BTreeMap::new(),
        initialization: Initialization::default(),
        records: BTreeMap::new(),
        package: None,
        exports: Exports::default(),
        builtin: false,
    }
}

#[test]
fn single_foldable_body_among_many_unrelated_functions_skips_unrelated_in_round_two() {
    let mut items = Vec::new();
    // 30 unrelated functions already in normal form.
    for i in 0..30 {
        items.push(val_item(
            &format!("unrelated_{i}"),
            fun1("x", add(local("x"), lit_int(i + 1))),
        ));
    }
    // Helper + one foldable caller whose call folds cleanly in concrete eval / inlining.
    items.push(val_item("double", fun1("n", add(local("n"), local("n")))));
    items.push(val_item(
        "folded",
        app(global("WorklistMod", "double"), lit_int(21)),
    ));

    let mut module = make_module(items);
    let lang = Known::of(&[]);
    let cfg = EvalConfig::default();
    let ctx = OptimizeContext::minimal(
        &|_| true,
        &|_: &str, _: &str| None,
        &|_, _| None,
        &lang,
        &|_| false,
        &cfg,
    );
    let report = optimize_with_cost(&mut module, &ctx);

    let folded_body = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Value { name, body, .. } if name == "folded" => Some(body),
            _ => None,
        })
        .expect("folded item");
    assert_eq!(folded_body.kind, ExprKind::Lit(Lit::Int(42)));
    assert!(
        report.worklist.round_items_skipped >= 30,
        "expected unrelated items skipped in round 2, got {:?}",
        report.worklist
    );
    assert!(
        report.worklist.eval_items_resimplified <= 2,
        "expected only changed eval items re-simplified, got {:?}",
        report.worklist
    );
}

#[test]
fn transitive_consumers_and_mutual_recursion_enqueue_exact_group() {
    let items = vec![
        // 0: leaf (changed seed)
        val_item("leaf", lit_int(7)),
        // 1: mid calls leaf
        val_item(
            "mid",
            fun1("x", add(local("x"), global("WorklistMod", "leaf"))),
        ),
        // 2: top calls mid (transitive consumer)
        val_item(
            "top",
            fun1("x", app(global("WorklistMod", "mid"), local("x"))),
        ),
        // 3 & 4: mutually recursive pair referencing mid
        val_item(
            "even",
            fun1(
                "n",
                add(
                    app(global("WorklistMod", "odd"), local("n")),
                    app(global("WorklistMod", "mid"), local("n")),
                ),
            ),
        ),
        val_item(
            "odd",
            fun1("n", app(global("WorklistMod", "even"), local("n"))),
        ),
        // 5: completely unrelated function
        val_item("island", fun1("z", add(local("z"), lit_int(1)))),
    ];
    let module = make_module(items);
    let seed = [true, false, false, false, false, false];
    let active = expand_dirty_consumers(&module, &seed);
    assert_eq!(active, [true, true, true, true, true, false]);
}

#[test]
fn unchanged_module_skips_entire_second_round() {
    let items = (0..12)
        .map(|i| val_item(&format!("f_{i}"), fun1("x", add(local("x"), lit_int(i)))))
        .collect();
    let mut module = make_module(items);
    let lang = Known::of(&[]);
    let cfg = EvalConfig::default();
    let ctx = OptimizeContext::minimal(
        &|_| true,
        &|_: &str, _: &str| None,
        &|_, _| None,
        &lang,
        &|_| false,
        &cfg,
    );
    let report = optimize_with_cost(&mut module, &ctx);
    assert_eq!(report.worklist.round_items_visited, 12);
    assert_eq!(report.worklist.round_items_skipped, 12);
    assert_eq!(report.worklist.eval_items_resimplified, 0);
}
