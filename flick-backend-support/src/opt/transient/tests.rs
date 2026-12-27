//! Unit tests for dead-version transient session analysis (`#1055`).

use std::collections::BTreeMap;

use crate::Known;
use crate::ir::{
    Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, LangItem, Lit, Module,
    Namespace, Param, Pat, Span, Stage, Stmt,
};

use super::{CollectionKind, TransientCaps, analyze_module, materialize_expr};

fn s() -> Span {
    Span::new(FileId::new(0), 0, 0)
}

fn lit_int(n: i32) -> Expr {
    Expr::new(ExprKind::Lit(Lit::Int(n)), s())
}

fn local(name: &str) -> Expr {
    Expr::new(ExprKind::Local(name.to_owned()), s())
}

fn var(name: &str) -> Expr {
    Expr::new(ExprKind::Var(name.to_owned()), s())
}

fn glob(module: &str, name: &str) -> Expr {
    Expr::new(
        ExprKind::Global {
            module: module.to_owned(),
            name: name.to_owned(),
            type_args: Vec::new(),
        },
        s(),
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
        s(),
    )
}

fn pipe(arg: Expr, func: Expr) -> Expr {
    Expr::new(
        ExprKind::App {
            func: Box::new(func),
            arg: Box::new(arg),
            stage: Stage::Pure,
            arg_first: true,
        },
        s(),
    )
}

fn param(name: &str) -> Param {
    Param {
        pat: Pat::Bind(name.to_owned()),
        stage: Stage::Pure,
        ty: None,
        binder_types: Vec::new(),
    }
}

fn hm_insert(k: Expr, v: Expr, m: Expr) -> Expr {
    app(app(app(glob("HashMap", "insert"), k), v), m)
}

fn trie_insert(k: Expr, v: Expr, t: Expr) -> Expr {
    app(app(app(glob("Trie", "insert"), k), v), t)
}

fn module_of(items: Vec<Item>) -> Module {
    Module {
        name: "App.Main".to_owned(),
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

fn val_item(name: &str, body: Expr) -> Item {
    Item {
        kind: ItemKind::Value {
            name: name.to_owned(),
            type_params: Vec::new(),
            dicts: Vec::new(),
            dict_constraints: Vec::new(),
            ty: None,
            inline: None,
            optimize: None,
            body,
        },
        span: s(),
    }
}

fn trie_fold_right() -> Expr {
    let cb = Expr::new(
        ExprKind::Lambda {
            params: vec![param("x"), param("acc")],
            body: Box::new(trie_insert(local("x"), lit_int(1), local("acc"))),
        },
        s(),
    );
    app(
        app(app(glob("List", "fold_right"), cb), glob("Trie", "empty")),
        local("xs"),
    )
}

#[test]
fn fold_right_uses_the_declared_reverse_and_skips_a_shadowed_one() {
    let items = [LangItem {
        lang: "list_reverse".to_owned(),
        module: "List.Core".to_owned(),
        namespace: Namespace::Value,
        name: "reverse_items".to_owned(),
        package: Some("std".to_owned()),
    }];
    let fold = trie_fold_right();
    let rewrite = |lang: &Known<'_>| {
        materialize_expr(&fold, "App", None, &[], lang, TransientCaps::ALL_VM, &mut 0)
    };
    let (body, stats) = rewrite(&Known::of(&items)).expect("a right fold session");
    assert_eq!(stats.fold_right_sessions, 1);
    assert!(body.any_node(&mut |e| matches!(
        &e.kind, ExprKind::Global { module, name, .. }
            if module == "List.Core" && name == "reverse_items"
    )));
    assert!(rewrite(&Known::of_program(&items, &["List.Core"])).is_none());
}

#[test]
fn approves_fold_left_and_fold_right_and_respects_target_caps() {
    let fold_left = app(
        app(
            app(
                glob("List", "fold_left"),
                Expr::new(
                    ExprKind::Lambda {
                        params: vec![param("acc"), param("x")],
                        body: Box::new(hm_insert(local("x"), lit_int(1), local("acc"))),
                    },
                    s(),
                ),
            ),
            glob("HashMap", "empty"),
        ),
        local("xs"),
    );
    let fold_right = trie_fold_right();
    let mut m = module_of(vec![val_item("f1", fold_left), val_item("f2", fold_right)]);
    let lang = Known::of(&[]);

    // Disabled by default (JS/Wasm).
    let none = analyze_module(&m, &[], &lang, TransientCaps::NONE);
    assert_eq!(none.stats.total_sessions(), 0);

    // Enabled for Go.
    let go = analyze_module(&m, &[], &lang, TransientCaps::ALL_GO);
    assert_eq!(go.stats.fold_left_sessions, 1);
    assert_eq!(go.stats.fold_right_sessions, 1);
    assert_eq!(go.folds.len(), 2);

    if let ItemKind::Value { optimize, .. } = &mut m.items[0].kind {
        *optimize = Some(flick_ir::OptimizeMode::None);
    }
    let mixed = analyze_module(&m, &[], &lang, TransientCaps::ALL_GO);
    assert_eq!(mixed.stats.fold_left_sessions, 0);
    assert_eq!(mixed.stats.fold_right_sessions, 1);
}

#[test]
fn approves_let_mut_fused_loop_and_tail_loop_and_pipeline() {
    // 1. Fused let-mut loop matching `tools/bench/hashmap.fl`.
    let loop_body = Expr::new(
        ExprKind::Block(
            vec![
                Stmt::Let {
                    pat: Pat::Bind("m".to_owned()),
                    binder_types: Vec::new(),
                    value: var("$fuse2"),
                },
                Stmt::Assign(
                    "$fuse2".to_owned(),
                    hm_insert(lit_int(1), lit_int(2), local("m")),
                ),
            ],
            Box::new(Expr::new(ExprKind::Lit(Lit::Unit), s())),
        ),
        s(),
    );
    let mut_block = Expr::new(
        ExprKind::Block(
            vec![
                Stmt::Var {
                    name: "$fuse2".to_owned(),
                    ty: None,
                    value: glob("HashMap", "empty"),
                },
                Stmt::Expr(Expr::new(
                    ExprKind::Loop {
                        condition: Box::new(Expr::new(ExprKind::Lit(Lit::Bool(true)), s())),
                        body: Box::new(loop_body),
                    },
                    s(),
                )),
                Stmt::Let {
                    pat: Pat::Bind("filled".to_owned()),
                    binder_types: Vec::new(),
                    value: var("$fuse2"),
                },
            ],
            Box::new(local("filled")),
        ),
        s(),
    );

    // 2. Self tail-recursive accumulator loop.
    let tail_fn = Expr::new(
        ExprKind::Lambda {
            params: vec![param("n"), param("acc")],
            body: Box::new(Expr::new(
                ExprKind::If(
                    Box::new(Expr::new(ExprKind::Lit(Lit::Bool(false)), s())),
                    Box::new(local("acc")),
                    Box::new(app(
                        app(glob("App.Main", "build"), local("n")),
                        hm_insert(local("n"), lit_int(1), local("acc")),
                    )),
                ),
                s(),
            )),
        },
        s(),
    );

    // 3. Piped linear update chain.
    let piped = pipe(
        pipe(
            glob("HashMap", "empty"),
            app(app(glob("HashMap", "insert"), lit_int(1)), lit_int(10)),
        ),
        app(app(glob("HashMap", "insert"), lit_int(2)), lit_int(20)),
    );

    let m = module_of(vec![
        val_item("fused", mut_block),
        val_item("build", tail_fn),
        val_item("piped", piped),
    ]);
    let lang = Known::of(&[]);
    let plan = analyze_module(&m, &[], &lang, TransientCaps::ALL_GO);
    assert_eq!(plan.stats.let_mut_sessions, 1);
    assert_eq!(plan.stats.tail_loop_sessions, 1);
    assert_eq!(plan.stats.pipeline_sessions, 1);
    assert_eq!(
        plan.let_muts
            .values()
            .next()
            .expect("let mut plan")
            .end_stmt_idx,
        Some(2)
    );
    assert_eq!(
        plan.nested_pipelines.values().next().copied(),
        Some(CollectionKind::HashMap)
    );
}

#[test]
fn declines_multi_use_closure_record_fiber_and_unknown_call() {
    let lang = Known::of(&[]);

    // Multi-use: `let a = insert 1 1 m; let b = insert 2 2 a; (a, b)`
    let multi = Expr::new(
        ExprKind::Block(
            vec![
                Stmt::Let {
                    pat: Pat::Bind("a".to_owned()),
                    binder_types: Vec::new(),
                    value: hm_insert(lit_int(1), lit_int(1), local("m")),
                },
                Stmt::Let {
                    pat: Pat::Bind("b".to_owned()),
                    binder_types: Vec::new(),
                    value: hm_insert(lit_int(2), lit_int(2), local("a")),
                },
            ],
            Box::new(Expr::new(
                ExprKind::Tuple(vec![local("a"), local("b")]),
                s(),
            )),
        ),
        s(),
    );
    let plan_multi = analyze_module(
        &module_of(vec![val_item("t", multi)]),
        &[],
        &lang,
        TransientCaps::ALL_GO,
    );
    assert_eq!(plan_multi.stats.total_sessions(), 0);
    assert!(plan_multi.stats.declined_stored > 0 || plan_multi.stats.declined_multi_use > 0);

    // Closure capture inside fold: `fun acc x -> let f = fun () -> acc; insert x 1 acc`
    let cap_fold = app(
        app(
            app(
                glob("List", "fold_left"),
                Expr::new(
                    ExprKind::Lambda {
                        params: vec![param("acc"), param("x")],
                        body: Box::new(Expr::new(
                            ExprKind::Block(
                                vec![Stmt::Let {
                                    pat: Pat::Bind("f".to_owned()),
                                    binder_types: Vec::new(),
                                    value: Expr::new(
                                        ExprKind::Lambda {
                                            params: vec![param("_u")],
                                            body: Box::new(local("acc")),
                                        },
                                        s(),
                                    ),
                                }],
                                Box::new(hm_insert(local("x"), lit_int(1), local("acc"))),
                            ),
                            s(),
                        )),
                    },
                    s(),
                ),
            ),
            glob("HashMap", "empty"),
        ),
        local("xs"),
    );
    let plan_cap = analyze_module(
        &module_of(vec![val_item("t", cap_fold)]),
        &[],
        &lang,
        TransientCaps::ALL_GO,
    );
    assert_eq!(plan_cap.stats.total_sessions(), 0);
    assert!(plan_cap.stats.declined_captured > 0);
}

#[test]
fn declines_fiber_and_unknown_call() {
    let lang = Known::of(&[]);
    // Fiber / Task capture inside fold.
    let fiber_fold = app(
        app(
            app(
                glob("List", "fold_left"),
                Expr::new(
                    ExprKind::Lambda {
                        params: vec![param("acc"), param("x")],
                        body: Box::new(Expr::new(
                            ExprKind::Block(
                                vec![Stmt::Expr(Expr::new(
                                    ExprKind::Task(Box::new(local("acc"))),
                                    s(),
                                ))],
                                Box::new(hm_insert(local("x"), lit_int(1), local("acc"))),
                            ),
                            s(),
                        )),
                    },
                    s(),
                ),
            ),
            glob("HashMap", "empty"),
        ),
        local("xs"),
    );
    let plan_fiber = analyze_module(
        &module_of(vec![val_item("t", fiber_fold)]),
        &[],
        &lang,
        TransientCaps::ALL_GO,
    );
    assert_eq!(plan_fiber.stats.total_sessions(), 0);
    assert!(plan_fiber.stats.declined_fiber > 0);

    // Unknown function call inside fold.
    let unk_fold = app(
        app(
            app(
                glob("List", "fold_left"),
                Expr::new(
                    ExprKind::Lambda {
                        params: vec![param("acc"), param("x")],
                        body: Box::new(Expr::new(
                            ExprKind::Block(
                                vec![Stmt::Expr(app(glob("App.Main", "inspect"), local("acc")))],
                                Box::new(hm_insert(local("x"), lit_int(1), local("acc"))),
                            ),
                            s(),
                        )),
                    },
                    s(),
                ),
            ),
            glob("HashMap", "empty"),
        ),
        local("xs"),
    );
    let plan_unk = analyze_module(
        &module_of(vec![val_item("t", unk_fold)]),
        &[],
        &lang,
        TransientCaps::ALL_GO,
    );
    assert_eq!(plan_unk.stats.total_sessions(), 0);
    assert!(plan_unk.stats.declined_unknown_call > 0);
}
