use std::collections::BTreeMap;

use flick_ir::{
    Arith, Arm, BinOp, Exports, Expr, ExprKind, FileId, Initialization, Item, ItemKind, Lift, Lit,
    Module, Num, Param, Pat, Span, Stage, StorageExpr, StorageOp,
};

use super::specialize_pure_effects;

fn sp() -> Span {
    Span::new(FileId::default(), 0, 0)
}

fn make_module(items: Vec<Item>) -> Module {
    Module {
        name: "App".into(),
        package: None,
        builtin: false,
        types: Vec::new(),
        records: BTreeMap::default(),
        items,
        exports: Exports::default(),
        preambles: Vec::new(),
        labels: BTreeMap::default(),
        initialization: Initialization::default(),
    }
}

fn ex(kind: ExprKind) -> Expr {
    Expr::new(kind, sp())
}

fn global(module: &str, name: &str) -> Expr {
    ex(ExprKind::Global {
        module: module.into(),
        name: name.into(),
        type_args: Vec::new(),
    })
}

fn local(name: &str) -> Expr {
    ex(ExprKind::Local(name.into()))
}

fn app(func: Expr, arg: Expr, stage: Stage) -> Expr {
    ex(ExprKind::App {
        func: Box::new(func),
        arg: Box::new(arg),
        stage,
        arg_first: false,
    })
}

fn param(name: &str, stage: Stage) -> Param {
    Param {
        pat: Pat::Bind(name.into()),
        stage,
        ty: None,
        binder_types: Vec::new(),
    }
}

fn lift_pure_to_rt(expr: Expr) -> Expr {
    ex(ExprKind::Lift(
        Box::new(expr),
        Lift::Stage {
            param: None,
            from: Stage::Pure,
            to: Stage::Runtime,
            result: None,
        },
    ))
}

fn at_once(inner: Expr) -> Expr {
    ex(ExprKind::Storage(Box::new(StorageExpr {
        op: StorageOp::AtOnce,
        evidence: None,
        operands: vec![inner],
    })))
}

fn has_stage_or_lift_or_at_once(expr: &Expr) -> (bool, bool, bool) {
    let mut rt = matches!(
        expr.kind,
        ExprKind::App {
            stage: Stage::Runtime,
            ..
        }
    ) || matches!(&expr.kind, ExprKind::Lambda { params, .. } if params.iter().any(|p| p.stage == Stage::Runtime));
    let mut lift = matches!(expr.kind, ExprKind::Lift(..));
    let mut once = matches!(
        &expr.kind,
        ExprKind::Storage(s) if s.op == StorageOp::AtOnce
    );
    expr.each_child(&mut |c| {
        let (r, l, o) = has_stage_or_lift_or_at_once(c);
        rt |= r;
        lift |= l;
        once |= o;
    });
    (rt, lift, once)
}

#[test]
fn specializes_apply_with_pure_callback_and_strips_lift_and_at_once() {
    // apply f x = (f x)!
    let apply_body = ex(ExprKind::Lambda {
        params: vec![param("f", Stage::Pure), param("x", Stage::Runtime)],
        body: Box::new(app(local("f"), local("x"), Stage::Runtime)),
    });
    // inc x = x + 1
    let inc_body = ex(ExprKind::Lambda {
        params: vec![param("x", Stage::Pure)],
        body: Box::new(ex(ExprKind::Binary(
            BinOp::Arith(Arith::Add, Num::Int),
            Box::new(local("x")),
            Box::new(ex(ExprKind::Lit(Lit::Int(1)))),
        ))),
    });
    // main = at_once ((apply (lift inc) 41)!)
    let main_body = at_once(app(
        app(
            global("App", "apply"),
            lift_pure_to_rt(global("App", "inc")),
            Stage::Pure,
        ),
        ex(ExprKind::Lit(Lit::Int(41))),
        Stage::Runtime,
    ));

    let mut module = make_module(vec![
        Item {
            kind: ItemKind::Value {
                name: "apply".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                body: apply_body,
            },
            span: sp(),
        },
        Item {
            kind: ItemKind::Value {
                name: "inc".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                body: inc_body,
            },
            span: sp(),
        },
        Item {
            kind: ItemKind::Value {
                name: "main".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                body: main_body,
            },
            span: sp(),
        },
    ]);

    specialize_pure_effects(&mut module, &|_, _| None, false);

    let main = module
        .items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Value { name, body, .. } if name == "main" => Some(body),
            _ => None,
        })
        .expect("main");
    let spec = module
        .items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Value { name, body, .. } if name == "apply$pure_0" => Some(body),
            _ => None,
        })
        .expect("specialized apply$pure_0");

    assert_eq!(has_stage_or_lift_or_at_once(main), (false, false, false));
    assert_eq!(has_stage_or_lift_or_at_once(spec), (false, false, false));
}

#[test]
fn specializes_recursive_map_with_pure_callback() {
    // rec_map f xs = match xs with | [] -> [] | [h, ...t] -> [(f h)!, ...(rec_map f t)!]
    let rec_call = app(
        app(global("App", "rec_map"), local("f"), Stage::Pure),
        local("t"),
        Stage::Runtime,
    );
    let rec_map_body = ex(ExprKind::Lambda {
        params: vec![param("f", Stage::Pure), param("xs", Stage::Runtime)],
        body: Box::new(ex(ExprKind::Match(
            Box::new(local("xs")),
            vec![
                Arm {
                    pat: Pat::List(Vec::new(), None),
                    guard: None,
                    body: ex(ExprKind::List(Vec::new())),
                    binder_types: Vec::new(),
                },
                Arm {
                    pat: Pat::List(
                        vec![Pat::Bind("h".into())],
                        Some(Box::new(Pat::Bind("t".into()))),
                    ),
                    guard: None,
                    body: ex(ExprKind::Tuple(vec![
                        app(local("f"), local("h"), Stage::Runtime),
                        rec_call,
                    ])),
                    binder_types: Vec::new(),
                },
            ],
        ))),
    });
    let main_body = at_once(app(
        app(
            global("App", "rec_map"),
            lift_pure_to_rt(global("App", "inc")),
            Stage::Pure,
        ),
        ex(ExprKind::List(vec![ex(ExprKind::Lit(Lit::Int(1)))])),
        Stage::Runtime,
    ));

    let mut module = make_module(vec![
        Item {
            kind: ItemKind::Value {
                name: "rec_map".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                body: rec_map_body,
            },
            span: sp(),
        },
        Item {
            kind: ItemKind::Value {
                name: "main".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                body: main_body,
            },
            span: sp(),
        },
    ]);

    specialize_pure_effects(&mut module, &|_, _| None, false);

    let main = module
        .items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Value { name, body, .. } if name == "main" => Some(body),
            _ => None,
        })
        .expect("main");
    let spec = module
        .items
        .iter()
        .find_map(|i| match &i.kind {
            ItemKind::Value { name, body, .. } if name == "rec_map$pure_0" => Some(body),
            _ => None,
        })
        .expect("specialized rec_map$pure_0");

    assert_eq!(has_stage_or_lift_or_at_once(main), (false, false, false));
    assert_eq!(has_stage_or_lift_or_at_once(spec), (false, false, false));
}

#[test]
fn does_not_specialize_callee_with_perform() {
    // logged f x = (perform Log.emit (f x)!)!
    let logged_body = ex(ExprKind::Lambda {
        params: vec![param("f", Stage::Pure), param("x", Stage::Runtime)],
        body: Box::new(app(
            ex(ExprKind::Perform {
                effect: "App.Log".into(),
                op: "emit".into(),
                stages: vec![Stage::Runtime],
            }),
            app(local("f"), local("x"), Stage::Runtime),
            Stage::Runtime,
        )),
    });
    let main_body = app(
        app(
            global("App", "logged"),
            lift_pure_to_rt(global("App", "inc")),
            Stage::Pure,
        ),
        ex(ExprKind::Lit(Lit::Int(1))),
        Stage::Runtime,
    );

    let mut module = make_module(vec![
        Item {
            kind: ItemKind::Value {
                name: "logged".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                body: logged_body,
            },
            span: sp(),
        },
        Item {
            kind: ItemKind::Value {
                name: "main".into(),
                type_params: Vec::new(),
                dicts: Vec::new(),
                dict_constraints: Vec::new(),
                ty: None,
                inline: None,
                body: main_body,
            },
            span: sp(),
        },
    ]);

    specialize_pure_effects(&mut module, &|_, _| None, false);

    assert!(
        !module
            .items
            .iter()
            .any(|i| matches!(&i.kind, ItemKind::Value { name, .. } if name.contains("$pure"))),
        "callee with Perform must not specialize"
    );
}
